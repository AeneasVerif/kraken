/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
public import LeanQbe.T.Examples.LeanKernel.Core.ExprMap
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Proofs: `LkExprMap` & `LkExprPairSet` Container Lifecycle (`Core/ExprMap.lean`)

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry`, `framecalc.check true` WP proofs for
the 8 non-`lk_expr_eqv` container functions in `Core/ExprMap.lean`:
1. `lk_expr_map_init`, `lk_expr_map_clear`, `lk_expr_map_destroy`, `lk_expr_map_rehash`.
2. `lk_expr_pset_init`, `lk_expr_pset_clear`, `lk_expr_pset_destroy`, `lk_expr_pset_rehash`.

Also exports the `@[expose]` spatial predicates (`LkExprMapEntryVal`, `lkExprMapEntriesMem`,
`lkExprMapHdrMem`, `LkExprPairEntryVal`, `lkExprPsetEntriesMem`, `lkExprPsetHdrMem`) and their
focus/split/region/count helpers for downstream lookup/insert proofs.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open scoped LeanQbe.T.FC

public section

/-! ## 1. Spatial Predicates & Entry Models -/

/-- Value model for `LkExprMapEntry` (24B: `+0 key`, `+8 val`, `+16 key_hash`, `+20 state`). -/
structure LkExprMapEntryVal where
  key : BitVec 64
  val : BitVec 64
  keyHash : BitVec 32
  state : BitVec 32
  deriving DecidableEq, Repr

instance : Inhabited LkExprMapEntryVal := ⟨⟨0#64, 0#64, 0#32, 0#32⟩⟩

@[expose] def LkExprMapEntryVal.empty : LkExprMapEntryVal :=
  ⟨0#64, 0#64, 0#32, 0#32⟩

@[expose] def LkExprMapEntryVal.atPtr (p : BitVec 64) (e : LkExprMapEntryVal) : Mem 64 → Prop :=
  cell64 p e.key ⋆ cell64 (p + 8#64) e.val ⋆
  cell (t := i32) (p + 16#64) e.keyHash ⋆ cell (t := i32) (p + 20#64) e.state

/-- Contiguous 24B-stride array of `LkExprMapEntry` slots. -/
@[expose] def lkExprMapEntriesMem (base : BitVec 64) : List LkExprMapEntryVal → Mem 64 → Prop
  | [] => emp
  | e :: es => e.atPtr base ⋆ lkExprMapEntriesMem (base + 24#64) es

/-- 24B `LkExprMap` header (`+0 entries`, `+8 cap`, `+16 len`). -/
@[expose] def lkExprMapHdrMem (p entries cap len : BitVec 64) : Mem 64 → Prop :=
  cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len

/-- Backing buffer footprint of `LkExprMap` (`emp` when `entries = 0`, else slots + alloc tail). -/
@[expose] def lkExprMapBufFoot (entries cap : BitVec 64) (es : List LkExprMapEntryVal)
    (allocCap : Nat) : Mem 64 → Prop :=
  if entries = 0#64 then emp
  else lkExprMapEntriesMem entries es ⋆
       region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)

/-- Number of `LK_EMAP_USED` (`state = 1u`) slots in an `LkExprMap` backing array. -/
@[expose] def lkExprMapCountUsed : List LkExprMapEntryVal → Nat
  | [] => 0
  | e :: es => (if e.state = 1#32 then 1 else 0) + lkExprMapCountUsed es

/-- Value model for `LkExprPairEntry` (32B: `+0 a`, `+8 b`, `+16 ha`, `+20 hb`, `+24 state`). -/
structure LkExprPairEntryVal where
  a : BitVec 64
  b : BitVec 64
  ha : BitVec 32
  hb : BitVec 32
  state : BitVec 64
  deriving DecidableEq, Repr

instance : Inhabited LkExprPairEntryVal := ⟨⟨0#64, 0#64, 0#32, 0#32, 0#64⟩⟩

@[expose] def LkExprPairEntryVal.empty : LkExprPairEntryVal :=
  ⟨0#64, 0#64, 0#32, 0#32, 0#64⟩

@[expose] def LkExprPairEntryVal.atPtr (p : BitVec 64) (e : LkExprPairEntryVal) : Mem 64 → Prop :=
  cell64 p e.a ⋆ cell64 (p + 8#64) e.b ⋆
  cell (t := i32) (p + 16#64) e.ha ⋆ cell (t := i32) (p + 20#64) e.hb ⋆
  cell64 (p + 24#64) e.state

/-- Contiguous 32B-stride array of `LkExprPairEntry` slots. -/
@[expose] def lkExprPsetEntriesMem (base : BitVec 64) : List LkExprPairEntryVal → Mem 64 → Prop
  | [] => emp
  | e :: es => e.atPtr base ⋆ lkExprPsetEntriesMem (base + 32#64) es

/-- 24B `LkExprPairSet` header (`+0 entries`, `+8 cap`, `+16 len`). -/
@[expose] def lkExprPsetHdrMem (p entries cap len : BitVec 64) : Mem 64 → Prop :=
  cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len

/-- Backing buffer footprint of `LkExprPairSet` (`emp` when `entries = 0`, else slots + tail). -/
@[expose] def lkExprPsetBufFoot (entries cap : BitVec 64) (es : List LkExprPairEntryVal)
    (allocCap : Nat) : Mem 64 → Prop :=
  if entries = 0#64 then emp
  else lkExprPsetEntriesMem entries es ⋆
       region (entries + BitVec.ofNat 64 (cap.toNat * 32)) (allocCap - cap.toNat * 32)

/-- Number of `LK_EMAP_USED` (`state = 1ULL`) slots in an `LkExprPairSet` backing array. -/
@[expose] def lkExprPsetCountUsed : List LkExprPairEntryVal → Nat
  | [] => 0
  | e :: es => (if e.state = 1#64 then 1 else 0) + lkExprPsetCountUsed es

/-! ## 2. Spatial & Pure Helpers -/

private theorem bv64_addr_off_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem c0MheapFreeSpec_mono {mh p : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Tup Val [] → Mem 64 → Prop} {X1 X2}
    (h : c0MheapFreeSpec (mh, p, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    c0MheapFreeSpec (mh, p, ()) m Q2 X2 := by
  dsimp only [c0MheapFreeSpec] at h ⊢
  rcases h with ⟨regs, live, F, hbr⟩
  refine ⟨regs, live, F, ?_⟩
  by_cases hp0 : p = 0#64
  · rw [ite_eq_left hp0] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => himp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp0] at hbr ⊢
    rcases hbr with ⟨cap, hsome, hm, hQ⟩
    exact ⟨cap, hsome, hm, fun regs' m' hg hm' => himp _ _ (hQ regs' m' hg hm')⟩

theorem lkExprMapEntriesMem_append (base : BitVec 64) (xs ys : List LkExprMapEntryVal) :
    lkExprMapEntriesMem base (xs ++ ys) =
      (lkExprMapEntriesMem base xs ⋆
       lkExprMapEntriesMem (base + BitVec.ofNat 64 (xs.length * 24)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, lkExprMapEntriesMem, List.length_nil, Nat.zero_mul]
    rw [BitVec.add_zero, sep_comm, sep_emp]
  | cons x xs ih =>
    simp only [List.cons_append, lkExprMapEntriesMem, List.length_cons]
    rw [ih (base + 24#64), bv64_addr_off_add,
      show 24 + xs.length * 24 = (xs.length + 1) * 24 by omega]
    ac_rfl

theorem lkExprMapEntriesMem_split_at (base : BitVec 64) (slots : List LkExprMapEntryVal)
    (idx : Nat) (hidx : idx < slots.length) :
    lkExprMapEntriesMem base slots =
      (lkExprMapEntriesMem base (slots.take idx) ⋆
       slots[idx].atPtr (base + BitVec.ofNat 64 (idx * 24)) ⋆
       lkExprMapEntriesMem (base + BitVec.ofNat 64 ((idx + 1) * 24)) (slots.drop (idx + 1))) := by
  have hde : slots = slots.take idx ++ slots[idx] :: slots.drop (idx + 1) := by
    rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  conv => lhs; rw [hde]
  rw [lkExprMapEntriesMem_append, List.length_take_of_le (by omega), lkExprMapEntriesMem,
    bv64_addr_off_add, show idx * 24 + 24 = (idx + 1) * 24 by omega]
  ac_rfl

theorem lkExprMapEntriesMem_focus :
    ∀ (base : BitVec 64) (es : List LkExprMapEntryVal) (i : Nat) (hi : i < es.length) (m : Mem 64),
      lkExprMapEntriesMem base es m →
      ∃ R' : Mem 64 → Prop,
        ((es[i]'hi).atPtr (base + BitVec.ofNat 64 (i * 24)) ⋆ R') m ∧
        ∀ e' m', (e'.atPtr (base + BitVec.ofNat 64 (i * 24)) ⋆ R') m' →
          lkExprMapEntriesMem base (es.set i e') m'
  | base, e :: rest, 0, _, m, hm =>
      ⟨lkExprMapEntriesMem (base + 24#64) rest,
        by simp only [Nat.zero_mul, BitVec.add_zero]; exact hm,
        fun e' m' hm' => by simp only [Nat.zero_mul, BitVec.add_zero] at hm'; exact hm'⟩
  | base, e :: rest, i + 1, hi, m, hm => by
      have hi' : i < rest.length := by simp at hi; omega
      obtain ⟨m1, m2, hmu, hd, hm1, hm2⟩ := sep_iff.mp hm
      obtain ⟨R', hslot, hClose⟩ := lkExprMapEntriesMem_focus (base + 24#64) rest i hi' m2 hm2
      have haddr : base + 24#64 + BitVec.ofNat 64 (i * 24) =
          base + BitVec.ofNat 64 ((i + 1) * 24) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [Nat.add_mul, Nat.add_comm]
      rw [haddr] at hslot hClose
      refine ⟨e.atPtr base ⋆ R',
        by have h := sep_iff.mpr ⟨m1, m2, hmu, hd, hm1, hslot⟩; sep_ac h,
        fun e' m' hm' => ?_⟩
      obtain ⟨m1', m2', hmu', hd', hm1', hm2'⟩ :=
        sep_iff.mp (by sep_ac hm' :
          (e.atPtr base ⋆ (e'.atPtr (base + BitVec.ofNat 64 ((i + 1) * 24)) ⋆ R')) m')
      exact sep_iff.mpr ⟨m1', m2', hmu', hd', hm1', hClose e' m2' hm2'⟩

theorem lkExprMapEntriesMem_focus_frame {base : BitVec 64} {es : List LkExprMapEntryVal}
    {i : Nat} (hi : i < es.length) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkExprMapEntriesMem base es ⋆ F) m) :
    ∃ R' : Mem 64 → Prop,
      ((es[i]'hi).atPtr (base + BitVec.ofNat 64 (i * 24)) ⋆ R' ⋆ F) m ∧
      ∀ (F' : Mem 64 → Prop) e' m',
        (e'.atPtr (base + BitVec.ofNat 64 (i * 24)) ⋆ R' ⋆ F') m' →
        (lkExprMapEntriesMem base (es.set i e') ⋆ F') m' := by
  obtain ⟨mS, mF, hmu, hd, hmS, hmF⟩ := sep_iff.mp hm
  obtain ⟨R', hslot, hClose⟩ := lkExprMapEntriesMem_focus base es i hi mS hmS
  refine ⟨R', sep_iff.mpr ⟨mS, mF, hmu, hd, hslot, hmF⟩, fun F' e' m' hm' => ?_⟩
  exact sep_mono (fun mS' hmS' => hClose e' mS' hmS') hm'

theorem lkExprPsetEntriesMem_append (base : BitVec 64) (xs ys : List LkExprPairEntryVal) :
    lkExprPsetEntriesMem base (xs ++ ys) =
      (lkExprPsetEntriesMem base xs ⋆
       lkExprPsetEntriesMem (base + BitVec.ofNat 64 (xs.length * 32)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, lkExprPsetEntriesMem, List.length_nil, Nat.zero_mul]
    rw [BitVec.add_zero, sep_comm, sep_emp]
  | cons x xs ih =>
    simp only [List.cons_append, lkExprPsetEntriesMem, List.length_cons]
    rw [ih (base + 32#64), bv64_addr_off_add,
      show 32 + xs.length * 32 = (xs.length + 1) * 32 by omega]
    ac_rfl

theorem lkExprPsetEntriesMem_split_at (base : BitVec 64) (slots : List LkExprPairEntryVal)
    (idx : Nat) (hidx : idx < slots.length) :
    lkExprPsetEntriesMem base slots =
      (lkExprPsetEntriesMem base (slots.take idx) ⋆
       slots[idx].atPtr (base + BitVec.ofNat 64 (idx * 32)) ⋆
       lkExprPsetEntriesMem (base + BitVec.ofNat 64 ((idx + 1) * 32)) (slots.drop (idx + 1))) := by
  have hde : slots = slots.take idx ++ slots[idx] :: slots.drop (idx + 1) := by
    rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  conv => lhs; rw [hde]
  rw [lkExprPsetEntriesMem_append, List.length_take_of_le (by omega), lkExprPsetEntriesMem,
    bv64_addr_off_add, show idx * 32 + 32 = (idx + 1) * 32 by omega]
  ac_rfl

theorem lkExprPsetEntriesMem_focus :
    ∀ (base : BitVec 64) (es : List LkExprPairEntryVal) (i : Nat) (hi : i < es.length) (m : Mem 64),
      lkExprPsetEntriesMem base es m →
      ∃ R' : Mem 64 → Prop,
        ((es[i]'hi).atPtr (base + BitVec.ofNat 64 (i * 32)) ⋆ R') m ∧
        ∀ e' m', (e'.atPtr (base + BitVec.ofNat 64 (i * 32)) ⋆ R') m' →
          lkExprPsetEntriesMem base (es.set i e') m'
  | base, e :: rest, 0, _, m, hm =>
      ⟨lkExprPsetEntriesMem (base + 32#64) rest,
        by simp only [Nat.zero_mul, BitVec.add_zero]; exact hm,
        fun e' m' hm' => by simp only [Nat.zero_mul, BitVec.add_zero] at hm'; exact hm'⟩
  | base, e :: rest, i + 1, hi, m, hm => by
      have hi' : i < rest.length := by simp at hi; omega
      obtain ⟨m1, m2, hmu, hd, hm1, hm2⟩ := sep_iff.mp hm
      obtain ⟨R', hslot, hClose⟩ := lkExprPsetEntriesMem_focus (base + 32#64) rest i hi' m2 hm2
      have haddr : base + 32#64 + BitVec.ofNat 64 (i * 32) =
          base + BitVec.ofNat 64 ((i + 1) * 32) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [Nat.add_mul, Nat.add_comm]
      rw [haddr] at hslot hClose
      refine ⟨e.atPtr base ⋆ R',
        by have h := sep_iff.mpr ⟨m1, m2, hmu, hd, hm1, hslot⟩; sep_ac h,
        fun e' m' hm' => ?_⟩
      obtain ⟨m1', m2', hmu', hd', hm1', hm2'⟩ :=
        sep_iff.mp (by sep_ac hm' :
          (e.atPtr base ⋆ (e'.atPtr (base + BitVec.ofNat 64 ((i + 1) * 32)) ⋆ R')) m')
      exact sep_iff.mpr ⟨m1', m2', hmu', hd', hm1', hClose e' m2' hm2'⟩

theorem lkExprPsetEntriesMem_focus_frame {base : BitVec 64} {es : List LkExprPairEntryVal}
    {i : Nat} (hi : i < es.length) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkExprPsetEntriesMem base es ⋆ F) m) :
    ∃ R' : Mem 64 → Prop,
      ((es[i]'hi).atPtr (base + BitVec.ofNat 64 (i * 32)) ⋆ R' ⋆ F) m ∧
      ∀ (F' : Mem 64 → Prop) e' m',
        (e'.atPtr (base + BitVec.ofNat 64 (i * 32)) ⋆ R' ⋆ F') m' →
        (lkExprPsetEntriesMem base (es.set i e') ⋆ F') m' := by
  obtain ⟨mS, mF, hmu, hd, hmS, hmF⟩ := sep_iff.mp hm
  obtain ⟨R', hslot, hClose⟩ := lkExprPsetEntriesMem_focus base es i hi mS hmS
  refine ⟨R', sep_iff.mpr ⟨mS, mF, hmu, hd, hslot, hmF⟩, fun F' e' m' hm' => ?_⟩
  exact sep_mono (fun mS' hmS' => hClose e' mS' hmS') hm'

theorem bv64_mul32_eq (idx : BitVec 64) (h : idx.toNat < 2 ^ 58) :
    BitVec.ofNat 64 (idx.toNat * 32) = idx * 32#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (32#64 : BitVec 64).toNat = 32 from rfl,
    Nat.mod_eq_of_lt (by omega)]

/-! ## 3. `lk_expr_map_init` & `lk_expr_pset_init` -/

@[expose] def lkExprMapInitSpec : Spec [i64] [] :=
  fun (p, ()) m Q _ =>
    ∃ (e0 c0 l0 : BitVec 64) (R : Mem 64 → Prop),
      (lkExprMapHdrMem p e0 c0 l0 ⋆ R) m ∧
      ∀ m', (lkExprMapHdrMem p 0#64 0#64 0#64 ⋆ R) m' → Q () m'

theorem lk_expr_map_init_wp (Γ : Env) :
    ∀ xs m Q X, lkExprMapInitSpec xs m Q X → Func.wp Γ lk_expr_map_init.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨e0, c0, l0, R, hm, hQ⟩
  unfold lkExprMapHdrMem at hm
  dsimp only [Func.wp, lk_expr_map_init, lk_expr_map_init_body]
  sym => fsteps; tactic => unfold lkExprMapHdrMem; framecalc

@[expose] def lkExprPsetInitSpec : Spec [i64] [] :=
  fun (p, ()) m Q _ =>
    ∃ (e0 c0 l0 : BitVec 64) (R : Mem 64 → Prop),
      (lkExprPsetHdrMem p e0 c0 l0 ⋆ R) m ∧
      ∀ m', (lkExprPsetHdrMem p 0#64 0#64 0#64 ⋆ R) m' → Q () m'

theorem lk_expr_pset_init_wp (Γ : Env) :
    ∀ xs m Q X, lkExprPsetInitSpec xs m Q X → Func.wp Γ lk_expr_pset_init.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨e0, c0, l0, R, hm, hQ⟩
  unfold lkExprPsetHdrMem at hm
  dsimp only [Func.wp, lk_expr_pset_init, lk_expr_pset_init_body]
  sym => fsteps; tactic => unfold lkExprPsetHdrMem; framecalc

/-! ## 4. `lk_expr_map_clear` & `lk_expr_map_destroy` -/

/-- Cleared `LkExprMapEntry` after `lk_expr_map_clear` drops a `USED` slot. -/
@[expose] def lkExprMapClearEntry (e : LkExprMapEntryVal) : LkExprMapEntryVal :=
  if e.state = 1#32 then LkExprMapEntryVal.empty else e

/-- CPS slot-decrementing specification for `lk_expr_map_clear`'s loop over `0..cap`. -/
@[expose] def lkExprMapClearSlotsSpec (rt es : BitVec 64) (Fc : Mem 64 → Prop) :
    List LkExprMapEntryVal → List LkExprMapEntryVal → Mem 64 → (Mem 64 → Prop) → Prop
  | _, [], m, Q => Q m
  | pref, ent :: rest, m, Q =>
    if ent.state = 1#32 then
      lkDecCoreSpec (rt, ent.key, ()) m
        (fun _ m1 =>
          ∃ F1 : Mem 64 → Prop,
            (lkExprMapEntriesMem es (pref ++ ent :: rest) ⋆ Fc ⋆ F1) m1 ∧
            lkDecCoreSpec (rt, ent.val, ()) m1
              (fun _ m2 =>
                ∃ F2 : Mem 64 → Prop,
                  (lkExprMapEntriesMem es (pref ++ ent :: rest) ⋆ Fc ⋆ F2) m2 ∧
                  ∀ m3,
                    (lkExprMapEntriesMem es
                      (pref ++ LkExprMapEntryVal.empty :: rest) ⋆ Fc ⋆ F2) m3 →
                    lkExprMapClearSlotsSpec rt es Fc
                      (pref ++ [LkExprMapEntryVal.empty]) rest m3 Q)
              (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)
    else
      lkExprMapClearSlotsSpec rt es Fc (pref ++ [ent]) rest m Q

theorem lkExprMapClearSlotsSpec_mono {rt es : BitVec 64} {Fc : Mem 64 → Prop}
    {pref rest : List LkExprMapEntryVal} {m : Mem 64} {Q1 Q2 : Mem 64 → Prop}
    (h : lkExprMapClearSlotsSpec rt es Fc pref rest m Q1)
    (himp : ∀ m', Q1 m' → Q2 m') :
    lkExprMapClearSlotsSpec rt es Fc pref rest m Q2 := by
  induction rest generalizing pref m with
  | nil => exact himp m h
  | cons ent rest ih =>
    dsimp only [lkExprMapClearSlotsSpec] at h ⊢
    by_cases hu : ent.state = 1#32
    · rw [ite_eq_left hu] at h ⊢
      refine lkDecCoreSpec_mono h (fun _ m1 ⟨F1, hm1, h2⟩ => ⟨F1, hm1, ?_⟩)
      refine lkDecCoreSpec_mono h2 (fun _ m2 ⟨F2, hm2, hcont⟩ => ⟨F2, hm2, ?_⟩)
      exact fun m3 hm3 => ih (hcont m3 hm3)
    · rw [ite_eq_right hu] at h ⊢
      exact ih h

@[expose] def lkExprMapClearSpec : Spec [i64, i64] [] :=
  fun (rt, p, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      let Fc := lkExprMapHdrMem p es cap len
      if es = 0#64 then
        (Fc ⋆ R) m ∧
        ∀ m', (lkExprMapHdrMem p 0#64 cap 0#64 ⋆ R) m' → Q () m'
      else
        ∃ (slots : List LkExprMapEntryVal),
          cap.toNat = slots.length ∧
          slots.length * 24 < 2 ^ 64 ∧
          (lkExprMapEntriesMem es slots ⋆ Fc ⋆ R) m ∧
          lkExprMapClearSlotsSpec rt es Fc [] slots m (fun m1 =>
            ∃ R1 : Mem 64 → Prop,
              (Fc ⋆ R1) m1 ∧
              ∀ m', (lkExprMapHdrMem p es cap 0#64 ⋆ R1) m' → Q () m')

private theorem lkExprMapEntriesMem_focus_pref {es i : BitVec 64}
    {pref rest : List LkExprMapEntryVal} {ent : LkExprMapEntryVal} {Fc F : Mem 64 → Prop}
    {m : Mem 64} (hlen : pref.length = i.toNat)
    (hmul : i * 24#64 = BitVec.ofNat 64 (i.toNat * 24))
    (hm : (lkExprMapEntriesMem es (pref ++ ent :: rest) ⋆ Fc ⋆ F) m) :
    (ent.atPtr (es + i * 24#64) ⋆
     (lkExprMapEntriesMem es pref ⋆
      lkExprMapEntriesMem (es + BitVec.ofNat 64 ((i.toNat + 1) * 24)) rest ⋆ Fc ⋆ F)) m := by
  rw [lkExprMapEntriesMem_append, hlen, lkExprMapEntriesMem, bv64_addr_off_add,
    show i.toNat * 24 + 24 = (i.toNat + 1) * 24 by omega, ← hmul] at hm
  sep_ac hm

private theorem lkExprMapEntriesMem_unfocus_pref {es i : BitVec 64}
    {pref rest : List LkExprMapEntryVal} {ent : LkExprMapEntryVal} {Fc F : Mem 64 → Prop}
    {m : Mem 64} (hlen : pref.length = i.toNat)
    (hmul : i * 24#64 = BitVec.ofNat 64 (i.toNat * 24))
    (hm : (ent.atPtr (es + i * 24#64) ⋆
      (lkExprMapEntriesMem es pref ⋆
       lkExprMapEntriesMem (es + BitVec.ofNat 64 ((i.toNat + 1) * 24)) rest ⋆ Fc ⋆ F)) m) :
    (lkExprMapEntriesMem es (pref ++ ent :: rest) ⋆ Fc ⋆ F) m := by
  rw [lkExprMapEntriesMem_append, hlen, lkExprMapEntriesMem, bv64_addr_off_add,
    show i.toNat * 24 + 24 = (i.toNat + 1) * 24 by omega, ← hmul]
  sep_ac hm

theorem lk_expr_map_clear_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkExprMapClearSpec xs m Q X → Func.wp Γ lk_expr_map_clear.body xs m Q X := by
  dsimp [lk_expr_map_clear]; rintro ⟨rt, p, ⟨⟩⟩ m Q X ⟨es, cap, len, R, hbr⟩
  unfold Func.wp lk_expr_map_clear_body; dsimp only at hbr
  let Fc := lkExprMapHdrMem p es cap len
  by_cases hes0 : es = 0#64
  · rw [ite_eq_left hes0] at hbr; rcases hbr with ⟨hm, hQ⟩
    subst hes0; unfold lkExprMapHdrMem at hm
    sym => fsteps; tactic => rename_i hm_end; unfold lkExprMapHdrMem; sep_ac hm_end
  · rw [ite_eq_right hes0] at hbr; rcases hbr with ⟨slots, hcap, hmul_lt, hm, hloop⟩
    have hm_init : (lkExprMapEntriesMem es
        ((slots.take 0).map lkExprMapClearEntry ++ slots.drop 0) ⋆ Fc ⋆ R) m := by
      dsimp only [Fc]; simpa using hm
    have hm_hdr : (cell64 p es ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        (lkExprMapEntriesMem es slots ⋆ R)) m := by
      dsimp only [Fc, lkExprMapHdrMem] at hm; sep_ac hm
    clear hm
    sym => fsteps_nogrp; ftactic =>
    refine wp_join_state0 (α := Unit)
      (fun _ m1 => ∃ R1 : Mem 64 → Prop,
        (Fc ⋆ R1) m1 ∧ ∀ m', (lkExprMapHdrMem p es cap 0#64 ⋆ R1) m' → Q () m') ?_ ?_
    · rintro _J _ m1 ⟨R1, hm1, hQ1⟩
      dsimp only [Blocks.get]; dsimp only [Fc, lkExprMapHdrMem] at hm1
      clear hm_init hm_hdr
      sym => fsteps; tactic => rename_i hm_end; unfold lkExprMapHdrMem; sep_ac hm_end
    · intro J hJ
      let Qfin : Mem 64 → Prop := fun m1 =>
        ∃ R1 : Mem 64 → Prop,
          (Fc ⋆ R1) m1 ∧ ∀ m', (lkExprMapHdrMem p es cap 0#64 ⋆ R1) m' → Q () m'
      have hloop_init : lkExprMapClearSlotsSpec rt es Fc
          ((slots.take 0).map lkExprMapClearEntry) (slots.drop 0) m Qfin := by
        simpa [Qfin] using hloop
      clear hm_hdr
      sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64]) (α := BitVec 64)
        (fun i => (i, ())) (fun i => slots.length - i.toNat) (fun i => i.toNat ≤ slots.length)
        (fun i => fun m1 =>
          (∃ Fi : Mem 64 → Prop,
            (lkExprMapEntriesMem es
              ((slots.take i.toNat).map lkExprMapClearEntry ++ slots.drop i.toNat) ⋆
                Fc ⋆ Fi) m1) ∧
          lkExprMapClearSlotsSpec rt es Fc
            ((slots.take i.toNat).map lkExprMapClearEntry) (slots.drop i.toNat) m1 Qfin)
        emp
        (fun _L hL => hL 0#64 m (Nat.zero_le _)
          (by rw [sep_emp]; exact ⟨⟨R, hm_init⟩, hloop_init⟩))
        fun _L i m1 hi_le hm_inv ih => ?_
      rw [sep_emp] at hm_inv; rcases hm_inv with ⟨⟨Fi, hm1⟩, hds1⟩
      dsimp only [Blocks.get] at hi_le hm1 hds1 ⊢
      by_cases hilt : i.toNat < slots.length
      · have hult : i.ult cap = true := by unfold BitVec.ult; rw [hcap]; simp [hilt]
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat (by omega)
        have hmul : i * 24#64 = BitVec.ofNat 64 (i.toNat * 24) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, show (24#64 : BitVec 64).toNat = 24 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        let pref := (slots.take i.toNat).map lkExprMapClearEntry
        let ent := slots[i.toNat]
        let rest := slots.drop (i.toNat + 1)
        have hdrop : slots.drop i.toNat = ent :: rest := List.drop_eq_getElem_cons hilt
        have htake1 : (slots.take (i.toNat + 1)).map lkExprMapClearEntry =
            pref ++ [lkExprMapClearEntry ent] := by
          rw [List.take_succ_eq_append_getElem hilt, List.map_append, List.map_singleton]
        have hpref_len : pref.length = i.toNat := by
          simp only [pref, List.length_map, List.length_take]; omega
        rw [hdrop] at hm1 hds1
        change (lkExprMapEntriesMem es (pref ++ ent :: rest) ⋆ Fc ⋆ Fi) m1 at hm1
        have hm_split := lkExprMapEntriesMem_focus_pref hpref_len hmul hm1
        unfold LkExprMapEntryVal.atPtr at hm_split
        by_cases hu : ent.state = 1#32
        · have hclr : lkExprMapClearEntry ent = LkExprMapEntryVal.empty := by
            simp [lkExprMapClearEntry, hu]
          dsimp only [lkExprMapClearSlotsSpec] at hds1; rw [ite_eq_left hu] at hds1; clear hm1
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state0 (α := Unit) (fun _ m4 => _L (i + 1#64, ()) m4)
            (fun _J2 _ m4 hm4 => by dsimp only [Blocks.get]; sym => fsteps; tactic => exact hm4)
            (fun J2 hJ2 => ?_)
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono hds1 (fun _ m2 ⟨F1, hm2, hdec2⟩ => ?_)
          have hm2_sp := lkExprMapEntriesMem_focus_pref hpref_len hmul hm2
          unfold LkExprMapEntryVal.atPtr at hm2_sp; clear hm_split hm2
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono hdec2 (fun _ m3 ⟨F2, hm3, hcont⟩ => ?_)
          have hm3_sp := lkExprMapEntriesMem_focus_pref hpref_len hmul hm3
          unfold LkExprMapEntryVal.atPtr at hm3_sp; clear hm3 hm2_sp
          sym => fsteps; tactic =>
            rename_i m4 hm4
            have hm4' := lkExprMapEntriesMem_unfocus_pref (es := es) (rest := rest)
              (ent := LkExprMapEntryVal.empty) (Fc := Fc) (F := F2) (m := m4) hpref_len hmul
              (by unfold LkExprMapEntryVal.atPtr LkExprMapEntryVal.empty; framecalc using hm4)
            apply hJ2 () m4 (ih (i + 1#64) m4 (by rw [hi1]; omega) (by rw [hi1]; omega) ?_)
            rw [sep_emp, hi1, htake1, hclr]
            exact ⟨⟨F2, by simpa using hm4'⟩, hcont m4 hm4'⟩
        · have hclr : lkExprMapClearEntry ent = ent := by simp [lkExprMapClearEntry, hu]
          dsimp only [lkExprMapClearSlotsSpec] at hds1; rw [ite_eq_right hu] at hds1
          have hnext : _L (i + 1#64, ()) m1 := by
            apply ih (i + 1#64) m1 (by rw [hi1]; omega) (by rw [hi1]; omega)
            rw [sep_emp, hi1, htake1, hclr]; exact ⟨⟨Fi, by simpa using hm1⟩, hds1⟩
          clear ih hm1
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state0 (α := Unit) (fun _ m4 => _L (i + 1#64, ()) m4)
            (fun _J2 _ m4 hm4 => by dsimp only [Blocks.get]; sym => fsteps; tactic => exact hm4)
            (fun J2 hJ2 => ?_)
          have hJ' : J2 () m1 := hJ2 () m1 hnext
          sym => fsteps; tactic => exact hJ'
      · have hult : i.ult cap = false := by unfold BitVec.ult; rw [hcap]; simp [hilt]
        have hi_eq : i.toNat = slots.length := by omega
        rw [hi_eq, List.drop_length] at hds1; dsimp only [lkExprMapClearSlotsSpec, Qfin] at hds1
        clear ih hm1; have hJ1 : J () m1 := hJ () m1 hds1
        sym => fsteps; tactic => exact hJ1

@[expose] def lkExprMapDestroySpec : Spec [i64, i64] [] :=
  fun (rt, p, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      let Fc := lkExprMapHdrMem p es cap len
      if es = 0#64 then
        (Fc ⋆ R) m ∧
        ∀ m', (lkExprMapHdrMem p 0#64 0#64 0#64 ⋆ R) m' → Q () m'
      else
        ∃ (slots : List LkExprMapEntryVal),
          cap.toNat = slots.length ∧
          slots.length * 24 < 2 ^ 64 ∧
          (lkExprMapEntriesMem es slots ⋆ Fc ⋆ R) m ∧
          lkExprMapClearSlotsSpec rt es Fc [] slots m (fun m1 =>
            ∃ R1 : Mem 64 → Prop,
              (Fc ⋆ R1) m1 ∧
              ∀ m2, (lkExprMapHdrMem p es cap 0#64 ⋆ R1) m2 →
                c0MheapFreeSpec (rt, es, ()) m2
                  (fun _ m3 =>
                    ∃ R2 : Mem 64 → Prop,
                      (lkExprMapHdrMem p es cap 0#64 ⋆ R2) m3 ∧
                      ∀ m', (lkExprMapHdrMem p 0#64 0#64 0#64 ⋆ R2) m' → Q () m')
                  (fun _ _ _ _ => False))

theorem lk_expr_map_destroy_wp (Γ : Env)
    (hClear : Γ.Has "lk_expr_map_clear" lkExprMapClearSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkExprMapDestroySpec xs m Q X → Func.wp Γ lk_expr_map_destroy.body xs m Q X := by
  dsimp [lk_expr_map_destroy]; rintro ⟨rt, p, ⟨⟩⟩ m Q X ⟨es, cap, len, R, hbr⟩
  unfold Func.wp lk_expr_map_destroy_body
  dsimp only at hbr
  by_cases hes0 : es = 0#64
  · rw [ite_eq_left hes0] at hbr; rcases hbr with ⟨hm, hQ⟩
    subst hes0
    apply wp_call_of_spec; apply hClear; dsimp only [vals, Arg.val, lkExprMapClearSpec]
    refine ⟨0#64, cap, len, R, ?_⟩
    rw [ite_eq_left rfl]
    refine ⟨hm, fun m1 hm1 => ?_⟩
    unfold lkExprMapHdrMem at hm1
    sym =>
      fsteps
      tactic =>
        rename_i hm_end
        unfold lkExprMapHdrMem; sep_ac hm_end
  · rw [ite_eq_right hes0] at hbr
    rcases hbr with ⟨slots, hcap, hmul_lt, hm, hloop⟩
    apply wp_call_of_spec; apply hClear; dsimp only [vals, Arg.val, lkExprMapClearSpec]
    refine ⟨es, cap, len, R, ?_⟩
    rw [ite_eq_right hes0]
    refine ⟨slots, hcap, hmul_lt, hm, ?_⟩
    refine lkExprMapClearSlotsSpec_mono hloop (fun m1 ⟨R1, hm1, hcont⟩ => ?_)
    refine ⟨R1, hm1, fun m2 hm2 => ?_⟩
    have hfree := hcont m2 hm2
    unfold lkExprMapHdrMem at hm2
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        refine c0MheapFreeSpec_mono hfree (fun _ m3 ⟨R2, hm3, hQ3⟩ => ?_)
        unfold lkExprMapHdrMem at hm3
        clear hm2 hfree hcont hm1 hm
        sym =>
          fsteps
          tactic =>
            rename_i hm_end
            unfold lkExprMapHdrMem; sep_ac hm_end

/-! ## 5. `lk_expr_pset_clear` & `lk_expr_pset_destroy` -/

/-- Cleared `LkExprPairEntry` after `lk_expr_pset_clear` drops a `USED` slot. -/
@[expose] def lkExprPsetClearEntry (e : LkExprPairEntryVal) : LkExprPairEntryVal :=
  if e.state = 1#64 then LkExprPairEntryVal.empty else e

/-- CPS slot-decrementing specification for `lk_expr_pset_clear`'s loop over `0..cap`. -/
@[expose] def lkExprPsetClearSlotsSpec (rt es : BitVec 64) (Fc : Mem 64 → Prop) :
    List LkExprPairEntryVal → List LkExprPairEntryVal → Mem 64 → (Mem 64 → Prop) → Prop
  | _, [], m, Q => Q m
  | pref, ent :: rest, m, Q =>
    if ent.state = 1#64 then
      lkDecCoreSpec (rt, ent.a, ()) m
        (fun _ m1 =>
          ∃ F1 : Mem 64 → Prop,
            (lkExprPsetEntriesMem es (pref ++ ent :: rest) ⋆ Fc ⋆ F1) m1 ∧
            lkDecCoreSpec (rt, ent.b, ()) m1
              (fun _ m2 =>
                ∃ F2 : Mem 64 → Prop,
                  (lkExprPsetEntriesMem es (pref ++ ent :: rest) ⋆ Fc ⋆ F2) m2 ∧
                  ∀ m3,
                    (lkExprPsetEntriesMem es
                      (pref ++ LkExprPairEntryVal.empty :: rest) ⋆ Fc ⋆ F2) m3 →
                    lkExprPsetClearSlotsSpec rt es Fc
                      (pref ++ [LkExprPairEntryVal.empty]) rest m3 Q)
              (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)
    else
      lkExprPsetClearSlotsSpec rt es Fc (pref ++ [ent]) rest m Q

theorem lkExprPsetClearSlotsSpec_mono {rt es : BitVec 64} {Fc : Mem 64 → Prop}
    {pref rest : List LkExprPairEntryVal} {m : Mem 64} {Q1 Q2 : Mem 64 → Prop}
    (h : lkExprPsetClearSlotsSpec rt es Fc pref rest m Q1)
    (himp : ∀ m', Q1 m' → Q2 m') :
    lkExprPsetClearSlotsSpec rt es Fc pref rest m Q2 := by
  induction rest generalizing pref m with
  | nil => exact himp m h
  | cons ent rest ih =>
    dsimp only [lkExprPsetClearSlotsSpec] at h ⊢
    by_cases hu : ent.state = 1#64
    · rw [ite_eq_left hu] at h ⊢
      refine lkDecCoreSpec_mono h (fun _ m1 ⟨F1, hm1, h2⟩ => ⟨F1, hm1, ?_⟩)
      refine lkDecCoreSpec_mono h2 (fun _ m2 ⟨F2, hm2, hcont⟩ => ⟨F2, hm2, ?_⟩)
      exact fun m3 hm3 => ih (hcont m3 hm3)
    · rw [ite_eq_right hu] at h ⊢
      exact ih h

@[expose] def lkExprPsetClearSpec : Spec [i64, i64] [] :=
  fun (rt, p, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      let Fc := lkExprPsetHdrMem p es cap len
      if es = 0#64 then
        (Fc ⋆ R) m ∧
        ∀ m', (lkExprPsetHdrMem p 0#64 cap 0#64 ⋆ R) m' → Q () m'
      else
        ∃ (slots : List LkExprPairEntryVal),
          cap.toNat = slots.length ∧
          slots.length * 32 < 2 ^ 64 ∧
          (lkExprPsetEntriesMem es slots ⋆ Fc ⋆ R) m ∧
          lkExprPsetClearSlotsSpec rt es Fc [] slots m (fun m1 =>
            ∃ R1 : Mem 64 → Prop,
              (Fc ⋆ R1) m1 ∧
              ∀ m', (lkExprPsetHdrMem p es cap 0#64 ⋆ R1) m' → Q () m')

private theorem lkExprPsetEntriesMem_focus_pref {es i : BitVec 64}
    {pref rest : List LkExprPairEntryVal} {ent : LkExprPairEntryVal} {Fc F : Mem 64 → Prop}
    {m : Mem 64} (hlen : pref.length = i.toNat)
    (hmul : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32))
    (hm : (lkExprPsetEntriesMem es (pref ++ ent :: rest) ⋆ Fc ⋆ F) m) :
    (ent.atPtr (es + i * 32#64) ⋆
     (lkExprPsetEntriesMem es pref ⋆
      lkExprPsetEntriesMem (es + BitVec.ofNat 64 ((i.toNat + 1) * 32)) rest ⋆ Fc ⋆ F)) m := by
  rw [lkExprPsetEntriesMem_append, hlen, lkExprPsetEntriesMem, bv64_addr_off_add,
    show i.toNat * 32 + 32 = (i.toNat + 1) * 32 by omega, ← hmul] at hm
  sep_ac hm

private theorem lkExprPsetEntriesMem_unfocus_pref {es i : BitVec 64}
    {pref rest : List LkExprPairEntryVal} {ent : LkExprPairEntryVal} {Fc F : Mem 64 → Prop}
    {m : Mem 64} (hlen : pref.length = i.toNat)
    (hmul : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32))
    (hm : (ent.atPtr (es + i * 32#64) ⋆
      (lkExprPsetEntriesMem es pref ⋆
       lkExprPsetEntriesMem (es + BitVec.ofNat 64 ((i.toNat + 1) * 32)) rest ⋆ Fc ⋆ F)) m) :
    (lkExprPsetEntriesMem es (pref ++ ent :: rest) ⋆ Fc ⋆ F) m := by
  rw [lkExprPsetEntriesMem_append, hlen, lkExprPsetEntriesMem, bv64_addr_off_add,
    show i.toNat * 32 + 32 = (i.toNat + 1) * 32 by omega, ← hmul]
  sep_ac hm

theorem lk_expr_pset_clear_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkExprPsetClearSpec xs m Q X → Func.wp Γ lk_expr_pset_clear.body xs m Q X := by
  dsimp [lk_expr_pset_clear]; rintro ⟨rt, p, ⟨⟩⟩ m Q X ⟨es, cap, len, R, hbr⟩
  unfold Func.wp lk_expr_pset_clear_body; dsimp only at hbr
  let Fc := lkExprPsetHdrMem p es cap len
  by_cases hes0 : es = 0#64
  · rw [ite_eq_left hes0] at hbr; rcases hbr with ⟨hm, hQ⟩
    subst hes0; unfold lkExprPsetHdrMem at hm
    sym => fsteps; tactic => rename_i hm_end; unfold lkExprPsetHdrMem; sep_ac hm_end
  · rw [ite_eq_right hes0] at hbr; rcases hbr with ⟨slots, hcap, hmul_lt, hm, hloop⟩
    have hm_init : (lkExprPsetEntriesMem es
        ((slots.take 0).map lkExprPsetClearEntry ++ slots.drop 0) ⋆ Fc ⋆ R) m := by
      dsimp only [Fc]; simpa using hm
    have hm_hdr : (cell64 p es ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        (lkExprPsetEntriesMem es slots ⋆ R)) m := by
      dsimp only [Fc, lkExprPsetHdrMem] at hm; sep_ac hm
    clear hm
    sym => fsteps_nogrp; ftactic =>
    refine wp_join_state0 (α := Unit)
      (fun _ m1 => ∃ R1 : Mem 64 → Prop,
        (Fc ⋆ R1) m1 ∧ ∀ m', (lkExprPsetHdrMem p es cap 0#64 ⋆ R1) m' → Q () m') ?_ ?_
    · rintro _J _ m1 ⟨R1, hm1, hQ1⟩
      dsimp only [Blocks.get]; dsimp only [Fc, lkExprPsetHdrMem] at hm1
      clear hm_init hm_hdr
      sym => fsteps; tactic => rename_i hm_end; unfold lkExprPsetHdrMem; sep_ac hm_end
    · intro J hJ
      let Qfin : Mem 64 → Prop := fun m1 =>
        ∃ R1 : Mem 64 → Prop,
          (Fc ⋆ R1) m1 ∧ ∀ m', (lkExprPsetHdrMem p es cap 0#64 ⋆ R1) m' → Q () m'
      have hloop_init : lkExprPsetClearSlotsSpec rt es Fc
          ((slots.take 0).map lkExprPsetClearEntry) (slots.drop 0) m Qfin := by
        simpa [Qfin] using hloop
      clear hm_hdr
      sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64]) (α := BitVec 64)
        (fun i => (i, ())) (fun i => slots.length - i.toNat) (fun i => i.toNat ≤ slots.length)
        (fun i => fun m1 =>
          (∃ Fi : Mem 64 → Prop,
            (lkExprPsetEntriesMem es
              ((slots.take i.toNat).map lkExprPsetClearEntry ++ slots.drop i.toNat) ⋆
                Fc ⋆ Fi) m1) ∧
          lkExprPsetClearSlotsSpec rt es Fc
            ((slots.take i.toNat).map lkExprPsetClearEntry) (slots.drop i.toNat) m1 Qfin)
        emp
        (fun _L hL => hL 0#64 m (Nat.zero_le _)
          (by rw [sep_emp]; exact ⟨⟨R, hm_init⟩, hloop_init⟩))
        fun _L i m1 hi_le hm_inv ih => ?_
      rw [sep_emp] at hm_inv; rcases hm_inv with ⟨⟨Fi, hm1⟩, hds1⟩
      dsimp only [Blocks.get] at hi_le hm1 hds1 ⊢
      by_cases hilt : i.toNat < slots.length
      · have hult : i.ult cap = true := by unfold BitVec.ult; rw [hcap]; simp [hilt]
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat (by omega)
        have hmul : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        let pref := (slots.take i.toNat).map lkExprPsetClearEntry
        let ent := slots[i.toNat]
        let rest := slots.drop (i.toNat + 1)
        have hdrop : slots.drop i.toNat = ent :: rest := List.drop_eq_getElem_cons hilt
        have htake1 : (slots.take (i.toNat + 1)).map lkExprPsetClearEntry =
            pref ++ [lkExprPsetClearEntry ent] := by
          rw [List.take_succ_eq_append_getElem hilt, List.map_append, List.map_singleton]
        have hpref_len : pref.length = i.toNat := by
          simp only [pref, List.length_map, List.length_take]; omega
        rw [hdrop] at hm1 hds1
        change (lkExprPsetEntriesMem es (pref ++ ent :: rest) ⋆ Fc ⋆ Fi) m1 at hm1
        have hm_split := lkExprPsetEntriesMem_focus_pref hpref_len hmul hm1
        unfold LkExprPairEntryVal.atPtr at hm_split
        by_cases hu : ent.state = 1#64
        · have hclr : lkExprPsetClearEntry ent = LkExprPairEntryVal.empty := by
            simp [lkExprPsetClearEntry, hu]
          dsimp only [lkExprPsetClearSlotsSpec] at hds1; rw [ite_eq_left hu] at hds1; clear hm1
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state0 (α := Unit) (fun _ m4 => _L (i + 1#64, ()) m4)
            (fun _J2 _ m4 hm4 => by dsimp only [Blocks.get]; sym => fsteps; tactic => exact hm4)
            (fun J2 hJ2 => ?_)
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono hds1 (fun _ m2 ⟨F1, hm2, hdec2⟩ => ?_)
          have hm2_sp := lkExprPsetEntriesMem_focus_pref hpref_len hmul hm2
          unfold LkExprPairEntryVal.atPtr at hm2_sp; clear hm_split hm2
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono hdec2 (fun _ m3 ⟨F2, hm3, hcont⟩ => ?_)
          have hm3_sp := lkExprPsetEntriesMem_focus_pref hpref_len hmul hm3
          unfold LkExprPairEntryVal.atPtr at hm3_sp; clear hm3 hm2_sp
          sym => fsteps; tactic =>
            rename_i m4 hm4
            have hm4' := lkExprPsetEntriesMem_unfocus_pref (es := es) (rest := rest)
              (ent := LkExprPairEntryVal.empty) (Fc := Fc) (F := F2) (m := m4) hpref_len hmul
              (by unfold LkExprPairEntryVal.atPtr LkExprPairEntryVal.empty; framecalc using hm4)
            apply hJ2 () m4 (ih (i + 1#64) m4 (by rw [hi1]; omega) (by rw [hi1]; omega) ?_)
            rw [sep_emp, hi1, htake1, hclr]
            exact ⟨⟨F2, by simpa using hm4'⟩, hcont m4 hm4'⟩
        · have hclr : lkExprPsetClearEntry ent = ent := by simp [lkExprPsetClearEntry, hu]
          dsimp only [lkExprPsetClearSlotsSpec] at hds1; rw [ite_eq_right hu] at hds1
          have hnext : _L (i + 1#64, ()) m1 := by
            apply ih (i + 1#64) m1 (by rw [hi1]; omega) (by rw [hi1]; omega)
            rw [sep_emp, hi1, htake1, hclr]; exact ⟨⟨Fi, by simpa using hm1⟩, hds1⟩
          clear ih hm1
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state0 (α := Unit) (fun _ m4 => _L (i + 1#64, ()) m4)
            (fun _J2 _ m4 hm4 => by dsimp only [Blocks.get]; sym => fsteps; tactic => exact hm4)
            (fun J2 hJ2 => ?_)
          have hJ' : J2 () m1 := hJ2 () m1 hnext
          sym => fsteps; tactic => exact hJ'
      · have hult : i.ult cap = false := by unfold BitVec.ult; rw [hcap]; simp [hilt]
        have hi_eq : i.toNat = slots.length := by omega
        rw [hi_eq, List.drop_length] at hds1; dsimp only [lkExprPsetClearSlotsSpec, Qfin] at hds1
        clear ih hm1; have hJ1 : J () m1 := hJ () m1 hds1
        sym => fsteps; tactic => exact hJ1

@[expose] def lkExprPsetDestroySpec : Spec [i64, i64] [] :=
  fun (rt, p, ()) m Q _ =>
    ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
      let Fc := lkExprPsetHdrMem p es cap len
      if es = 0#64 then
        (Fc ⋆ R) m ∧
        ∀ m', (lkExprPsetHdrMem p 0#64 0#64 0#64 ⋆ R) m' → Q () m'
      else
        ∃ (slots : List LkExprPairEntryVal),
          cap.toNat = slots.length ∧
          slots.length * 32 < 2 ^ 64 ∧
          (lkExprPsetEntriesMem es slots ⋆ Fc ⋆ R) m ∧
          lkExprPsetClearSlotsSpec rt es Fc [] slots m (fun m1 =>
            ∃ R1 : Mem 64 → Prop,
              (Fc ⋆ R1) m1 ∧
              ∀ m2, (lkExprPsetHdrMem p es cap 0#64 ⋆ R1) m2 →
                c0MheapFreeSpec (rt, es, ()) m2
                  (fun _ m3 =>
                    ∃ R2 : Mem 64 → Prop,
                      (lkExprPsetHdrMem p es cap 0#64 ⋆ R2) m3 ∧
                      ∀ m', (lkExprPsetHdrMem p 0#64 0#64 0#64 ⋆ R2) m' → Q () m')
                  (fun _ _ _ _ => False))

theorem lk_expr_pset_destroy_wp (Γ : Env)
    (hClear : Γ.Has "lk_expr_pset_clear" lkExprPsetClearSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkExprPsetDestroySpec xs m Q X → Func.wp Γ lk_expr_pset_destroy.body xs m Q X := by
  dsimp [lk_expr_pset_destroy]; rintro ⟨rt, p, ⟨⟩⟩ m Q X ⟨es, cap, len, R, hbr⟩
  unfold Func.wp lk_expr_pset_destroy_body
  dsimp only at hbr
  by_cases hes0 : es = 0#64
  · rw [ite_eq_left hes0] at hbr; rcases hbr with ⟨hm, hQ⟩
    subst hes0
    apply wp_call_of_spec; apply hClear; dsimp only [vals, Arg.val, lkExprPsetClearSpec]
    refine ⟨0#64, cap, len, R, ?_⟩
    rw [ite_eq_left rfl]
    refine ⟨hm, fun m1 hm1 => ?_⟩
    unfold lkExprPsetHdrMem at hm1
    sym =>
      fsteps
      tactic =>
        rename_i hm_end
        unfold lkExprPsetHdrMem; sep_ac hm_end
  · rw [ite_eq_right hes0] at hbr
    rcases hbr with ⟨slots, hcap, hmul_lt, hm, hloop⟩
    apply wp_call_of_spec; apply hClear; dsimp only [vals, Arg.val, lkExprPsetClearSpec]
    refine ⟨es, cap, len, R, ?_⟩
    rw [ite_eq_right hes0]
    refine ⟨slots, hcap, hmul_lt, hm, ?_⟩
    refine lkExprPsetClearSlotsSpec_mono hloop (fun m1 ⟨R1, hm1, hcont⟩ => ?_)
    refine ⟨R1, hm1, fun m2 hm2 => ?_⟩
    have hfree := hcont m2 hm2
    unfold lkExprPsetHdrMem at hm2
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        refine c0MheapFreeSpec_mono hfree (fun _ m3 ⟨R2, hm3, hQ3⟩ => ?_)
        unfold lkExprPsetHdrMem at hm3
        clear hm2 hfree hcont hm1 hm
        sym =>
          fsteps
          tactic =>
            rename_i hm_end
            unfold lkExprPsetHdrMem; sep_ac hm_end

/-! ## 6. Shared Rehash & Region Helpers -/

private theorem sameRegionsGeom_trans {r1 r2 r3 : List RegionEntry}
    (h1 : SameRegionsGeom r1 r2) (h2 : SameRegionsGeom r2 r3) : SameRegionsGeom r1 r3 := by
  refine ⟨h2.1.trans h1.1, fun k hk1 hk3 => ?_⟩
  have hk2 : k < r2.length := by have := h1.1; omega
  have a := h1.2 k hk1 hk2; have b := h2.2 k hk2 hk3
  exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

private theorem nat_testBit_of_ne_zero (n : Nat) (hne : n ≠ 0) : ∃ i : Nat, n.testBit i = true :=
  Classical.byContradiction fun hall => hne <| Nat.eq_of_testBit_eq fun i => by
    rw [Nat.zero_testBit]; cases h : n.testBit i
    · rfl
    · exact absurd ⟨i, h⟩ hall

private theorem nat_is_pow2_of_and_sub_one_eq_zero :
    ∀ n : Nat, 0 < n → n &&& (n - 1) = 0 → ∃ k : Nat, n = 2 ^ k := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos hand; by_cases h1 : n = 1; · exact ⟨0, by omega⟩
    by_cases hodd : n % 2 = 1
    · obtain ⟨i, hi⟩ := nat_testBit_of_ne_zero (n / 2) (by omega)
      have htbA : (n &&& (n - 1)).testBit (i + 1) = true := by
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ,
          show (n - 1) / 2 = n / 2 by omega, hi]; rfl
      rw [hand, Nat.zero_testBit] at htbA; cases htbA
    let m := n / 2
    have hm_and : m &&& (m - 1) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
      have h0 := congrArg (fun x => x.testBit (i + 1)) hand
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ,
        show (n - 1) / 2 = m - 1 by omega] at h0; exact h0
    obtain ⟨k, hk⟩ := ih m (by omega) (by omega) hm_and; exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩

private theorem bv64_and_sub1_eq_mod (x cap : BitVec 64)
    (hne : cap ≠ 0#64) (hpow : (cap &&& (cap - 1#64)) = 0#64) :
    (x &&& (cap - 1#64)).toNat = x.toNat % cap.toNat := by
  have hpos : 0 < cap.toNat := by
    have : cap.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := bv64_sub_toNat hpos
  have handNat : cap.toNat &&& (cap.toNat - 1) = 0 := by
    have h := congrArg BitVec.toNat hpow; rwa [BitVec.toNat_and, hsub] at h
  obtain ⟨k, hk⟩ := nat_is_pow2_of_and_sub_one_eq_zero cap.toNat hpos handNat
  rw [BitVec.toNat_and, hsub, hk, Nat.and_two_pow_sub_one_eq_mod]

private theorem pow2_probe_dist_lt {n eIdx idx : Nat} (he : eIdx < n) (hi : idx < n)
    (hne : idx ≠ eIdx) : (eIdx + n - (idx + 1) % n) % n < (eIdx + n - idx) % n := by
  by_cases hlt : idx < eIdx
  · rw [Nat.mod_eq_of_lt (by omega : idx + 1 < n),
      show eIdx + n - (idx + 1) = (eIdx - idx - 1) + n by omega,
      show eIdx + n - idx = (eIdx - idx) + n by omega,
      Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  by_cases htop : idx + 1 < n
  · rw [Nat.mod_eq_of_lt htop, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show idx + 1 = n by omega, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right,
      Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt (by omega)]; omega

private theorem pow2_bv64_probe_dist_lt {newCap idx : BitVec 64} {eIdx : Nat}
    (hnc0 : newCap ≠ 0#64) (hpow0 : (newCap &&& (newCap - 1#64)) = 0#64)
    (hncLe : newCap.toNat ≤ 0x04000000) (he : eIdx < newCap.toNat) (hi : idx.toNat < newCap.toNat)
    (hne : idx.toNat ≠ eIdx) :
    (eIdx + newCap.toNat - ((idx + 1#64) &&& (newCap - 1#64)).toNat) % newCap.toNat <
      (eIdx + newCap.toNat - idx.toNat) % newCap.toNat := by
  have hmod := bv64_and_sub1_eq_mod (idx + 1#64) newCap hnc0 hpow0
  rw [bv64_add1_toNat (by omega)] at hmod; rw [hmod]; exact pow2_probe_dist_lt he hi hne

private def countWhere {α : Type} (P : α → Prop) [DecidablePred P] : List α → Nat
  | [] => 0
  | x :: xs => (if P x then 1 else 0) + countWhere P xs

private theorem countWhere_replicate_false {α : Type} (P : α → Prop) [DecidablePred P] {a : α}
    (h : ¬ P a) : ∀ n : Nat, countWhere P (List.replicate n a) = 0
  | 0 => rfl
  | n + 1 => by
      simp only [List.replicate_succ, countWhere, ite_eq_right h, Nat.zero_add]
      exact countWhere_replicate_false P h n

private theorem countWhere_exists_not {α : Type} (P : α → Prop) [DecidablePred P] :
    ∀ (es : List α), countWhere P es < es.length → ∃ (j : Nat) (hj : j < es.length), ¬ P (es[j]'hj)
  | [], h => by simp [countWhere] at h
  | e :: es, h => by
      simp only [countWhere, List.length_cons] at h
      by_cases he : P e
      · simp only [he, ↓reduceIte] at h
        obtain ⟨j, hj, hne⟩ := countWhere_exists_not P es (by omega)
        exact ⟨j + 1, by simp; omega, hne⟩
      · exact ⟨0, Nat.zero_lt_succ _, he⟩

private theorem countWhere_set {α : Type} (P : α → Prop) [DecidablePred P] :
    ∀ (es : List α) (i : Nat) (e' : α) (hi : i < es.length),
      countWhere P (es.set i e') + (if P (es[i]'hi) then 1 else 0) =
      countWhere P es + (if P e' then 1 else 0)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => by
      simp only [List.set_cons_zero, countWhere, List.getElem_cons_zero]; omega
  | _ :: es, i + 1, e', hi => by
      have ih := countWhere_set P es i e' (by simp at hi; omega)
      simp only [List.set_cons_succ, countWhere, List.getElem_cons_succ]; omega

private theorem countWhere_append {α : Type} (P : α → Prop) [DecidablePred P] :
    ∀ (xs ys : List α), countWhere P (xs ++ ys) = countWhere P xs + countWhere P ys
  | [], _ => by simp [countWhere]
  | _ :: xs, ys => by simp [countWhere, countWhere_append P xs ys, Nat.add_assoc]

private theorem countWhere_take_succ {α : Type} (P : α → Prop) [DecidablePred P]
    (es : List α) {i : Nat} (hi : i < es.length) :
    countWhere P (es.take (i + 1)) =
      countWhere P (es.take i) + (if P (es[i]'hi) then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, countWhere_append]
  simp [countWhere]

private theorem countWhere_take_le {α : Type} (P : α → Prop) [DecidablePred P]
    (es : List α) (i : Nat) : countWhere P (es.take i) ≤ countWhere P es := by
  have h := congrArg (countWhere P) (List.take_append_drop i es)
  rw [countWhere_append] at h; omega

private theorem countWhere_take_lt {α : Type} (P : α → Prop) [DecidablePred P]
    {es : List α} {i : Nat} (hi : i < es.length) (hu : P (es[i]'hi)) :
    countWhere P (es.take i) < countWhere P es := by
  have h1 := countWhere_take_succ P es hi; have h2 := countWhere_take_le P es (i + 1)
  simp only [hu, ↓reduceIte] at h1; omega

private theorem lkExprMapCountUsed_eq :
    ∀ es : List LkExprMapEntryVal, lkExprMapCountUsed es = countWhere (·.state = 1#32) es
  | [] => rfl
  | _ :: es => by simp only [lkExprMapCountUsed, countWhere, lkExprMapCountUsed_eq es]

private theorem lkExprPsetCountUsed_eq :
    ∀ es : List LkExprPairEntryVal, lkExprPsetCountUsed es = countWhere (·.state = 1#64) es
  | [] => rfl
  | _ :: es => by simp only [lkExprPsetCountUsed, countWhere, lkExprPsetCountUsed_eq es]

private theorem region8_to_cell64 {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ F) m) : ∃ v : BitVec 64, (cell64 p v ⋆ F) m :=
  sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) hm)

private theorem region4_to_cell32 {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 4 ⋆ F) m) : ∃ v : BitVec 32, (cell (t := i32) p v ⋆ F) m :=
  sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx) hm)

theorem region_to_lkExprMapEntriesMem :
    ∀ (n : Nat) (p : BitVec 64) (cap : Nat) (F : Mem 64 → Prop) (m : Mem 64),
      n * 24 ≤ cap → cap ≤ 2 ^ 64 → (region p cap ⋆ F) m →
      ∃ es : List LkExprMapEntryVal, es.length = n ∧
        (lkExprMapEntriesMem p es ⋆ region (p + BitVec.ofNat 64 (n * 24)) (cap - n * 24) ⋆ F) m
  | 0, _, _, _, _, _, _, hm =>
      ⟨[], rfl, by
        simp only [Nat.zero_mul, BitVec.add_zero, Nat.sub_zero, lkExprMapEntriesMem, emp_sep]
        exact hm⟩
  | n + 1, p, cap, F, m, hle, hfit, hm => by
      have hsp : region p cap =
          (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 4 ⋆
           region (p + 20#64) 4 ⋆ region (p + 24#64) (cap - 24)) := by
        rw [region_split_at (a := 8) (by omega) hfit,
          region_split_at (p := p + 8#64) (a := 8) (by omega) (by omega),
          region_split_at (p := p + 8#64 + 8#64) (a := 4) (by omega) (by omega),
          region_split_at (p := p + 8#64 + 8#64 + 4#64) (a := 4) (by omega) (by omega),
          show p + 8#64 + 8#64 = p + 16#64 by bv_omega,
          show p + 16#64 + 4#64 = p + 20#64 by bv_omega,
          show p + 20#64 + 4#64 = p + 24#64 by bv_omega,
          show cap - 8 - 8 - 4 - 4 = cap - 24 by omega]; ac_rfl
      rw [hsp] at hm
      obtain ⟨k, hm1⟩ := region8_to_cell64 (F := region (p + 8#64) 8 ⋆ region (p + 16#64) 4 ⋆
        region (p + 20#64) 4 ⋆ region (p + 24#64) (cap - 24) ⋆ F) (by sep_ac hm)
      obtain ⟨v, hm2⟩ := region8_to_cell64 (F := cell64 p k ⋆ region (p + 16#64) 4 ⋆
        region (p + 20#64) 4 ⋆ region (p + 24#64) (cap - 24) ⋆ F) (by sep_ac hm1)
      obtain ⟨kh, hm3⟩ := region4_to_cell32 (F := cell64 p k ⋆ cell64 (p + 8#64) v ⋆
        region (p + 20#64) 4 ⋆ region (p + 24#64) (cap - 24) ⋆ F) (by sep_ac hm2)
      obtain ⟨st, hm4⟩ := region4_to_cell32 (F := cell64 p k ⋆ cell64 (p + 8#64) v ⋆
        cell (t := i32) (p + 16#64) kh ⋆ region (p + 24#64) (cap - 24) ⋆ F) (by sep_ac hm3)
      let e0 : LkExprMapEntryVal := ⟨k, v, kh, st⟩
      obtain ⟨es, hes_len, hm5⟩ := region_to_lkExprMapEntriesMem n (p + 24#64) (cap - 24)
        (e0.atPtr p ⋆ F) m (by omega) (by omega)
        (by unfold LkExprMapEntryVal.atPtr e0; dsimp only; sep_ac hm4)
      refine ⟨e0 :: es, by simp [hes_len], ?_⟩
      rw [lkExprMapEntriesMem,
        show p + BitVec.ofNat 64 ((n + 1) * 24) = p + 24#64 + BitVec.ofNat 64 (n * 24) by
          rw [bv64_addr_off_add]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [Nat.add_mul, Nat.add_comm],
        show cap - (n + 1) * 24 = cap - 24 - n * 24 by omega]; sep_ac hm5

theorem lkExprMapEntriesMem_to_region :
    ∀ (p : BitVec 64) (es : List LkExprMapEntryVal) (F : Mem 64 → Prop) (m : Mem 64),
      es.length * 24 ≤ 2 ^ 64 →
      (lkExprMapEntriesMem p es ⋆ F) m → (region p (es.length * 24) ⋆ F) m
  | _, [], _, _, _, hm => by
      simp only [List.length_nil, Nat.zero_mul, region_zero, lkExprMapEntriesMem] at hm ⊢; exact hm
  | p, e :: es, F, m, hfit, hm => by
      simp only [lkExprMapEntriesMem] at hm
      have hc : (region p 24 ⋆ (lkExprMapEntriesMem (p + 24#64) es ⋆ F)) m := by
        have h1 : ((region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 4 ⋆
            region (p + 20#64) 4) ⋆ (lkExprMapEntriesMem (p + 24#64) es ⋆ F)) m :=
          sep_mono (P := e.atPtr p) (fun _ hx => by
            unfold LkExprMapEntryVal.atPtr at hx
            exact sep_mono2 (sep_mono2 (sep_mono2 (fun _ => cell64_to_region8)
              (fun _ => cell64_to_region8)) (fun _ => cell_to_region))
              (fun _ => cell_to_region) _ hx) (by sep_ac hm)
        rw [region_merge_off (n := 16) (by bv_omega) rfl (by decide),
          region_merge_off (n := 20) (by bv_omega) rfl (by decide),
          region_merge_off (n := 24) (by bv_omega) rfl (by decide)] at h1; exact h1
      have h2 := lkExprMapEntriesMem_to_region (p + 24#64) es (region p 24 ⋆ F) m
        (by simp at hfit; omega) (by sep_ac hc)
      have h3 : ((region p 24 ⋆ region (p + 24#64) (es.length * 24)) ⋆ F) m := by sep_ac h2
      rw [region_merge_off (n := (e :: es).length * 24) rfl (by simp; omega) hfit] at h3; exact h3

theorem lkExprMapBuf_to_region {p cap : BitVec 64} {es : List LkExprMapEntryVal} {allocCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (he0 : p ≠ 0#64) (hlen : es.length = cap.toNat)
    (hle : cap.toNat * 24 ≤ allocCap) (hfit : allocCap ≤ 2 ^ 64)
    (hm : (lkExprMapBufFoot p cap es allocCap ⋆ F) m) : (region p allocCap ⋆ F) m := by
  unfold lkExprMapBufFoot at hm; rw [ite_eq_right he0] at hm
  have h1 := lkExprMapEntriesMem_to_region p es
    (region (p + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24) ⋆ F) m
    (by omega) (by sep_ac hm)
  rw [hlen] at h1
  have h2 : ((region p (cap.toNat * 24) ⋆
      region (p + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)) ⋆ F) m := by
    sep_ac h1
  rw [region_merge_off (n := allocCap) rfl (by omega) hfit] at h2; exact h2

theorem region_to_lkExprPsetEntriesMem :
    ∀ (n : Nat) (p : BitVec 64) (cap : Nat) (F : Mem 64 → Prop) (m : Mem 64),
      n * 32 ≤ cap → cap ≤ 2 ^ 64 → (region p cap ⋆ F) m →
      ∃ es : List LkExprPairEntryVal, es.length = n ∧
        (lkExprPsetEntriesMem p es ⋆ region (p + BitVec.ofNat 64 (n * 32)) (cap - n * 32) ⋆ F) m
  | 0, _, _, _, _, _, _, hm =>
      ⟨[], rfl, by
        simp only [Nat.zero_mul, BitVec.add_zero, Nat.sub_zero, lkExprPsetEntriesMem, emp_sep]
        exact hm⟩
  | n + 1, p, cap, F, m, hle, hfit, hm => by
      have hsp : region p cap =
          (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 4 ⋆
           region (p + 20#64) 4 ⋆ region (p + 24#64) 8 ⋆ region (p + 32#64) (cap - 32)) := by
        rw [region_split_at (a := 8) (by omega) hfit,
          region_split_at (p := p + 8#64) (a := 8) (by omega) (by omega),
          region_split_at (p := p + 8#64 + 8#64) (a := 4) (by omega) (by omega),
          region_split_at (p := p + 8#64 + 8#64 + 4#64) (a := 4) (by omega) (by omega),
          region_split_at (p := p + 8#64 + 8#64 + 4#64 + 4#64) (a := 8) (by omega) (by omega),
          show p + 8#64 + 8#64 = p + 16#64 by bv_omega,
          show p + 16#64 + 4#64 = p + 20#64 by bv_omega,
          show p + 20#64 + 4#64 = p + 24#64 by bv_omega,
          show p + 24#64 + 8#64 = p + 32#64 by bv_omega,
          show cap - 8 - 8 - 4 - 4 - 8 = cap - 32 by omega]; ac_rfl
      rw [hsp] at hm
      obtain ⟨a, hm1⟩ := region8_to_cell64 (F := region (p + 8#64) 8 ⋆ region (p + 16#64) 4 ⋆
        region (p + 20#64) 4 ⋆ region (p + 24#64) 8 ⋆ region (p + 32#64) (cap - 32) ⋆ F)
        (by sep_ac hm)
      obtain ⟨b, hm2⟩ := region8_to_cell64 (F := cell64 p a ⋆ region (p + 16#64) 4 ⋆
        region (p + 20#64) 4 ⋆ region (p + 24#64) 8 ⋆ region (p + 32#64) (cap - 32) ⋆ F)
        (by sep_ac hm1)
      obtain ⟨ha, hm3⟩ := region4_to_cell32 (F := cell64 p a ⋆ cell64 (p + 8#64) b ⋆
        region (p + 20#64) 4 ⋆ region (p + 24#64) 8 ⋆ region (p + 32#64) (cap - 32) ⋆ F)
        (by sep_ac hm2)
      obtain ⟨hb, hm4⟩ := region4_to_cell32 (F := cell64 p a ⋆ cell64 (p + 8#64) b ⋆
        cell (t := i32) (p + 16#64) ha ⋆ region (p + 24#64) 8 ⋆
        region (p + 32#64) (cap - 32) ⋆ F) (by sep_ac hm3)
      obtain ⟨st, hm5⟩ := region8_to_cell64 (F := cell64 p a ⋆ cell64 (p + 8#64) b ⋆
        cell (t := i32) (p + 16#64) ha ⋆ cell (t := i32) (p + 20#64) hb ⋆
        region (p + 32#64) (cap - 32) ⋆ F) (by sep_ac hm4)
      let e0 : LkExprPairEntryVal := ⟨a, b, ha, hb, st⟩
      obtain ⟨es, hes_len, hm6⟩ := region_to_lkExprPsetEntriesMem n (p + 32#64) (cap - 32)
        (e0.atPtr p ⋆ F) m (by omega) (by omega)
        (by unfold LkExprPairEntryVal.atPtr e0; dsimp only; sep_ac hm5)
      refine ⟨e0 :: es, by simp [hes_len], ?_⟩
      rw [lkExprPsetEntriesMem,
        show p + BitVec.ofNat 64 ((n + 1) * 32) = p + 32#64 + BitVec.ofNat 64 (n * 32) by
          rw [bv64_addr_off_add]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [Nat.add_mul, Nat.add_comm],
        show cap - (n + 1) * 32 = cap - 32 - n * 32 by omega]; sep_ac hm6

theorem lkExprPsetEntriesMem_to_region :
    ∀ (p : BitVec 64) (es : List LkExprPairEntryVal) (F : Mem 64 → Prop) (m : Mem 64),
      es.length * 32 ≤ 2 ^ 64 →
      (lkExprPsetEntriesMem p es ⋆ F) m → (region p (es.length * 32) ⋆ F) m
  | _, [], _, _, _, hm => by
      simp only [List.length_nil, Nat.zero_mul, region_zero, lkExprPsetEntriesMem] at hm ⊢; exact hm
  | p, e :: es, F, m, hfit, hm => by
      simp only [lkExprPsetEntriesMem] at hm
      have hc : (region p 32 ⋆ (lkExprPsetEntriesMem (p + 32#64) es ⋆ F)) m := by
        have h1 : ((region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 4 ⋆
            region (p + 20#64) 4 ⋆ region (p + 24#64) 8) ⋆
            (lkExprPsetEntriesMem (p + 32#64) es ⋆ F)) m :=
          sep_mono (P := e.atPtr p) (fun _ hx => by
            unfold LkExprPairEntryVal.atPtr at hx
            exact sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2 (fun _ => cell64_to_region8)
              (fun _ => cell64_to_region8)) (fun _ => cell_to_region))
              (fun _ => cell_to_region)) (fun _ => cell64_to_region8) _ hx) (by sep_ac hm)
        rw [region_merge_off (n := 16) (by bv_omega) rfl (by decide),
          region_merge_off (n := 20) (by bv_omega) rfl (by decide),
          region_merge_off (n := 24) (by bv_omega) rfl (by decide),
          region_merge_off (n := 32) (by bv_omega) rfl (by decide)] at h1; exact h1
      have h2 := lkExprPsetEntriesMem_to_region (p + 32#64) es (region p 32 ⋆ F) m
        (by simp at hfit; omega) (by sep_ac hc)
      have h3 : ((region p 32 ⋆ region (p + 32#64) (es.length * 32)) ⋆ F) m := by sep_ac h2
      rw [region_merge_off (n := (e :: es).length * 32) rfl (by simp; omega) hfit] at h3; exact h3

theorem lkExprPsetBuf_to_region {p cap : BitVec 64} {es : List LkExprPairEntryVal} {allocCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (he0 : p ≠ 0#64) (hlen : es.length = cap.toNat)
    (hle : cap.toNat * 32 ≤ allocCap) (hfit : allocCap ≤ 2 ^ 64)
    (hm : (lkExprPsetBufFoot p cap es allocCap ⋆ F) m) : (region p allocCap ⋆ F) m := by
  unfold lkExprPsetBufFoot at hm; rw [ite_eq_right he0] at hm
  have h1 := lkExprPsetEntriesMem_to_region p es
    (region (p + BitVec.ofNat 64 (cap.toNat * 32)) (allocCap - cap.toNat * 32) ⋆ F) m
    (by omega) (by sep_ac hm)
  rw [hlen] at h1
  have h2 : ((region p (cap.toNat * 32) ⋆
      region (p + BitVec.ofNat 64 (cap.toNat * 32)) (allocCap - cap.toNat * 32)) ⋆ F) m := by
    sep_ac h1
  rw [region_merge_off (n := allocCap) rfl (by omega) hfit] at h2; exact h2

/-! ## 7. `lk_expr_map_rehash` -/

private theorem emap_mem_set_iff_used {es : List LkExprMapEntryVal} {idx : Nat}
    {k v : BitVec 64} {kh : BitVec 32} (hi : idx < es.length) (hnu : (es[idx]'hi).state ≠ 1#32)
    {xk xv : BitVec 64} {xkh : BitVec 32} :
    (∃ e ∈ es.set idx ⟨k, v, kh, 1#32⟩,
      e.state = 1#32 ∧ e.key = xk ∧ e.val = xv ∧ e.keyHash = xkh) ↔
    ((xk = k ∧ xv = v ∧ xkh = kh) ∨
      ∃ e ∈ es, e.state = 1#32 ∧ e.key = xk ∧ e.val = xv ∧ e.keyHash = xkh) := by
  constructor
  · rintro ⟨e, he, hst, rfl, rfl, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [List.length_set] at hj; by_cases hji : j = idx
    · subst hji; rw [List.getElem_set_self] at *; exact Or.inl ⟨rfl, rfl, rfl⟩
    · rw [List.getElem_set_ne (Ne.symm hji)] at hst ⊢
      exact Or.inr ⟨es[j]'hj, List.getElem_mem hj, hst, rfl, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨e, he, hst, rfl, rfl, rfl⟩)
    · exact ⟨⟨xk, xv, xkh, 1#32⟩, by
        have h := List.getElem_mem (l := es.set idx ⟨xk, xv, xkh, 1#32⟩) (n := idx) (by simp [hi])
        rw [List.getElem_set_self] at h; exact h, rfl, rfl, rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hji : j ≠ idx := fun heq => by subst heq; exact hnu hst
      exact ⟨es[j]'hj, by
        have h := List.getElem_mem (l := es.set idx ⟨k, v, kh, 1#32⟩) (n := j) (by simp [hj])
        rw [List.getElem_set_ne (Ne.symm hji)] at h; exact h, hst, rfl, rfl, rfl⟩

private abbrev lkExprMapRehashLoopInv (es : List LkExprMapEntryVal)
    (newCap i : Nat) (ne : List LkExprMapEntryVal) : Prop :=
  ne.length = newCap ∧ lkExprMapCountUsed ne = lkExprMapCountUsed (es.take i) ∧
  (∀ e ∈ ne, e.state = 0#32 ∨ e.state = 1#32) ∧
  (∀ k v kh, (∃ e ∈ ne, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh) ↔
    (∃ e ∈ es.take i, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh))

private theorem emapRehashInitProps (n : Nat) :
    let z := List.replicate n LkExprMapEntryVal.empty
    z.length = n ∧ lkExprMapCountUsed z = 0 ∧ (∀ e ∈ z, e.state = 0#32 ∨ e.state = 1#32) ∧
    (∀ k v kh, ¬ ∃ e ∈ z, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh) :=
  ⟨List.length_replicate, by
     rw [lkExprMapCountUsed_eq]
     exact countWhere_replicate_false _ (by decide) n,
   fun _ he => Or.inl (by have := List.eq_of_mem_replicate he; subst this; rfl),
   fun _ _ _ ⟨_, he, hst, _⟩ => by
     have := List.eq_of_mem_replicate he; subst this; exact absurd hst (by decide)⟩

private theorem emapRehashInsertStep {es neC : List LkExprMapEntryVal} {newCap i idx : Nat}
    (hnelen : neC.length = newCap) (hiB : i < es.length) (hidxB : idx < neC.length)
    (hused : (es[i]'hiB).state = 1#32) (hst1 : (neC[idx]'hidxB).state ≠ 1#32)
    (hcnt : lkExprMapCountUsed neC = lkExprMapCountUsed (es.take i))
    (hst : ∀ e ∈ neC, e.state = 0#32 ∨ e.state = 1#32)
    (hmem : ∀ k v kh, (∃ e ∈ neC, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh) ↔
      (∃ e ∈ es.take i, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh)) :
    let e0 := es[i]'hiB
    lkExprMapRehashLoopInv es newCap (i + 1) (neC.set idx ⟨e0.key, e0.val, e0.keyHash, 1#32⟩) := by
  have hcs := countWhere_set (·.state = 1#32) neC idx
    ⟨(es[i]'hiB).key, (es[i]'hiB).val, (es[i]'hiB).keyHash, 1#32⟩ hidxB
  simp only [← lkExprMapCountUsed_eq, hst1, ↓reduceIte] at hcs
  have hts := countWhere_take_succ (·.state = 1#32) es hiB
  simp only [← lkExprMapCountUsed_eq, hused, ↓reduceIte] at hts
  refine ⟨by simp [hnelen], by omega, fun e he => ?_, fun k v kh => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he; rw [List.length_set] at hj
    by_cases hji : j = idx; · subst hji; simp
    rw [List.getElem_set_ne (Ne.symm hji)]; exact hst _ (List.getElem_mem hj)
  · rw [emap_mem_set_iff_used hidxB hst1, hmem k v kh, List.take_add_one,
      List.getElem?_eq_getElem hiB, Option.toList_some]
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨e, he, h1, h2, h3, h4⟩)
      · exact ⟨es[i]'hiB, List.mem_append_right _ List.mem_cons_self, hused, rfl, rfl, rfl⟩
      · exact ⟨e, List.mem_append_left _ he, h1, h2, h3, h4⟩
    · rintro ⟨e, he, h1, h2, h3, h4⟩; rcases List.mem_append.mp he with hL | hR
      · exact Or.inr ⟨e, hL, h1, h2, h3, h4⟩
      · rw [List.mem_singleton] at hR; subst hR; exact Or.inl ⟨h2.symm, h3.symm, h4.symm⟩

private theorem emapRehashSkipStep {es neC : List LkExprMapEntryVal} {i : Nat}
    (hiB : i < es.length) (hnu : (es[i]'hiB).state ≠ 1#32)
    (hcnt : lkExprMapCountUsed neC = lkExprMapCountUsed (es.take i))
    (hmem : ∀ k v kh, (∃ e ∈ neC, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh) ↔
      (∃ e ∈ es.take i, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh)) :
    lkExprMapCountUsed neC = lkExprMapCountUsed (es.take (i + 1)) ∧
    (∀ k v kh, (∃ e ∈ neC, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh) ↔
      (∃ e ∈ es.take (i + 1), e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh)) := by
  have hts := countWhere_take_succ (·.state = 1#32) es hiB
  simp only [← lkExprMapCountUsed_eq, hnu, ↓reduceIte] at hts
  refine ⟨by omega, fun k v kh => ?_⟩
  rw [hmem k v kh, List.take_add_one, List.getElem?_eq_getElem hiB, Option.toList_some]
  constructor
  · rintro ⟨e, he, h1, h2, h3, h4⟩; exact ⟨e, List.mem_append_left _ he, h1, h2, h3, h4⟩
  · rintro ⟨e, he, h1, h2, h3, h4⟩; rcases List.mem_append.mp he with hL | hR
    · exact ⟨e, hL, h1, h2, h3, h4⟩
    · rw [List.mem_singleton] at hR; subst hR; exact absurd h1 hnu

@[expose] def lkExprMapRehashSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, p, newCap, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (entries cap len : BitVec 64)
      (es : List LkExprMapEntryVal) (oldAllocCap : Nat) (R : Mem 64 → Prop),
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
        lkExprMapCountUsed es ≤ len.toNat ∧
        cap.toNat * 24 ≤ oldAllocCap ∧ oldAllocCap ≤ 2 ^ 64 ∧ live entries = some oldAllocCap) ∧
      let oldFoot := lkExprMapBufFoot entries cap es oldAllocCap
      (MultiHeapInv rt regs live ⋆ lkExprMapHdrMem p entries cap len ⋆ oldFoot ⋆ R) m ∧
      ∀ ok m',
        ((ok = 0#64 ∧
          (newCap = 0#64 ∨ (newCap &&& (newCap - 1#64)) ≠ 0#64 ∨
           0x04000000 < newCap.toNat ∨ newCap.toNat ≤ len.toNat ∨
           MultiMayOom regs (newCap.toNat * 24)) ∧
          (MultiHeapInv rt regs live ⋆ lkExprMapHdrMem p entries cap len ⋆ oldFoot ⋆ R) m') ∨
         (ok = 1#64 ∧ newCap ≠ 0#64 ∧ (newCap &&& (newCap - 1#64)) = 0#64 ∧
          newCap.toNat ≤ 0x04000000 ∧ len.toNat < newCap.toNat ∧
          ∃ (regs' : List RegionEntry) (ne : BitVec 64)
            (newEs : List LkExprMapEntryVal) (newAllocCap : Nat),
            let live' :=
              if entries = 0#64 then AllocMap.insert live ne newAllocCap
              else (AllocMap.insert live ne newAllocCap).erase entries
            SameRegionsGeom regs regs' ∧ ne ≠ 0#64 ∧ ne.toNat % 16 = 0 ∧
            live ne = none ∧ newCap.toNat * 24 ≤ newAllocCap ∧ newAllocCap ≤ 2 ^ 64 ∧
            newEs.length = newCap.toNat ∧
            lkExprMapCountUsed newEs = (if entries = 0#64 then 0 else lkExprMapCountUsed es) ∧
            (∀ e ∈ newEs, e.state = 0#32 ∨ e.state = 1#32) ∧
            (∀ k v kh,
              (∃ e ∈ newEs, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh) ↔
              (entries ≠ 0#64 ∧
                ∃ e ∈ es, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh)) ∧
            (MultiHeapInv rt regs' live' ⋆ lkExprMapHdrMem p ne newCap len ⋆
             lkExprMapBufFoot ne newCap newEs newAllocCap ⋆ R) m')) →
        Q (ok, ()) m'

theorem lk_expr_map_rehash_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkExprMapRehashSpec xs m Q X → Func.wp Γ lk_expr_map_rehash.body xs m Q X := by
  rintro ⟨rt, p, newCap, ⟨⟩⟩ m Q X
    ⟨regs, live, entries, cap, len, es, oldAllocCap, R, hes, hm, hQ⟩
  dsimp only [Func.wp, lk_expr_map_rehash, lk_expr_map_rehash_body]
  let oldFoot := lkExprMapBufFoot entries cap es oldAllocCap; unfold lkExprMapHdrMem at hm
  by_cases hnc0 : newCap = 0#64
  · subst hnc0; sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inl rfl, by unfold lkExprMapHdrMem; sep_ac hm⟩
  by_cases hpow : (newCap &&& (newCap - 1#64)) ≠ 0#64
  · sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inl hpow), by unfold lkExprMapHdrMem; sep_ac hm⟩
  have hpow0 : (newCap &&& (newCap - 1#64)) = 0#64 := Classical.not_not.mp hpow
  by_cases hbig : 0x04000000 < newCap.toNat
  · have hugt : (0x04000000#64 : BitVec 64).ult newCap = true := by simp [BitVec.ult, hbig]
    sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hbig)), by unfold lkExprMapHdrMem; sep_ac hm⟩
  have hugt : (0x04000000#64 : BitVec 64).ult newCap = false := by simp [BitVec.ult, hbig]
  by_cases hle : newCap.toNat ≤ len.toNat
  · have hule : newCap.ule len = true := by simp [BitVec.ule, hle]
    sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hle))),
        by unfold lkExprMapHdrMem; sep_ac hm⟩
  have hule : newCap.ule len = false := by simp [BitVec.ule, hle]
  have hnc_le : newCap.toNat ≤ 0x04000000 := by omega
  have hlen_lt : len.toNat < newCap.toNat := by omega
  have hmul24 : (newCap * (24 : BitVec 64)).toNat = newCap.toNat * 24 := by
    rw [BitVec.toNat_mul, show (24 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hMalloc _ _ _ _ ?_; dsimp only [c0MheapMallocSpec, vals, Arg.val]
  refine ⟨regs, live, cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
    oldFoot ⋆ R, by dsimp only [oldFoot]; sep_ac hm, fun raw m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
    ⟨regs1, newAllocCap, hgeom1, hrawNe, hrawAl, hrawLe, _, _, _, hrawFit, hrawNone, hm1⟩
  · rw [hmul24] at hoom; sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr hoom))),
        by unfold lkExprMapHdrMem; dsimp only [oldFoot] at hm1; sep_ac hm1⟩
  rw [hmul24] at hrawLe
  let newTail := region (raw + BitVec.ofNat 64 (newCap.toNat * 24))
    (newAllocCap - newCap.toNat * 24)
  let F1 := MultiHeapInv rt regs1 (AllocMap.insert live raw newAllocCap) ⋆ cell64 p entries ⋆
    cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆ oldFoot ⋆ newTail ⋆ R
  obtain ⟨ne0, hne0_len, hm1a⟩ := region_to_lkExprMapEntriesMem newCap.toNat raw newAllocCap
    (MultiHeapInv rt regs1 (AllocMap.insert live raw newAllocCap) ⋆ cell64 p entries ⋆
     cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆ oldFoot ⋆ R)
    m1 hrawLe (by omega) (by sep_ac hm1)
  clear hm1 hm
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkExprMapEntryVal)
    (fun st => (st.1, ())) (fun st => newCap.toNat - st.1.toNat)
    (fun st => st.1.toNat ≤ newCap.toNat ∧ st.2.length = newCap.toNat ∧
      ∀ j, j < st.1.toNat → st.2[j]? = some LkExprMapEntryVal.empty)
    (fun st => lkExprMapEntriesMem raw st.2) F1
    (fun _ hL => hL (0#64, ne0) m1 ⟨Nat.zero_le _, hne0_len, fun _ h => by simp at h⟩
      (by dsimp only [F1, newTail]; sep_ac hm1a))
    fun _ ⟨i, neCur⟩ m2 ⟨hile, hnelen, hall⟩ hm2 ih => ?_
  dsimp only [Blocks.get] at hile hnelen hall hm2 ⊢
  by_cases hilt : i.toNat < newCap.toNat
  · have hult : i.ult newCap = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_toNat (a := i) (by omega); have hiB : i.toNat < neCur.length := by omega
    obtain ⟨R', hslot, hClose⟩ := lkExprMapEntriesMem_focus_frame (m := m2) hiB hm2
    rw [bv64_mul24_eq i (by omega)] at hslot hClose; unfold LkExprMapEntryVal.atPtr at hslot
    sym => fsteps; tactic =>
      rename_i hm3
      refine ih (i + 1#64, neCur.set i.toNat LkExprMapEntryVal.empty) _ (by dsimp only; omega)
        ⟨by dsimp only; omega, by simp [hnelen], fun j hj => by
          dsimp only at hj ⊢; by_cases hji : j = i.toNat
          · subst hji; simp [hnelen, hilt]
          · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hall j (by omega)⟩
        (hClose F1 LkExprMapEntryVal.empty _
          (by unfold LkExprMapEntryVal.atPtr LkExprMapEntryVal.empty; sep_ac hm3))
  have hult : i.ult newCap = false := by simp [BitVec.ult, hilt]
  have hneEq := list_eq_replicate_of_all hnelen (fun j hj => hall j (by omega)); subst hneEq
  obtain ⟨hziL, hziC, hziS, hziM⟩ := emapRehashInitProps newCap.toNat; dsimp only [F1] at hm2
  clear ih hm1a
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group
    (fun _ mJ => ∃ (regsJ : List RegionEntry) (neJ : List LkExprMapEntryVal),
      let liveJ := if entries = 0#64 then AllocMap.insert live raw newAllocCap
        else (AllocMap.insert live raw newAllocCap).erase entries
      SameRegionsGeom regs regsJ ∧ neJ.length = newCap.toNat ∧
      lkExprMapCountUsed neJ = (if entries = 0#64 then 0 else lkExprMapCountUsed es) ∧
      (∀ e ∈ neJ, e.state = 0#32 ∨ e.state = 1#32) ∧
      (∀ k v kh, (∃ e ∈ neJ, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh) ↔
        (entries ≠ 0#64 ∧ ∃ e ∈ es, e.state = 1#32 ∧ e.key = k ∧ e.val = v ∧ e.keyHash = kh)) ∧
      (MultiHeapInv rt regsJ liveJ ⋆ cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
       cell64 (p + 16#64) len ⋆ lkExprMapEntriesMem raw neJ ⋆ newTail ⋆ R) mJ)
    (fun _ _ mJ ⟨regsJ, neJ, hgeomJ, hlenJ, hcntJ, hstJ, hmemJ, hmJ⟩ => ?_) (fun J hJ => ?_)
  · sym => fsteps; tactic =>
      rename_i hmEnd
      refine Or.inr ⟨rfl, hnc0, hpow0, hnc_le, hlen_lt, regsJ, raw, neJ, newAllocCap, hgeomJ,
        hrawNe, hrawAl, hrawNone, hrawLe, by omega, hlenJ, hcntJ, hstJ, hmemJ, ?_⟩
      unfold lkExprMapHdrMem lkExprMapBufFoot; rw [ite_eq_right hrawNe]
      dsimp only [newTail] at hmEnd; sep_ac hmEnd
  by_cases he0 : entries = 0#64
  · subst he0; dsimp only [oldFoot, lkExprMapBufFoot] at hm2
    simp only [↓reduceIte, sep_emp] at hm2
    sym => fsteps; tactic =>
      refine ⟨regs1, _, hgeom1, hziL, hziC, hziS,
        fun k v kh => ⟨fun h => absurd h (hziM k v kh), fun ⟨hc, _⟩ => absurd rfl hc⟩, ?_⟩
      simp only [↓reduceIte]; sep_ac hm2
  have ⟨hesLen, hcapLt, hcntLe, hcapLe, holdFit, hliveOld⟩ := hes he0
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkExprMapEntryVal)
    (fun st => (st.1, ())) (fun st => cap.toNat - st.1.toNat)
    (fun st => st.1.toNat ≤ cap.toNat ∧ lkExprMapRehashLoopInv es newCap.toNat st.1.toNat st.2)
    (fun st => lkExprMapEntriesMem raw st.2) F1
    (fun _ hL => hL (0#64, _) m2
      ⟨Nat.zero_le _, hziL, by simp [hziC, lkExprMapCountUsed], hziS,
        fun k v kh => ⟨fun h => absurd h (hziM k v kh), fun ⟨_, he, _⟩ => by simp at he⟩⟩
      (by dsimp only [F1]; sep_ac hm2))
    fun _ ⟨i, neC⟩ m3 ⟨hile, hnelen, hcnt, hst, hmem⟩ hm3 ih => ?_
  dsimp only [Blocks.get] at hile hnelen hcnt hst hmem hm3 ⊢
  by_cases hilt : i.toNat < cap.toNat
  · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_toNat (a := i) (by omega); have hiB : i.toNat < es.length := by omega
    let cur := es[i.toNat]'hiB
    obtain ⟨Rold, hslotOld, hCloseOld⟩ := lkExprMapEntriesMem_focus_frame (base := entries)
      (m := m3) hiB
      (F := lkExprMapEntriesMem raw neC ⋆
        MultiHeapInv rt regs1 (AllocMap.insert live raw newAllocCap) ⋆
        cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (oldAllocCap - cap.toNat * 24) ⋆
        newTail ⋆ R)
      (by dsimp only [F1, oldFoot, lkExprMapBufFoot] at hm3
          rw [ite_eq_right he0] at hm3; sep_ac hm3)
    rw [bv64_mul24_eq i (by omega)] at hslotOld hCloseOld
    unfold LkExprMapEntryVal.atPtr at hslotOld
    sym => fsteps_nogrp; ftactic =>
    refine wp_join_group
      (fun _ mN => ∃ neN, lkExprMapRehashLoopInv es newCap.toNat (i.toNat + 1) neN ∧
        (lkExprMapEntriesMem raw neN ⋆ F1) mN)
      (fun _ _ mN ⟨neN, hinvN, hmN⟩ => ?_) (fun JN hJN => ?_)
    · sym => fsteps; tactic =>
        exact ih (i + 1#64, neN) mN (by dsimp only; omega)
          ⟨by dsimp only; omega, by simpa [hi1] using hinvN⟩ hmN
    by_cases hused : cur.state = 1#32
    · have hcntLt : countWhere (·.state = 1#32) neC < neC.length := by
        have := countWhere_take_lt (·.state = 1#32) hiB hused
        simp only [← lkExprMapCountUsed_eq] at this ⊢; omega
      obtain ⟨eIdx, heIdx, hneU⟩ := countWhere_exists_not (·.state = 1#32) neC hcntLt
      have heIdxLt : eIdx < newCap.toNat := by omega
      clear hm3
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
      sym => fsteps_nogrp; ftactic =>
      refine wp_while_record_pure (ts := [i64]) (α := BitVec 64) (fun idx => (idx, ()))
        (fun idx => (eIdx + newCap.toNat - idx.toNat) % newCap.toNat)
        (fun idx => idx.toNat < newCap.toNat)
        (fun _ hL => hL (lkHashU64 (cur.keyHash.setWidth 64) &&& (newCap - 1#64))
          (bv64_and_sub1_lt _ _ hnc0))
        fun _ idx hiltIdx ihIdx => ?_
      dsimp only [Blocks.get] at hiltIdx ⊢; have hidxB : idx.toNat < neC.length := by omega
      let FBase := MultiHeapInv rt regs1 (AllocMap.insert live raw newAllocCap) ⋆
        cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (oldAllocCap - cap.toNat * 24) ⋆
        newTail ⋆ R
      obtain ⟨Rne, hslotNe, hCloseNe⟩ := lkExprMapEntriesMem_focus_frame (m := m3) hidxB
        (F := cur.atPtr (entries + i * 24#64) ⋆ Rold ⋆ FBase)
        (by unfold LkExprMapEntryVal.atPtr; dsimp only [FBase]; sep_ac hslotOld)
      rw [bv64_mul24_eq idx (by omega)] at hslotNe hCloseNe
      unfold LkExprMapEntryVal.atPtr at hslotNe
      have hslotBoth :
          (cell64 (raw + idx * 24#64) (neC[idx.toNat]'hidxB).key ⋆
           cell64 (raw + idx * 24#64 + 8#64) (neC[idx.toNat]'hidxB).val ⋆
           cell (t := i32) (raw + idx * 24#64 + 16#64) (neC[idx.toNat]'hidxB).keyHash ⋆
           cell (t := i32) (raw + idx * 24#64 + 20#64) (neC[idx.toNat]'hidxB).state ⋆
           cell64 (entries + i * 24#64) cur.key ⋆
           cell64 (entries + i * 24#64 + 8#64) cur.val ⋆
           cell (t := i32) (entries + i * 24#64 + 16#64) cur.keyHash ⋆
           cell (t := i32) (entries + i * 24#64 + 20#64) cur.state ⋆
           (Rne ⋆ Rold ⋆ FBase)) m3 := by sep_ac hslotNe
      clear hslotNe hslotOld
      by_cases hst1 : (neC[idx.toNat]'hidxB).state = 1#32
      · have hdist := pow2_bv64_probe_dist_lt hnc0 hpow0 hnc_le heIdxLt hiltIdx
          (fun heq => by subst heq; exact hneU hst1)
        sym =>
          fsteps
          · tactic => exact hdist
          · tactic => exact bv64_and_sub1_lt _ _ hnc0
      clear ihIdx
      sym => fsteps; tactic =>
        rename_i m4 hm4
        have hm4' := hCloseNe (cur.atPtr (entries + i * 24#64) ⋆ Rold ⋆ FBase)
          ⟨cur.key, cur.val, cur.keyHash, 1#32⟩ m4
          (by unfold LkExprMapEntryVal.atPtr; framecalc using hm4)
        have hm4'' := hCloseOld (lkExprMapEntriesMem raw
            (neC.set idx.toNat ⟨cur.key, cur.val, cur.keyHash, 1#32⟩) ⋆ FBase) cur _
          (by sep_ac hm4')
        rw [List.set_getElem_self] at hm4''
        refine ⟨_, emapRehashInsertStep hnelen hiB hidxB hused hst1 hcnt hst hmem, ?_⟩
        dsimp only [F1, oldFoot, lkExprMapBufFoot, FBase] at hm4'' ⊢
        rw [ite_eq_right he0]; sep_ac hm4''
    sym => fsteps; tactic =>
      obtain ⟨a, b⟩ := emapRehashSkipStep hiB hused hcnt hmem; exact ⟨neC, ⟨hnelen, a, hst, b⟩, hm3⟩
  have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
  rw [show es.take i.toNat = es by
    rw [show i.toNat = cap.toNat by omega, ← hesLen, List.take_length]] at hcnt hmem
  have hneEntries : raw ≠ entries := fun heq => by
    subst heq; rw [hrawNone] at hliveOld; nomatch hliveOld
  have hm3_reg := lkExprMapBuf_to_region he0 hesLen hcapLe holdFit
    (F := MultiHeapInv rt regs1 (AllocMap.insert live raw newAllocCap) ⋆ cell64 p entries ⋆
      cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆ lkExprMapEntriesMem raw neC ⋆ newTail ⋆ R)
    (by dsimp only [F1, oldFoot] at hm3; sep_ac hm3)
  sym => fsteps; ftactic =>
  apply wp_call_of_spec; refine hFree _ _ _ _ ?_; dsimp only [c0MheapFreeSpec, vals, Arg.val]
  refine ⟨regs1, AllocMap.insert live raw newAllocCap, cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
    cell64 (p + 16#64) len ⋆ lkExprMapEntriesMem raw neC ⋆ newTail ⋆ R, ?_⟩
  rw [ite_eq_right he0]
  refine ⟨oldAllocCap, by rw [AllocMap.insert_ne _ (Ne.symm hneEntries)]; exact hliveOld,
    by sep_ac hm3_reg, fun regs2 m4 hgeom2 hm4 => ?_⟩
  sym => fsteps; tactic =>
    refine ⟨regs2, neC, sameRegionsGeom_trans hgeom1 hgeom2, hnelen, by simp [he0, hcnt], hst,
      fun k v kh => by simp [he0, hmem k v kh], ?_⟩
    rw [ite_eq_right he0]; sep_ac hm4

/-! ## 8. `lk_expr_pset_rehash` -/

private theorem pset_mem_set_iff_used {es : List LkExprPairEntryVal} {idx : Nat}
    {a b : BitVec 64} {ha hb : BitVec 32} (hi : idx < es.length) (hnu : (es[idx]'hi).state ≠ 1#64)
    {xa xb : BitVec 64} {xha xhb : BitVec 32} :
    (∃ e ∈ es.set idx ⟨a, b, ha, hb, 1#64⟩,
      e.state = 1#64 ∧ e.a = xa ∧ e.b = xb ∧ e.ha = xha ∧ e.hb = xhb) ↔
    ((xa = a ∧ xb = b ∧ xha = ha ∧ xhb = hb) ∨
      ∃ e ∈ es, e.state = 1#64 ∧ e.a = xa ∧ e.b = xb ∧ e.ha = xha ∧ e.hb = xhb) := by
  constructor
  · rintro ⟨e, he, hst, rfl, rfl, rfl, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [List.length_set] at hj; by_cases hji : j = idx
    · subst hji; rw [List.getElem_set_self] at *; exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    · rw [List.getElem_set_ne (Ne.symm hji)] at hst ⊢
      exact Or.inr ⟨es[j]'hj, List.getElem_mem hj, hst, rfl, rfl, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨e, he, hst, rfl, rfl, rfl, rfl⟩)
    · exact ⟨⟨xa, xb, xha, xhb, 1#64⟩, by
        have h := List.getElem_mem (l := es.set idx ⟨xa, xb, xha, xhb, 1#64⟩) (n := idx)
          (by simp [hi])
        rw [List.getElem_set_self] at h; exact h, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hji : j ≠ idx := fun heq => by subst heq; exact hnu hst
      exact ⟨es[j]'hj, by
        have h := List.getElem_mem (l := es.set idx ⟨a, b, ha, hb, 1#64⟩) (n := j) (by simp [hj])
        rw [List.getElem_set_ne (Ne.symm hji)] at h; exact h, hst, rfl, rfl, rfl, rfl⟩

private abbrev lkExprPsetRehashLoopInv (es : List LkExprPairEntryVal)
    (newCap i : Nat) (ne : List LkExprPairEntryVal) : Prop :=
  ne.length = newCap ∧ lkExprPsetCountUsed ne = lkExprPsetCountUsed (es.take i) ∧
  (∀ e ∈ ne, e.state = 0#64 ∨ e.state = 1#64) ∧
  (∀ a b ha hb,
    (∃ e ∈ ne, e.state = 1#64 ∧ e.a = a ∧ e.b = b ∧ e.ha = ha ∧ e.hb = hb) ↔
    (∃ e ∈ es.take i, e.state = 1#64 ∧ e.a = a ∧ e.b = b ∧ e.ha = ha ∧ e.hb = hb))

private theorem psetRehashInitProps (n : Nat) :
    let z := List.replicate n LkExprPairEntryVal.empty
    z.length = n ∧ lkExprPsetCountUsed z = 0 ∧ (∀ e ∈ z, e.state = 0#64 ∨ e.state = 1#64) ∧
    (∀ a b ha hb, ¬ ∃ e ∈ z, e.state = 1#64 ∧ e.a = a ∧ e.b = b ∧ e.ha = ha ∧ e.hb = hb) :=
  ⟨List.length_replicate, by
     rw [lkExprPsetCountUsed_eq]
     exact countWhere_replicate_false _ (by decide) n,
   fun _ he => Or.inl (by have := List.eq_of_mem_replicate he; subst this; rfl),
   fun _ _ _ _ ⟨_, he, hst, _⟩ => by
     have := List.eq_of_mem_replicate he; subst this; exact absurd hst (by decide)⟩

private theorem psetRehashInsertStep {es neC : List LkExprPairEntryVal} {newCap i idx : Nat}
    (hnelen : neC.length = newCap) (hiB : i < es.length) (hidxB : idx < neC.length)
    (hused : (es[i]'hiB).state = 1#64) (hst1 : (neC[idx]'hidxB).state ≠ 1#64)
    (hcnt : lkExprPsetCountUsed neC = lkExprPsetCountUsed (es.take i))
    (hst : ∀ e ∈ neC, e.state = 0#64 ∨ e.state = 1#64)
    (hmem : ∀ a b ha hb,
      (∃ e ∈ neC, e.state = 1#64 ∧ e.a = a ∧ e.b = b ∧ e.ha = ha ∧ e.hb = hb) ↔
      (∃ e ∈ es.take i, e.state = 1#64 ∧ e.a = a ∧ e.b = b ∧ e.ha = ha ∧ e.hb = hb)) :
    let e0 := es[i]'hiB
    lkExprPsetRehashLoopInv es newCap (i + 1)
      (neC.set idx ⟨e0.a, e0.b, e0.ha, e0.hb, 1#64⟩) := by
  have hcs := countWhere_set (·.state = 1#64) neC idx
    ⟨(es[i]'hiB).a, (es[i]'hiB).b, (es[i]'hiB).ha, (es[i]'hiB).hb, 1#64⟩ hidxB
  simp only [← lkExprPsetCountUsed_eq, hst1, ↓reduceIte] at hcs
  have hts := countWhere_take_succ (·.state = 1#64) es hiB
  simp only [← lkExprPsetCountUsed_eq, hused, ↓reduceIte] at hts
  refine ⟨by simp [hnelen], by omega, fun e he => ?_, fun a b ha hb => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he; rw [List.length_set] at hj
    by_cases hji : j = idx; · subst hji; simp
    rw [List.getElem_set_ne (Ne.symm hji)]; exact hst _ (List.getElem_mem hj)
  · rw [pset_mem_set_iff_used hidxB hst1, hmem a b ha hb, List.take_add_one,
      List.getElem?_eq_getElem hiB, Option.toList_some]
    constructor
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨e, he, h1, h2, h3, h4, h5⟩)
      · exact ⟨es[i]'hiB, List.mem_append_right _ List.mem_cons_self, hused, rfl, rfl, rfl, rfl⟩
      · exact ⟨e, List.mem_append_left _ he, h1, h2, h3, h4, h5⟩
    · rintro ⟨e, he, h1, h2, h3, h4, h5⟩; rcases List.mem_append.mp he with hL | hR
      · exact Or.inr ⟨e, hL, h1, h2, h3, h4, h5⟩
      · rw [List.mem_singleton] at hR; subst hR
        exact Or.inl ⟨h2.symm, h3.symm, h4.symm, h5.symm⟩

private theorem psetRehashSkipStep {es neC : List LkExprPairEntryVal} {i : Nat}
    (hiB : i < es.length) (hnu : (es[i]'hiB).state ≠ 1#64)
    (hcnt : lkExprPsetCountUsed neC = lkExprPsetCountUsed (es.take i))
    (hmem : ∀ a b ha hb,
      (∃ e ∈ neC, e.state = 1#64 ∧ e.a = a ∧ e.b = b ∧ e.ha = ha ∧ e.hb = hb) ↔
      (∃ e ∈ es.take i, e.state = 1#64 ∧ e.a = a ∧ e.b = b ∧ e.ha = ha ∧ e.hb = hb)) :
    lkExprPsetCountUsed neC = lkExprPsetCountUsed (es.take (i + 1)) ∧
    (∀ a b ha hb,
      (∃ e ∈ neC, e.state = 1#64 ∧ e.a = a ∧ e.b = b ∧ e.ha = ha ∧ e.hb = hb) ↔
      (∃ e ∈ es.take (i + 1), e.state = 1#64 ∧ e.a = a ∧ e.b = b ∧ e.ha = ha ∧ e.hb = hb)) := by
  have hts := countWhere_take_succ (·.state = 1#64) es hiB
  simp only [← lkExprPsetCountUsed_eq, hnu, ↓reduceIte] at hts
  refine ⟨by omega, fun a b ha hb => ?_⟩
  rw [hmem a b ha hb, List.take_add_one, List.getElem?_eq_getElem hiB, Option.toList_some]
  constructor
  · rintro ⟨e, he, h1, h2, h3, h4, h5⟩; exact ⟨e, List.mem_append_left _ he, h1, h2, h3, h4, h5⟩
  · rintro ⟨e, he, h1, h2, h3, h4, h5⟩; rcases List.mem_append.mp he with hL | hR
    · exact ⟨e, hL, h1, h2, h3, h4, h5⟩
    · rw [List.mem_singleton] at hR; subst hR; exact absurd h1 hnu

@[expose] def lkExprPsetRehashSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, p, newCap, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (entries cap len : BitVec 64)
      (es : List LkExprPairEntryVal) (oldAllocCap : Nat) (R : Mem 64 → Prop),
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 58 ∧
        lkExprPsetCountUsed es ≤ len.toNat ∧
        cap.toNat * 32 ≤ oldAllocCap ∧ oldAllocCap ≤ 2 ^ 64 ∧ live entries = some oldAllocCap) ∧
      let oldFoot := lkExprPsetBufFoot entries cap es oldAllocCap
      (MultiHeapInv rt regs live ⋆ lkExprPsetHdrMem p entries cap len ⋆ oldFoot ⋆ R) m ∧
      ∀ ok m',
        ((ok = 0#64 ∧
          (newCap = 0#64 ∨ (newCap &&& (newCap - 1#64)) ≠ 0#64 ∨
           0x04000000 < newCap.toNat ∨ newCap.toNat ≤ len.toNat ∨
           MultiMayOom regs (newCap.toNat * 32)) ∧
          (MultiHeapInv rt regs live ⋆ lkExprPsetHdrMem p entries cap len ⋆ oldFoot ⋆ R) m') ∨
         (ok = 1#64 ∧ newCap ≠ 0#64 ∧ (newCap &&& (newCap - 1#64)) = 0#64 ∧
          newCap.toNat ≤ 0x04000000 ∧ len.toNat < newCap.toNat ∧
          ∃ (regs' : List RegionEntry) (ne : BitVec 64)
            (newEs : List LkExprPairEntryVal) (newAllocCap : Nat),
            let live' :=
              if entries = 0#64 then AllocMap.insert live ne newAllocCap
              else (AllocMap.insert live ne newAllocCap).erase entries
            SameRegionsGeom regs regs' ∧ ne ≠ 0#64 ∧ ne.toNat % 16 = 0 ∧
            live ne = none ∧ newCap.toNat * 32 ≤ newAllocCap ∧ newAllocCap ≤ 2 ^ 64 ∧
            newEs.length = newCap.toNat ∧
            lkExprPsetCountUsed newEs = (if entries = 0#64 then 0 else lkExprPsetCountUsed es) ∧
            (∀ e ∈ newEs, e.state = 0#64 ∨ e.state = 1#64) ∧
            (∀ a b ha hb,
              (∃ e ∈ newEs, e.state = 1#64 ∧ e.a = a ∧ e.b = b ∧ e.ha = ha ∧ e.hb = hb) ↔
              (entries ≠ 0#64 ∧
                ∃ e ∈ es, e.state = 1#64 ∧ e.a = a ∧ e.b = b ∧ e.ha = ha ∧ e.hb = hb)) ∧
            (MultiHeapInv rt regs' live' ⋆ lkExprPsetHdrMem p ne newCap len ⋆
             lkExprPsetBufFoot ne newCap newEs newAllocCap ⋆ R) m')) →
        Q (ok, ()) m'

theorem lk_expr_pset_rehash_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hPair : Γ.Has "lk_hash_pair" lkHashPairSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkExprPsetRehashSpec xs m Q X → Func.wp Γ lk_expr_pset_rehash.body xs m Q X := by
  rintro ⟨rt, p, newCap, ⟨⟩⟩ m Q X
    ⟨regs, live, entries, cap, len, es, oldAllocCap, R, hes, hm, hQ⟩
  dsimp only [Func.wp, lk_expr_pset_rehash, lk_expr_pset_rehash_body]
  let oldFoot := lkExprPsetBufFoot entries cap es oldAllocCap; unfold lkExprPsetHdrMem at hm
  by_cases hnc0 : newCap = 0#64
  · subst hnc0; sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inl rfl, by unfold lkExprPsetHdrMem; sep_ac hm⟩
  by_cases hpow : (newCap &&& (newCap - 1#64)) ≠ 0#64
  · sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inl hpow), by unfold lkExprPsetHdrMem; sep_ac hm⟩
  have hpow0 : (newCap &&& (newCap - 1#64)) = 0#64 := Classical.not_not.mp hpow
  by_cases hbig : 0x04000000 < newCap.toNat
  · have hugt : (0x04000000#64 : BitVec 64).ult newCap = true := by simp [BitVec.ult, hbig]
    sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hbig)), by unfold lkExprPsetHdrMem; sep_ac hm⟩
  have hugt : (0x04000000#64 : BitVec 64).ult newCap = false := by simp [BitVec.ult, hbig]
  by_cases hle : newCap.toNat ≤ len.toNat
  · have hule : newCap.ule len = true := by simp [BitVec.ule, hle]
    sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hle))),
        by unfold lkExprPsetHdrMem; sep_ac hm⟩
  have hule : newCap.ule len = false := by simp [BitVec.ule, hle]
  have hnc_le : newCap.toNat ≤ 0x04000000 := by omega
  have hlen_lt : len.toNat < newCap.toNat := by omega
  have hmul32 : (newCap * (32 : BitVec 64)).toNat = newCap.toNat * 32 := by
    rw [BitVec.toNat_mul, show (32 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hMalloc _ _ _ _ ?_; dsimp only [c0MheapMallocSpec, vals, Arg.val]
  refine ⟨regs, live, cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
    oldFoot ⋆ R, by dsimp only [oldFoot]; sep_ac hm, fun raw m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
    ⟨regs1, newAllocCap, hgeom1, hrawNe, hrawAl, hrawLe, _, _, _, hrawFit, hrawNone, hm1⟩
  · rw [hmul32] at hoom; sym => fsteps; tactic =>
      exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr hoom))),
        by unfold lkExprPsetHdrMem; dsimp only [oldFoot] at hm1; sep_ac hm1⟩
  rw [hmul32] at hrawLe
  let newTail := region (raw + BitVec.ofNat 64 (newCap.toNat * 32))
    (newAllocCap - newCap.toNat * 32)
  let F1 := MultiHeapInv rt regs1 (AllocMap.insert live raw newAllocCap) ⋆ cell64 p entries ⋆
    cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆ oldFoot ⋆ newTail ⋆ R
  obtain ⟨ne0, hne0_len, hm1a⟩ := region_to_lkExprPsetEntriesMem newCap.toNat raw newAllocCap
    (MultiHeapInv rt regs1 (AllocMap.insert live raw newAllocCap) ⋆ cell64 p entries ⋆
     cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆ oldFoot ⋆ R)
    m1 hrawLe (by omega) (by sep_ac hm1)
  clear hm1 hm
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkExprPairEntryVal)
    (fun st => (st.1, ())) (fun st => newCap.toNat - st.1.toNat)
    (fun st => st.1.toNat ≤ newCap.toNat ∧ st.2.length = newCap.toNat ∧
      ∀ j, j < st.1.toNat → st.2[j]? = some LkExprPairEntryVal.empty)
    (fun st => lkExprPsetEntriesMem raw st.2) F1
    (fun _ hL => hL (0#64, ne0) m1 ⟨Nat.zero_le _, hne0_len, fun _ h => by simp at h⟩
      (by dsimp only [F1, newTail]; sep_ac hm1a))
    fun _ ⟨i, neCur⟩ m2 ⟨hile, hnelen, hall⟩ hm2 ih => ?_
  dsimp only [Blocks.get] at hile hnelen hall hm2 ⊢
  by_cases hilt : i.toNat < newCap.toNat
  · have hult : i.ult newCap = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_toNat (a := i) (by omega); have hiB : i.toNat < neCur.length := by omega
    obtain ⟨R', hslot, hClose⟩ := lkExprPsetEntriesMem_focus_frame (m := m2) hiB hm2
    rw [bv64_mul32_eq i (by omega)] at hslot hClose; unfold LkExprPairEntryVal.atPtr at hslot
    sym => fsteps; tactic =>
      rename_i hm3
      refine ih (i + 1#64, neCur.set i.toNat LkExprPairEntryVal.empty) _ (by dsimp only; omega)
        ⟨by dsimp only; omega, by simp [hnelen], fun j hj => by
          dsimp only at hj ⊢; by_cases hji : j = i.toNat
          · subst hji; simp [hnelen, hilt]
          · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hall j (by omega)⟩
        (hClose F1 LkExprPairEntryVal.empty _
          (by unfold LkExprPairEntryVal.atPtr LkExprPairEntryVal.empty; sep_ac hm3))
  have hult : i.ult newCap = false := by simp [BitVec.ult, hilt]
  have hneEq := list_eq_replicate_of_all hnelen (fun j hj => hall j (by omega)); subst hneEq
  obtain ⟨hziL, hziC, hziS, hziM⟩ := psetRehashInitProps newCap.toNat; dsimp only [F1] at hm2
  clear ih hm1a
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group
    (fun _ mJ => ∃ (regsJ : List RegionEntry) (neJ : List LkExprPairEntryVal),
      let liveJ := if entries = 0#64 then AllocMap.insert live raw newAllocCap
        else (AllocMap.insert live raw newAllocCap).erase entries
      SameRegionsGeom regs regsJ ∧ neJ.length = newCap.toNat ∧
      lkExprPsetCountUsed neJ = (if entries = 0#64 then 0 else lkExprPsetCountUsed es) ∧
      (∀ e ∈ neJ, e.state = 0#64 ∨ e.state = 1#64) ∧
      (∀ a b ha hb,
        (∃ e ∈ neJ, e.state = 1#64 ∧ e.a = a ∧ e.b = b ∧ e.ha = ha ∧ e.hb = hb) ↔
        (entries ≠ 0#64 ∧
          ∃ e ∈ es, e.state = 1#64 ∧ e.a = a ∧ e.b = b ∧ e.ha = ha ∧ e.hb = hb)) ∧
      (MultiHeapInv rt regsJ liveJ ⋆ cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
       cell64 (p + 16#64) len ⋆ lkExprPsetEntriesMem raw neJ ⋆ newTail ⋆ R) mJ)
    (fun _ _ mJ ⟨regsJ, neJ, hgeomJ, hlenJ, hcntJ, hstJ, hmemJ, hmJ⟩ => ?_) (fun J hJ => ?_)
  · sym => fsteps; tactic =>
      rename_i hmEnd
      refine Or.inr ⟨rfl, hnc0, hpow0, hnc_le, hlen_lt, regsJ, raw, neJ, newAllocCap, hgeomJ,
        hrawNe, hrawAl, hrawNone, hrawLe, by omega, hlenJ, hcntJ, hstJ, hmemJ, ?_⟩
      unfold lkExprPsetHdrMem lkExprPsetBufFoot; rw [ite_eq_right hrawNe]
      dsimp only [newTail] at hmEnd; sep_ac hmEnd
  by_cases he0 : entries = 0#64
  · subst he0; dsimp only [oldFoot, lkExprPsetBufFoot] at hm2
    simp only [↓reduceIte, sep_emp] at hm2
    sym => fsteps; tactic =>
      refine ⟨regs1, _, hgeom1, hziL, hziC, hziS,
        fun a b ha hb => ⟨fun h => absurd h (hziM a b ha hb), fun ⟨hc, _⟩ => absurd rfl hc⟩, ?_⟩
      simp only [↓reduceIte]; sep_ac hm2
  have ⟨hesLen, hcapLt, hcntLe, hcapLe, holdFit, hliveOld⟩ := hes he0
  sym => fsteps_nogrp; ftactic =>
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkExprPairEntryVal)
    (fun st => (st.1, ())) (fun st => cap.toNat - st.1.toNat)
    (fun st => st.1.toNat ≤ cap.toNat ∧ lkExprPsetRehashLoopInv es newCap.toNat st.1.toNat st.2)
    (fun st => lkExprPsetEntriesMem raw st.2) F1
    (fun _ hL => hL (0#64, _) m2
      ⟨Nat.zero_le _, hziL, by simp [hziC, lkExprPsetCountUsed], hziS,
        fun a b ha hb => ⟨fun h => absurd h (hziM a b ha hb), fun ⟨_, he, _⟩ => by simp at he⟩⟩
      (by dsimp only [F1]; sep_ac hm2))
    fun _ ⟨i, neC⟩ m3 ⟨hile, hnelen, hcnt, hst, hmem⟩ hm3 ih => ?_
  dsimp only [Blocks.get] at hile hnelen hcnt hst hmem hm3 ⊢
  by_cases hilt : i.toNat < cap.toNat
  · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_toNat (a := i) (by omega); have hiB : i.toNat < es.length := by omega
    let cur := es[i.toNat]'hiB
    obtain ⟨Rold, hslotOld, hCloseOld⟩ := lkExprPsetEntriesMem_focus_frame (base := entries)
      (m := m3) hiB
      (F := lkExprPsetEntriesMem raw neC ⋆
        MultiHeapInv rt regs1 (AllocMap.insert live raw newAllocCap) ⋆
        cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        region (entries + BitVec.ofNat 64 (cap.toNat * 32)) (oldAllocCap - cap.toNat * 32) ⋆
        newTail ⋆ R)
      (by dsimp only [F1, oldFoot, lkExprPsetBufFoot] at hm3
          rw [ite_eq_right he0] at hm3; sep_ac hm3)
    rw [bv64_mul32_eq i (by omega)] at hslotOld hCloseOld
    unfold LkExprPairEntryVal.atPtr at hslotOld
    sym => fsteps_nogrp; ftactic =>
    refine wp_join_group
      (fun _ mN => ∃ neN, lkExprPsetRehashLoopInv es newCap.toNat (i.toNat + 1) neN ∧
        (lkExprPsetEntriesMem raw neN ⋆ F1) mN)
      (fun _ _ mN ⟨neN, hinvN, hmN⟩ => ?_) (fun JN hJN => ?_)
    · sym => fsteps; tactic =>
        exact ih (i + 1#64, neN) mN (by dsimp only; omega)
          ⟨by dsimp only; omega, by simpa [hi1] using hinvN⟩ hmN
    by_cases hused : cur.state = 1#64
    · have hcntLt : countWhere (·.state = 1#64) neC < neC.length := by
        have := countWhere_take_lt (·.state = 1#64) hiB hused
        simp only [← lkExprPsetCountUsed_eq] at this ⊢; omega
      obtain ⟨eIdx, heIdx, hneU⟩ := countWhere_exists_not (·.state = 1#64) neC hcntLt
      have heIdxLt : eIdx < newCap.toNat := by omega
      clear hm3
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hPair _ _ _ _ ?_; dsimp only [lkHashPairSpec, vals, Arg.val]
      sym => fsteps_nogrp; ftactic =>
      refine wp_while_record_pure (ts := [i64]) (α := BitVec 64) (fun idx => (idx, ()))
        (fun idx => (eIdx + newCap.toNat - idx.toNat) % newCap.toNat)
        (fun idx => idx.toNat < newCap.toNat)
        (fun _ hL => hL (lkHashPair (cur.ha.setWidth 64) (cur.hb.setWidth 64) &&& (newCap - 1#64))
          (bv64_and_sub1_lt _ _ hnc0))
        fun _ idx hiltIdx ihIdx => ?_
      dsimp only [Blocks.get] at hiltIdx ⊢; have hidxB : idx.toNat < neC.length := by omega
      let FBase := MultiHeapInv rt regs1 (AllocMap.insert live raw newAllocCap) ⋆
        cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        region (entries + BitVec.ofNat 64 (cap.toNat * 32)) (oldAllocCap - cap.toNat * 32) ⋆
        newTail ⋆ R
      obtain ⟨Rne, hslotNe, hCloseNe⟩ := lkExprPsetEntriesMem_focus_frame (m := m3) hidxB
        (F := cur.atPtr (entries + i * 32#64) ⋆ Rold ⋆ FBase)
        (by unfold LkExprPairEntryVal.atPtr; dsimp only [FBase]; sep_ac hslotOld)
      rw [bv64_mul32_eq idx (by omega)] at hslotNe hCloseNe
      unfold LkExprPairEntryVal.atPtr at hslotNe
      have hslotBoth :
          (cell64 (raw + idx * 32#64) (neC[idx.toNat]'hidxB).a ⋆
           cell64 (raw + idx * 32#64 + 8#64) (neC[idx.toNat]'hidxB).b ⋆
           cell (t := i32) (raw + idx * 32#64 + 16#64) (neC[idx.toNat]'hidxB).ha ⋆
           cell (t := i32) (raw + idx * 32#64 + 20#64) (neC[idx.toNat]'hidxB).hb ⋆
           cell64 (raw + idx * 32#64 + 24#64) (neC[idx.toNat]'hidxB).state ⋆
           cell64 (entries + i * 32#64) cur.a ⋆
           cell64 (entries + i * 32#64 + 8#64) cur.b ⋆
           cell (t := i32) (entries + i * 32#64 + 16#64) cur.ha ⋆
           cell (t := i32) (entries + i * 32#64 + 20#64) cur.hb ⋆
           cell64 (entries + i * 32#64 + 24#64) cur.state ⋆
           (Rne ⋆ Rold ⋆ FBase)) m3 := by sep_ac hslotNe
      clear hslotNe hslotOld
      by_cases hst1 : (neC[idx.toNat]'hidxB).state = 1#64
      · have hdist := pow2_bv64_probe_dist_lt hnc0 hpow0 hnc_le heIdxLt hiltIdx
          (fun heq => by subst heq; exact hneU hst1)
        sym =>
          fsteps
          · tactic => exact hdist
          · tactic => exact bv64_and_sub1_lt _ _ hnc0
      clear ihIdx
      sym => fsteps; tactic =>
        rename_i m4 hm4
        have hm4' := hCloseNe (cur.atPtr (entries + i * 32#64) ⋆ Rold ⋆ FBase)
          ⟨cur.a, cur.b, cur.ha, cur.hb, 1#64⟩ m4
          (by unfold LkExprPairEntryVal.atPtr; framecalc using hm4)
        have hm4'' := hCloseOld (lkExprPsetEntriesMem raw
            (neC.set idx.toNat ⟨cur.a, cur.b, cur.ha, cur.hb, 1#64⟩) ⋆ FBase) cur _
          (by sep_ac hm4')
        rw [List.set_getElem_self] at hm4''
        refine ⟨_, psetRehashInsertStep hnelen hiB hidxB hused hst1 hcnt hst hmem, ?_⟩
        dsimp only [F1, oldFoot, lkExprPsetBufFoot, FBase] at hm4'' ⊢
        rw [ite_eq_right he0]; sep_ac hm4''
    sym => fsteps; tactic =>
      obtain ⟨a, b⟩ := psetRehashSkipStep hiB hused hcnt hmem; exact ⟨neC, ⟨hnelen, a, hst, b⟩, hm3⟩
  have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
  rw [show es.take i.toNat = es by
    rw [show i.toNat = cap.toNat by omega, ← hesLen, List.take_length]] at hcnt hmem
  have hneEntries : raw ≠ entries := fun heq => by
    subst heq; rw [hrawNone] at hliveOld; nomatch hliveOld
  have hm3_reg := lkExprPsetBuf_to_region he0 hesLen hcapLe holdFit
    (F := MultiHeapInv rt regs1 (AllocMap.insert live raw newAllocCap) ⋆ cell64 p entries ⋆
      cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆ lkExprPsetEntriesMem raw neC ⋆ newTail ⋆ R)
    (by dsimp only [F1, oldFoot] at hm3; sep_ac hm3)
  sym => fsteps; ftactic =>
  apply wp_call_of_spec; refine hFree _ _ _ _ ?_; dsimp only [c0MheapFreeSpec, vals, Arg.val]
  refine ⟨regs1, AllocMap.insert live raw newAllocCap, cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
    cell64 (p + 16#64) len ⋆ lkExprPsetEntriesMem raw neC ⋆ newTail ⋆ R, ?_⟩
  rw [ite_eq_right he0]
  refine ⟨oldAllocCap, by rw [AllocMap.insert_ne _ (Ne.symm hneEntries)]; exact hliveOld,
    by sep_ac hm3_reg, fun regs2 m4 hgeom2 hm4 => ?_⟩
  sym => fsteps; tactic =>
    refine ⟨regs2, neC, sameRegionsGeom_trans hgeom1 hgeom2, hnelen, by simp [he0, hcnt], hst,
      fun a b ha hb => by simp [he0, hmem a b ha hb], ?_⟩
    rw [ite_eq_right he0]; sep_ac hm4

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
