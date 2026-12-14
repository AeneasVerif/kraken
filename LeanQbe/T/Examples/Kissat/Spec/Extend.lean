/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend.Base

/-!
# Canonical Upward-Only Specification Module for `Extend` (`Spec.Extend`)

Coalesced specification module defining `Extend` contracts and `specs` matching
`Src.Extend.fns` 1-to-1 (`0` `Src.*` / `Proof.*` imports, `1` protected-caller projection).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Extend

open LeanQbe.T
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint specification of `kissat_extend(h)`.
Owns `FullHdr`, `values`, `flags`, and `extend_stk`; preserves `FullHdr`, `flags`, and
`extend_stk`, updating only `values` with unchanged length. -/
@[expose] def extendSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (fl ext : List (BitVec 32))
      (R : Mem 64 → Prop),
      ExtendStackOk h vals fl ext ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.flags fl ⋆ array (t := i32) h.extend_stk ext ⋆ R) m ∧
      ∀ (vals' : List (BitVec 8)) (m' : Mem 64),
        vals'.length = vals.length →
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals' ⋆
          array (t := i32) h.flags fl ⋆ array (t := i32) h.extend_stk ext ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_weaken_binary(h, blk_lit, other)`.
Owns `FullHdr`, `values`, `level`, and `extend_stk`, updating only `extend_stk` (preserving
entries below `h.extend_len`) and `h.extend_len`. -/
@[expose] def weakenBinarySpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, _blkLit, _other, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (lvl ext : List (BitVec 32))
      (R : Mem 64 → Prop),
      WeakenOk h vals lvl ext ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.extend_stk ext ⋆ R) m ∧
      ∀ (ok : Bool) (el' : BitVec 64) (ext' : List (BitVec 32)) (m' : Mem 64),
        ext'.length = ext.length →
        el'.toNat ≤ h.extend_cap.toNat →
        (∀ i < h.extend_len.toNat, ext'[i]? = ext[i]?) →
        (Eq ((h.set_extend_len el').At hp) ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.extend_stk ext' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint specification of `kissat_weaken_clause(h, blk_lit, cref)`.
Owns `FullHdr`, `values`, `level`, `arena`, and `extend_stk`, updating only `extend_stk`
(preserving entries below `h.extend_len`) and `h.extend_len`. -/
@[expose] def weakenClauseSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, _blkLit, _cref, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (lvl ar ext : List (BitVec 32))
      (R : Mem 64 → Prop),
      WeakenClauseOk h vals lvl ar ext ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
        array (t := i32) h.extend_stk ext ⋆ R) m ∧
      ∀ (ok : Bool) (el' : BitVec 64) (ext' : List (BitVec 32)) (m' : Mem 64),
        ext'.length = ext.length →
        el'.toNat ≤ h.extend_cap.toNat →
        (∀ i < h.extend_len.toNat, ext'[i]? = ext[i]?) →
        (Eq ((h.set_extend_len el').At hp) ⋆ array (t := i8) h.values vals ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
          array (t := i32) h.extend_stk ext' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint specification of `kissat_extend_stack(h)`.
Owns `FullHdr`, `values`, `flags`, and `extend_stk`; preserves `FullHdr`, `flags`, and
`extend_stk`, updating only `values` with unchanged length. -/
@[expose] def extendStackSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (fl ext : List (BitVec 32))
      (R : Mem 64 → Prop),
      ExtendStackOk h vals fl ext ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.flags fl ⋆ array (t := i32) h.extend_stk ext ⋆ R) m ∧
      ∀ (vals' : List (BitVec 8)) (m' : Mem 64),
        vals'.length = vals.length →
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals' ⋆
          array (t := i32) h.flags fl ⋆ array (t := i32) h.extend_stk ext ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_unpermute_model(h)`.
Owns `FullHdr`, `values`, and `extend_stk`; preserves `FullHdr` and `extend_stk`, updating only
`values` with unchanged length. -/
@[expose] def unpermuteModelSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (vals : List (BitVec 8)) (ext : List (BitVec 32))
      (R : Mem 64 → Prop),
      UnpermuteOk h vals ext ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.extend_stk ext ⋆ R) m ∧
      ∀ (vals' : List (BitVec 8)) (m' : Mem 64),
        vals'.length = vals.length →
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals' ⋆
          array (t := i32) h.extend_stk ext ⋆ R) m' →
        Q () m'

/-- Canonical `SpecEntry` table matching `Src.Extend.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_weaken_binary", [i64, i32, i32], [.bool], weakenBinarySpec, true⟩
  , ⟨"kissat_weaken_clause", [i64, i32, i32], [.bool], weakenClauseSpec, true⟩
  , ⟨"kissat_extend_stack", [i64], [], extendStackSpec, true⟩
  , ⟨"kissat_unpermute_model", [i64], [], unpermuteModelSpec, true⟩
  , ⟨"kissat_extend", [i64], [], extendSpec, true⟩ ]

theorem has_kissat_extend {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_extend" extendSpec :=
  Env.Sat.has h (List.mem_of_getElem? (rfl : specs[4]? = some _)) (fun _ _ _ _ _ h => h)

end LeanQbe.T.Examples.Kissat.Spec.Extend
