/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_save_core_to_top` (`Spec.Kitten.kitten_save_core_to_top`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Precondition bundle for `kitten_save_core_to_top(h, top_end)`. -/
structure KittenSaveCorePre (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr : List (BitVec 32)) (top_end : BitVec 32) : Prop where
  scr_ge : kittenMinScr ≤ h.scratch_cap.toNat
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  scr_len : scr.length = h.scratch_cap.toNat
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  top_le : top_end.toNat ≤
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).acap.toNat

/-- Postcondition bundle for `kitten_save_core_to_top(h, top_end)`. -/
structure KittenSaveCorePost (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr scr' : List (BitVec 32)) (top_end core_cnt : BitVec 32) : Prop where
  scr_len : scr'.length = h.scratch_cap.toNat
  prefix_eq : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr[i]?
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  core_le : core_cnt.toNat ≤ top_end.toNat
  alen_le_off : 0 < core_cnt.toNat →
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).alen.toNat ≤
      top_end.toNat - core_cnt.toNat
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv
  nc_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nc =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nc
  alen_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').alen =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).alen
  acap_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').acap =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).acap
  max_v_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').max_v =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).max_v
  clOff_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').clOff =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).clOff
  clSz_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').clSz =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).clSz
  nassump_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nassump
  assump_eq : kittenAssumpLits (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr') =
    kittenAssumpLits (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  neq_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').neq =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).neq
  hdrTail_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').hdrTail =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).hdrTail
  vals_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').vals =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).vals
  lvlArr_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').lvlArr =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).lvlArr
  tail_eq : kittenTailEq (kittenLayoutOfCap h.scratch_cap.toNat)
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  arena_prefix : ∀ i <
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).alen.toNat,
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').arena[i]? =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).arena[i]?
  arena_above : ∀ i, top_end.toNat ≤ i →
    i < (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).acap.toNat →
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').arena[i]? =
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).arena[i]?
  core_cids_ok : ∀ i < core_cnt.toNat,
    ((kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').arena[
      (top_end.toNat - core_cnt.toNat) + i]?.getD 0#32).toNat <
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nc.toNat

/-- `FullMem`-free contract for `kitten_save_core_to_top(h, top_end)`. -/
@[expose] def kittenSaveCoreToTopSpec : Spec [i64, i32] [i32] :=
  fun (hp, top_end, ()) m Q _ =>
    ∃ (P : (Nat → Bool) → Prop) (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      KittenSaveCorePre P h scr top_end ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (core_cnt : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        KittenSaveCorePost P h scr scr' top_end core_cnt →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (core_cnt, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
