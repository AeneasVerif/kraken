/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_shrink_to_clausal_core` (`Spec.Kitten.kitten_shrink_to_clausal_core`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Precondition bundle for `kitten_shrink_to_clausal_core(h, n_orig, top_off, core_cnt)`. -/
structure KittenShrinkPre (P : (Nat → Bool) → Prop) (h : FullHdr) (scr : List (BitVec 32))
    (top_off core_cnt : BitVec 32) : Prop where
  scr_ge : kittenMinScr ≤ h.scratch_cap.toNat
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  scr_len : scr.length = h.scratch_cap.toNat
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr)
  nassump_zero :
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nassump = 0#32
  list_le : top_off.toNat + core_cnt.toNat ≤
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).acap.toNat

/-- Postcondition bundle for `kitten_shrink_to_clausal_core(h, n_orig, top_off, core_cnt)`. -/
structure KittenShrinkPost (P : (Nat → Bool) → Prop) (h : FullHdr)
    (scr scr' : List (BitVec 32)) (new_nc : BitVec 32) : Prop where
  scr_len : scr'.length = h.scratch_cap.toNat
  prefix_eq : ∀ i < (kittenLayoutOfCap h.scratch_cap.toNat).k6Base, scr'[i]? = scr[i]?
  inv : KittenInv (kittenLayoutOfCap h.scratch_cap.toNat) P
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr')
  nassump_zero :
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nassump = 0#32
  nc_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nc = new_nc
  nv_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').nv =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).nv
  acap_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').acap =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).acap
  max_v_eq : (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr').max_v =
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) scr).max_v

/-- `FullMem`-free contract for `kitten_shrink_to_clausal_core(h, n_orig, top_off, core_cnt)`. -/
@[expose] def kittenShrinkToClausalCoreSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun (hp, _n_orig, top_off, core_cnt, ()) m Q _ =>
    ∃ (P : (Nat → Bool) → Prop) (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      KittenShrinkPre P h scr top_off core_cnt ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (new_nc : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        KittenShrinkPost P h scr scr' new_nc →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q (new_nc, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Kitten
