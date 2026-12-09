/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem

/-!
# Shared C0 Pointer Arithmetic Lemmas for K1 (`Proofs.Kitten.K1Ptrs`)

Normalizes `BitVec.setWidth 64 (...) * 4#64` C0 base pointer expressions to
`kPtr + BitVec.ofNat 64 (4 * E.<field>)` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Kitten

attribute [local grind =] KittenSub.oLvl KittenSub.oRsn KittenSub.oQPrev KittenSub.oQNext
  KittenSub.oQStamp KittenSub.oTrl KittenSub.oFlags KittenSub.oAna KittenSub.oKl
  KittenSub.oVals KittenSub.oWHead KittenSub.oWLink KittenSub.oClOff KittenSub.oClSz
  KittenSub.oWTail KittenSub.oUnits KittenSub.oArena

public theorem k1_ptr_lvl (kPtr : BitVec 64) {E : KittenSub} :
    kPtr + BitVec.setWidth 64 (32 : BitVec 32) * 4 = kPtr + BitVec.ofNat 64 (4 * E.oLvl) := by
  grind

public theorem k1_ptr_rsn (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oRsn) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_qprev (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (2 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oQPrev) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_qnext (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (3 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oQNext) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_qstamp (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (4 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oQStamp) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_trl (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (5 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oTrl) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_flags (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (6 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oFlags) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_ana (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (7 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oAna) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_kl (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (8 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oKl) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_vals (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (10 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oVals) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_whead (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (10 : BitVec 32) * E.mv32 +
        (E.mv32 >>> (1 : Nat))) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWHead) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_whead_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oVals)) + BitVec.setWidth 64 (E.mv32 >>> (1 : Nat)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWHead) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_wlink_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) + BitVec.setWidth 64 (E.mv32 <<< (1 : Nat)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWLink) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_cloff_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) + BitVec.setWidth 64 (E.mc32 <<< (2 : Nat)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  grind [kittenSub_effV_bounds, kittenSub_maxCl_bounds, kittenSub_mc32_toNat]

public theorem k1_ptr_clsz_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClSz) := by
  grind [kittenSub_effV_bounds, kittenSub_maxCl_bounds, kittenSub_mc32_toNat]

public theorem k1_ptr_wtail_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWTail) := by
  grind [kittenSub_effV_bounds, kittenSub_maxCl_bounds, kittenSub_mc32_toNat]

public theorem k1_ptr_units_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) + BitVec.setWidth 64 E.mc32 * 4 +
        BitVec.setWidth 64 (E.mv32 <<< (1 : Nat)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oUnits) := by
  grind [kittenSub_effV_bounds, kittenSub_maxCl_bounds, kittenSub_mv32_toNat, kittenSub_mc32_toNat]

public theorem k1_ptr_arena_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) + BitVec.setWidth 64 E.mc32 * 4 +
        BitVec.setWidth 64 ((3 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) := by
  grind [kittenSub_effV_bounds, kittenSub_maxCl_bounds, kittenSub_mv32_toNat, kittenSub_mc32_toNat]

public theorem k1_ptr_rsn_of_lvl (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) + BitVec.setWidth 64 E.mv32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oRsn) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_trl_of_lvl (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) + BitVec.setWidth 64 ((5 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oTrl) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_flags_of_trl (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) + BitVec.setWidth 64 E.mv32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oFlags) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_vals_of_flags (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) + BitVec.setWidth 64 (E.mv32 <<< (2 : Nat)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oVals) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_vals_of_trl (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) +
      BitVec.setWidth 64 ((5 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oVals) := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

public theorem k1_ptr_arena_of_wtail (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) +
      BitVec.setWidth 64 ((3 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) := by
  grind [kittenSub_effV_bounds, kittenSub_maxCl_bounds, kittenSub_mv32_toNat, kittenSub_mc32_toNat]

public theorem k1_ptr_lvl_elem (kPtr : BitVec 64) {E : KittenSub} {v : BitVec 32}
    (hE : E.Valid) (hv : v.toNat < E.effV) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + v) * 4 =
      (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) + BitVec.setWidth 64 v * 4 := by
  grind [kittenSub_effV_bounds]

public theorem k1_ptr_rsn_elem (kPtr : BitVec 64) {E : KittenSub} {v : BitVec 32}
    (hE : E.Valid) (hv : v.toNat < E.effV) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + E.mv32 + v) * 4 =
      (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) + BitVec.setWidth 64 v * 4 := by
  grind [kittenSub_effV_bounds, kittenSub_mv32_toNat]

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
