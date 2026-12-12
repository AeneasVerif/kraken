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

private theorem k1_zext_mul4 {x : BitVec 32} {n : Nat} (h : x.toNat = n) (hlt : 4 * n < 2 ^ 64) :
    BitVec.setWidth 64 x * 4 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  have hx64 : (BitVec.setWidth 64 x).toNat = n := by
    rw [BitVec.toNat_setWidth, h, Nat.mod_eq_of_lt (by omega)]
  have h4 : (4 : BitVec 64).toNat = 4 := rfl
  rw [BitVec.toNat_mul, hx64, h4, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt, Nat.mul_comm]

private theorem k1_kmul_mv {E : KittenSub} (hE : E.Valid) (k : Nat) (hk : k ≤ 12)
    {bk : BitVec 32} (hbk : bk.toNat = k) :
    (bk * E.mv32).toNat = k * E.effV := by
  have hb := kittenSub_effV_bounds hE
  have hmv := kittenSub_mv32_toNat hE
  have hle : k * E.effV ≤ 12 * 8192 := Nat.mul_le_mul hk hb.2.1
  rw [BitVec.toNat_mul, hbk, hmv, Nat.mod_eq_of_lt (by omega)]

private theorem k1_add_kmul_mv {E : KittenSub} (hE : E.Valid) (k : Nat) (hk : k ≤ 12)
    {bk : BitVec 32} (hbk : bk.toNat = k) :
    ((32 : BitVec 32) + bk * E.mv32).toNat = 32 + k * E.effV := by
  have hb := kittenSub_effV_bounds hE
  have hle : k * E.effV ≤ 12 * 8192 := Nat.mul_le_mul hk hb.2.1
  have h32 : (32 : BitVec 32).toNat = 32 := rfl
  rw [BitVec.toNat_add, h32, k1_kmul_mv hE k hk hbk, Nat.mod_eq_of_lt (by omega)]

private theorem k1_ofNat64_add {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt h]

public theorem k1_ptr_lvl (kPtr : BitVec 64) {E : KittenSub} :
    kPtr + BitVec.setWidth 64 (32 : BitVec 32) * 4 = kPtr + BitVec.ofNat 64 (4 * E.oLvl) := rfl

public theorem k1_ptr_rsn (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oRsn) := by
  have hb := kittenSub_effV_bounds hE; have hmv := kittenSub_mv32_toNat hE
  refine congrArg (kPtr + ·) (k1_zext_mul4 ?_ (by unfold KittenSub.oRsn; omega))
  have h32 : (32 : BitVec 32).toNat = 32 := rfl
  rw [BitVec.toNat_add, h32, hmv, Nat.mod_eq_of_lt (by omega)]; rfl

public theorem k1_ptr_qprev (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (2 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oQPrev) := by
  have hb := kittenSub_effV_bounds hE
  exact congrArg (kPtr + ·) (k1_zext_mul4 (k1_add_kmul_mv hE 2 (by decide) rfl)
    (by unfold KittenSub.oQPrev; omega))

public theorem k1_ptr_qnext (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (3 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oQNext) := by
  have hb := kittenSub_effV_bounds hE
  exact congrArg (kPtr + ·) (k1_zext_mul4 (k1_add_kmul_mv hE 3 (by decide) rfl)
    (by unfold KittenSub.oQNext; omega))

public theorem k1_ptr_qstamp (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (4 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oQStamp) := by
  have hb := kittenSub_effV_bounds hE
  exact congrArg (kPtr + ·) (k1_zext_mul4 (k1_add_kmul_mv hE 4 (by decide) rfl)
    (by unfold KittenSub.oQStamp; omega))

public theorem k1_ptr_trl (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (5 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oTrl) := by
  have hb := kittenSub_effV_bounds hE
  exact congrArg (kPtr + ·) (k1_zext_mul4 (k1_add_kmul_mv hE 5 (by decide) rfl)
    (by unfold KittenSub.oTrl; omega))

public theorem k1_ptr_flags (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (6 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oFlags) := by
  have hb := kittenSub_effV_bounds hE
  exact congrArg (kPtr + ·) (k1_zext_mul4 (k1_add_kmul_mv hE 6 (by decide) rfl)
    (by unfold KittenSub.oFlags; omega))

public theorem k1_ptr_ana (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (7 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oAna) := by
  have hb := kittenSub_effV_bounds hE
  exact congrArg (kPtr + ·) (k1_zext_mul4 (k1_add_kmul_mv hE 7 (by decide) rfl)
    (by unfold KittenSub.oAna; omega))

public theorem k1_ptr_kl (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (8 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oKl) := by
  have hb := kittenSub_effV_bounds hE
  exact congrArg (kPtr + ·) (k1_zext_mul4 (k1_add_kmul_mv hE 8 (by decide) rfl)
    (by unfold KittenSub.oKl; omega))

public theorem k1_ptr_vals (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (10 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oVals) := by
  have hb := kittenSub_effV_bounds hE
  exact congrArg (kPtr + ·) (k1_zext_mul4 (k1_add_kmul_mv hE 10 (by decide) rfl)
    (by unfold KittenSub.oVals; omega))

public theorem k1_ptr_whead (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (10 : BitVec 32) * E.mv32 +
        (E.mv32 >>> (1 : Nat))) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWHead) := by
  have hb := kittenSub_effV_bounds hE; have hmv := kittenSub_mv32_toNat hE
  refine congrArg (kPtr + ·) (k1_zext_mul4 ?_ (by unfold KittenSub.oWHead; omega))
  have h10 := k1_add_kmul_mv (bk := (10 : BitVec 32)) hE 10 (by decide) rfl
  have hsh : (E.mv32 >>> (1 : Nat)).toNat = E.effV / 2 := by
    rw [BitVec.toNat_ushiftRight, hmv, Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_add, h10, hsh, Nat.mod_eq_of_lt (by omega)]; rfl

public theorem k1_ptr_whead_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oVals)) + BitVec.setWidth 64 (E.mv32 >>> (1 : Nat)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWHead) := by
  have hb := kittenSub_effV_bounds hE; have hmv := kittenSub_mv32_toNat hE
  have hsh : (E.mv32 >>> (1 : Nat)).toNat = E.effV / 2 := by
    rw [BitVec.toNat_ushiftRight, hmv, Nat.shiftRight_eq_div_pow]
  rw [BitVec.add_assoc, k1_zext_mul4 hsh (by omega),
    k1_ofNat64_add (by unfold KittenSub.oVals; omega)]
  exact congrArg (fun n => kPtr + BitVec.ofNat 64 n)
    (by unfold KittenSub.oVals KittenSub.oWHead; omega)

public theorem k1_ptr_wlink_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) + BitVec.setWidth 64 (E.mv32 <<< (1 : Nat)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWLink) := by
  have hb := kittenSub_effV_bounds hE; have hmv := kittenSub_mv32_toNat hE
  have hsh : (E.mv32 <<< (1 : Nat)).toNat = 2 * E.effV := by
    rw [BitVec.toNat_shiftLeft, hmv, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.add_assoc, k1_zext_mul4 hsh (by omega),
    k1_ofNat64_add (by unfold KittenSub.oWHead; omega)]
  exact congrArg (fun n => kPtr + BitVec.ofNat 64 n)
    (by unfold KittenSub.oWHead KittenSub.oWLink; omega)

public theorem k1_ptr_cloff_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) + BitVec.setWidth 64 (E.mc32 <<< (2 : Nat)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  have hb := kittenSub_effV_bounds hE; have hm := kittenSub_maxCl_bounds hE
  have hmc := kittenSub_mc32_toNat hE
  have hsh : (E.mc32 <<< (2 : Nat)).toNat = 4 * E.maxCl := by
    rw [BitVec.toNat_shiftLeft, hmc, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.add_assoc, k1_zext_mul4 hsh (by omega),
    k1_ofNat64_add (by unfold KittenSub.oWLink; omega)]
  exact congrArg (fun n => kPtr + BitVec.ofNat 64 n) (by unfold KittenSub.oClOff; omega)

public theorem k1_ptr_clsz_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClSz) := by
  have hb := kittenSub_effV_bounds hE; have hm := kittenSub_maxCl_bounds hE
  rw [BitVec.add_assoc, k1_zext_mul4 (kittenSub_mc32_toNat hE) (by omega),
    k1_ofNat64_add (by unfold KittenSub.oClOff KittenSub.oWLink; omega)]
  exact congrArg (fun n => kPtr + BitVec.ofNat 64 n) (by unfold KittenSub.oClSz; omega)

public theorem k1_ptr_wtail_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWTail) := by
  have hb := kittenSub_effV_bounds hE; have hm := kittenSub_maxCl_bounds hE
  rw [BitVec.add_assoc, k1_zext_mul4 (kittenSub_mc32_toNat hE) (by omega),
    k1_ofNat64_add (by unfold KittenSub.oClSz KittenSub.oClOff KittenSub.oWLink; omega)]
  exact congrArg (fun n => kPtr + BitVec.ofNat 64 n) (by unfold KittenSub.oWTail; omega)

public theorem k1_ptr_units_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) + BitVec.setWidth 64 E.mc32 * 4 +
        BitVec.setWidth 64 (E.mv32 <<< (1 : Nat)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oUnits) := by
  have hb := kittenSub_effV_bounds hE; have hm := kittenSub_maxCl_bounds hE
  have hmv := kittenSub_mv32_toNat hE
  have hsh : (E.mv32 <<< (1 : Nat)).toNat = 2 * E.effV := by
    rw [BitVec.toNat_shiftLeft, hmv, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [k1_ptr_wtail_step kPtr hE, BitVec.add_assoc, k1_zext_mul4 hsh (by omega),
    k1_ofNat64_add (by
      unfold KittenSub.oWTail KittenSub.oClSz KittenSub.oClOff KittenSub.oWLink; omega)]
  exact congrArg (fun n => kPtr + BitVec.ofNat 64 n) (by unfold KittenSub.oUnits; omega)

public theorem k1_ptr_arena_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) + BitVec.setWidth 64 E.mc32 * 4 +
        BitVec.setWidth 64 ((3 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) := by
  have hb := kittenSub_effV_bounds hE; have hm := kittenSub_maxCl_bounds hE
  rw [k1_ptr_wtail_step kPtr hE, BitVec.add_assoc,
    k1_zext_mul4 (k1_kmul_mv hE 3 (by decide) rfl) (by omega),
    k1_ofNat64_add (by
      unfold KittenSub.oWTail KittenSub.oClSz KittenSub.oClOff KittenSub.oWLink; omega)]
  exact congrArg (fun n => kPtr + BitVec.ofNat 64 n)
    (by unfold KittenSub.oArena KittenSub.oWTail; omega)

public theorem k1_ptr_flags_of_trl (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) + BitVec.setWidth 64 E.mv32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oFlags) := by
  have hb := kittenSub_effV_bounds hE
  rw [BitVec.add_assoc, k1_zext_mul4 (kittenSub_mv32_toNat hE) (by omega),
    k1_ofNat64_add (by unfold KittenSub.oTrl; omega)]
  exact congrArg (fun n => kPtr + BitVec.ofNat 64 n)
    (by unfold KittenSub.oFlags KittenSub.oTrl; omega)

public theorem k1_ptr_vals_of_trl (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) +
      BitVec.setWidth 64 ((5 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oVals) := by
  have hb := kittenSub_effV_bounds hE
  rw [BitVec.add_assoc, k1_zext_mul4 (k1_kmul_mv hE 5 (by decide) rfl) (by omega),
    k1_ofNat64_add (by unfold KittenSub.oTrl; omega)]
  exact congrArg (fun n => kPtr + BitVec.ofNat 64 n)
    (by unfold KittenSub.oVals KittenSub.oTrl; omega)

public theorem k1_ptr_arena_of_wtail (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) +
      BitVec.setWidth 64 ((3 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) := by
  rw [← k1_ptr_wtail_step kPtr hE]; exact k1_ptr_arena_step kPtr hE

public theorem k1_ptr_lvl_elem (kPtr : BitVec 64) {E : KittenSub} {v : BitVec 32}
    (hE : E.Valid) (hv : v.toNat < E.effV) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + v) * 4 =
      (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) + BitVec.setWidth 64 v * 4 := by
  have hb := kittenSub_effV_bounds hE
  have h32 : (32 : BitVec 32).toNat = 32 := rfl
  have hadd : ((32 : BitVec 32) + v).toNat = 32 + v.toNat := by
    rw [BitVec.toNat_add, h32, Nat.mod_eq_of_lt (by omega)]
  rw [k1_zext_mul4 hadd (by omega), BitVec.add_assoc,
    k1_zext_mul4 (rfl : v.toNat = v.toNat) (by omega),
    k1_ofNat64_add (by unfold KittenSub.oLvl; omega)]
  exact congrArg (fun n => kPtr + BitVec.ofNat 64 n) (by unfold KittenSub.oLvl; omega)

public theorem k1_ptr_rsn_elem (kPtr : BitVec 64) {E : KittenSub} {v : BitVec 32}
    (hE : E.Valid) (hv : v.toNat < E.effV) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + E.mv32 + v) * 4 =
      (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) + BitVec.setWidth 64 v * 4 := by
  have hb := kittenSub_effV_bounds hE; have hmv := kittenSub_mv32_toNat hE
  have h32 : (32 : BitVec 32).toNat = 32 := rfl
  have h1 : ((32 : BitVec 32) + E.mv32).toNat = 32 + E.effV := by
    rw [BitVec.toNat_add, h32, hmv, Nat.mod_eq_of_lt (by omega)]
  have h2 : ((32 : BitVec 32) + E.mv32 + v).toNat = 32 + E.effV + v.toNat := by
    rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  rw [k1_zext_mul4 h2 (by omega), BitVec.add_assoc,
    k1_zext_mul4 (rfl : v.toNat = v.toNat) (by omega),
    k1_ofNat64_add (by unfold KittenSub.oRsn; omega)]
  exact congrArg (fun n => kPtr + BitVec.ofNat 64 n) (by unfold KittenSub.oRsn; omega)

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
