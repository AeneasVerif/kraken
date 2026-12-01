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

private theorem k1_ptr_mul4_eq (kPtr : BitVec 64) {w : BitVec 32} {n : Nat}
    (hw : w.toNat = n) (hn : 4 * n < 2 ^ 64) :
    kPtr + BitVec.setWidth 64 w * 4 = kPtr + BitVec.ofNat 64 (4 * n) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hw]
  rw [show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n * 4 < 2 ^ 64),
    Nat.mod_eq_of_lt hn]
  omega

private theorem k1_ptr_step_mul4 (kPtr : BitVec 64) {o1 o2 : Nat} {w : BitVec 32}
    (hw : w.toNat = o2 - o1) (hle : o1 ≤ o2) (ho1 : 4 * o1 < 2 ^ 64) (ho2 : 4 * o2 < 2 ^ 64) :
    (kPtr + BitVec.ofNat 64 (4 * o1)) + BitVec.setWidth 64 w * 4 =
      kPtr + BitVec.ofNat 64 (4 * o2) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hw]
  rw [show (4 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt ho1, Nat.mod_eq_of_lt (by omega : o2 - o1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (o2 - o1) * 4 < 2 ^ 64), Nat.mod_eq_of_lt ho2]
  omega

private theorem k1_mul_mv32 {E : KittenSub} (hE : E.Valid) (c : Nat) (hc : c ≤ 12) :
    (BitVec.ofNat 32 c * E.mv32).toNat = c * E.effV := by
  have hev := kittenSub_effV_bounds hE
  have hmv := kittenSub_mv32_toNat hE
  have hmul : c * E.effV ≤ 12 * 8192 := Nat.mul_le_mul hc hev.2.1
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hmv]
  rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 32), Nat.mod_eq_of_lt (by omega : c * E.effV < 2 ^ 32)]

private theorem k1_add32_mv {E : KittenSub} (hE : E.Valid) (c : Nat) (hc : c ≤ 12) :
    ((32 : BitVec 32) + BitVec.ofNat 32 c * E.mv32).toNat = 32 + c * E.effV := by
  have hev := kittenSub_effV_bounds hE
  have hmul : c * E.effV ≤ 12 * 8192 := Nat.mul_le_mul hc hev.2.1
  have hm := k1_mul_mv32 hE c hc
  simp only [BitVec.toNat_add, hm]
  rw [show (32 : BitVec 32).toNat = 32 from rfl,
    Nat.mod_eq_of_lt (by omega : 32 + c * E.effV < 2 ^ 32)]

private theorem k1_effV_o_bounds {E : KittenSub} (hE : E.Valid) :
    E.oLvl ≤ E.oRsn ∧ E.oRsn ≤ E.oQPrev ∧ E.oQPrev ≤ E.oQNext ∧ E.oQNext ≤ E.oQStamp ∧
    E.oQStamp ≤ E.oTrl ∧ E.oTrl ≤ E.oFlags ∧ E.oFlags ≤ E.oAna ∧ E.oAna ≤ E.oKl ∧
    E.oKl ≤ E.oAssump ∧ E.oAssump ≤ E.oVals ∧ E.oVals ≤ E.oWHead ∧ E.oWHead ≤ E.oWLink ∧
    E.oWLink ≤ E.oClOff ∧ E.oClOff ≤ E.oClSz ∧ E.oClSz ≤ E.oArena ∧
    E.oArena ≤ 400000 := by
  have hev := kittenSub_effV_bounds hE
  have hmc := kittenSub_maxCl_bounds hE
  simp only [KittenSub.oArena, KittenSub.oClSz, KittenSub.oClOff, KittenSub.oWLink,
    KittenSub.oWHead, KittenSub.oVals, KittenSub.oAssump, KittenSub.oKl, KittenSub.oAna,
    KittenSub.oFlags, KittenSub.oTrl, KittenSub.oQStamp, KittenSub.oQNext, KittenSub.oQPrev,
    KittenSub.oRsn, KittenSub.oLvl]
  omega

public theorem k1_ptr_lvl (kPtr : BitVec 64) {E : KittenSub} :
    kPtr + BitVec.setWidth 64 (32 : BitVec 32) * 4 = kPtr + BitVec.ofNat 64 (4 * E.oLvl) :=
  k1_ptr_mul4_eq kPtr rfl (by have : E.oLvl = 32 := rfl; omega)

public theorem k1_ptr_rsn (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oRsn) := by
  have hev := kittenSub_effV_bounds hE; have hmv := kittenSub_mv32_toNat hE
  have hov : E.oRsn = 32 + E.effV := rfl
  have hb := k1_effV_o_bounds hE
  exact k1_ptr_mul4_eq kPtr (by
    rw [BitVec.toNat_add, show (32 : BitVec 32).toNat = 32 from rfl, hmv, hov]
    omega) (by omega)

public theorem k1_ptr_qprev (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (2 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oQPrev) := by
  have hev := kittenSub_effV_bounds hE
  have hov : E.oQPrev = 32 + 2 * E.effV := by simp only [KittenSub.oQPrev]
  exact k1_ptr_mul4_eq kPtr (by
    change ((32 : BitVec 32) + BitVec.ofNat 32 2 * E.mv32).toNat = E.oQPrev
    rw [k1_add32_mv hE 2 (by omega), hov]) (by omega)

public theorem k1_ptr_qnext (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (3 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oQNext) := by
  have hev := kittenSub_effV_bounds hE
  have hov : E.oQNext = 32 + 3 * E.effV := by simp only [KittenSub.oQNext]
  exact k1_ptr_mul4_eq kPtr (by
    change ((32 : BitVec 32) + BitVec.ofNat 32 3 * E.mv32).toNat = E.oQNext
    rw [k1_add32_mv hE 3 (by omega), hov]) (by omega)

public theorem k1_ptr_qstamp (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (4 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oQStamp) := by
  have hev := kittenSub_effV_bounds hE
  have hov : E.oQStamp = 32 + 4 * E.effV := by simp only [KittenSub.oQStamp]
  exact k1_ptr_mul4_eq kPtr (by
    change ((32 : BitVec 32) + BitVec.ofNat 32 4 * E.mv32).toNat = E.oQStamp
    rw [k1_add32_mv hE 4 (by omega), hov]) (by omega)

public theorem k1_ptr_trl (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (5 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oTrl) := by
  have hev := kittenSub_effV_bounds hE
  have hov : E.oTrl = 32 + 5 * E.effV := by simp only [KittenSub.oTrl]
  exact k1_ptr_mul4_eq kPtr (by
    change ((32 : BitVec 32) + BitVec.ofNat 32 5 * E.mv32).toNat = E.oTrl
    rw [k1_add32_mv hE 5 (by omega), hov]) (by omega)

public theorem k1_ptr_flags (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (6 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oFlags) := by
  have hev := kittenSub_effV_bounds hE
  have hov : E.oFlags = 32 + 6 * E.effV := by simp only [KittenSub.oFlags]
  exact k1_ptr_mul4_eq kPtr (by
    change ((32 : BitVec 32) + BitVec.ofNat 32 6 * E.mv32).toNat = E.oFlags
    rw [k1_add32_mv hE 6 (by omega), hov]) (by omega)

public theorem k1_ptr_ana (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (7 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oAna) := by
  have hev := kittenSub_effV_bounds hE
  have hov : E.oAna = 32 + 7 * E.effV := by simp only [KittenSub.oAna]
  exact k1_ptr_mul4_eq kPtr (by
    change ((32 : BitVec 32) + BitVec.ofNat 32 7 * E.mv32).toNat = E.oAna
    rw [k1_add32_mv hE 7 (by omega), hov]) (by omega)

public theorem k1_ptr_kl (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (8 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oKl) := by
  have hev := kittenSub_effV_bounds hE
  have hov : E.oKl = 32 + 8 * E.effV := by simp only [KittenSub.oKl]
  exact k1_ptr_mul4_eq kPtr (by
    change ((32 : BitVec 32) + BitVec.ofNat 32 8 * E.mv32).toNat = E.oKl
    rw [k1_add32_mv hE 8 (by omega), hov]) (by omega)

public theorem k1_ptr_vals (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (10 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oVals) := by
  have hev := kittenSub_effV_bounds hE
  have hov : E.oVals = 32 + 10 * E.effV := by simp only [KittenSub.oVals]
  exact k1_ptr_mul4_eq kPtr (by
    change ((32 : BitVec 32) + BitVec.ofNat 32 10 * E.mv32).toNat = E.oVals
    rw [k1_add32_mv hE 10 (by omega), hov]) (by omega)

public theorem k1_ptr_whead (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (10 : BitVec 32) * E.mv32 +
        (E.mv32 >>> (1 : Nat))) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWHead) := by
  have hev := kittenSub_effV_bounds hE; have hmv := kittenSub_mv32_toNat hE
  have hov : E.oWHead = 32 + 10 * E.effV + E.effV / 2 := by simp only [KittenSub.oWHead]
  have ha10 := k1_add32_mv hE 10 (by omega)
  have hs1 : (E.mv32 >>> (1 : Nat)).toNat = E.effV / 2 := by rw [k1_bv32_lshr_1, hmv]
  have ha2 : ((32 : BitVec 32) + (10 : BitVec 32) * E.mv32 + (E.mv32 >>> (1 : Nat))).toNat =
      E.oWHead := by
    change ((32 : BitVec 32) + BitVec.ofNat 32 10 * E.mv32 + (E.mv32 >>> (1 : Nat))).toNat =
      E.oWHead
    simp only [BitVec.toNat_add, ha10, hs1, hov]; omega
  exact k1_ptr_mul4_eq kPtr ha2 (by omega)

public theorem k1_ptr_whead_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oVals)) + BitVec.setWidth 64 (E.mv32 >>> (1 : Nat)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWHead) := by
  have hev := kittenSub_effV_bounds hE; have hmv := kittenSub_mv32_toNat hE
  have hs1 : (E.mv32 >>> (1 : Nat)).toNat = E.effV / 2 := by rw [k1_bv32_lshr_1, hmv]
  have hov : E.oWHead = E.oVals + E.effV / 2 := by
    simp only [KittenSub.oWHead, KittenSub.oVals]
  have hb := k1_effV_o_bounds hE
  exact k1_ptr_step_mul4 kPtr (by rw [hs1, hov]; omega) hb.2.2.2.2.2.2.2.2.2.2.1 (by omega)
    (by omega)

public theorem k1_ptr_wlink_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) + BitVec.setWidth 64 (E.mv32 <<< (1 : Nat)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWLink) := by
  have hev := kittenSub_effV_bounds hE; have hmv := kittenSub_mv32_toNat hE
  have hsl : (E.mv32 <<< (1 : Nat)).toNat = 2 * E.effV := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hmv]; omega
  have hwh_eq : E.oWHead = 32 + 10 * E.effV + E.effV / 2 := by simp only [KittenSub.oWHead]
  have hov : E.oWLink = E.oWHead + 2 * E.effV := by simp only [KittenSub.oWLink]; omega
  have hb := k1_effV_o_bounds hE
  exact k1_ptr_step_mul4 kPtr (by rw [hsl, hov]; omega) hb.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
    (by omega)

public theorem k1_ptr_cloff_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) + BitVec.setWidth 64 (E.mc32 <<< (2 : Nat)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  have hmc_b := kittenSub_maxCl_bounds hE; have hmc := kittenSub_mc32_toNat hE
  have hsl : (E.mc32 <<< (2 : Nat)).toNat = 4 * E.maxCl := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hmc]; omega
  have hov : E.oClOff = E.oWLink + 4 * E.maxCl := rfl
  have hb := k1_effV_o_bounds hE
  exact k1_ptr_step_mul4 kPtr (by rw [hsl, hov]; omega) hb.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
    (by omega)

public theorem k1_ptr_clsz_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClSz) := by
  have hmc_b := kittenSub_maxCl_bounds hE; have hmc := kittenSub_mc32_toNat hE
  have hov : E.oClSz = E.oClOff + E.maxCl := rfl
  have hb := k1_effV_o_bounds hE
  exact k1_ptr_step_mul4 kPtr (by rw [hmc, hov]; omega) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by omega) (by omega)

public theorem k1_ptr_arena_step (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) := by
  have hmc_b := kittenSub_maxCl_bounds hE; have hmc := kittenSub_mc32_toNat hE
  have hov : E.oArena = E.oClSz + E.maxCl := rfl
  have hb := k1_effV_o_bounds hE
  exact k1_ptr_step_mul4 kPtr (by rw [hmc, hov]; omega) hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by omega) (by omega)

public theorem k1_ptr_rsn_of_lvl (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) + BitVec.setWidth 64 E.mv32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oRsn) := by
  have hev := kittenSub_effV_bounds hE; have hmv := kittenSub_mv32_toNat hE
  have hov : E.oRsn = E.oLvl + E.effV := rfl
  have hb := k1_effV_o_bounds hE
  exact k1_ptr_step_mul4 kPtr (by rw [hmv, hov]; omega) hb.1 (by omega) (by omega)

public theorem k1_ptr_trl_of_lvl (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) + BitVec.setWidth 64 ((5 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oTrl) := by
  have hev := kittenSub_effV_bounds hE
  have hov : E.oTrl = E.oLvl + 5 * E.effV := by simp only [KittenSub.oTrl, KittenSub.oLvl]
  have hb := k1_effV_o_bounds hE
  exact k1_ptr_step_mul4 kPtr (by
    change (BitVec.ofNat 32 5 * E.mv32).toNat = E.oTrl - E.oLvl
    rw [k1_mul_mv32 hE 5 (by omega), hov]; omega)
    (by omega) (by omega) (by omega)

public theorem k1_ptr_flags_of_trl (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) + BitVec.setWidth 64 E.mv32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oFlags) := by
  have hev := kittenSub_effV_bounds hE; have hmv := kittenSub_mv32_toNat hE
  have hov : E.oFlags = E.oTrl + E.effV := by simp only [KittenSub.oFlags, KittenSub.oTrl]; omega
  have hb := k1_effV_o_bounds hE
  exact k1_ptr_step_mul4 kPtr (by rw [hmv, hov]; omega) hb.2.2.2.2.2.1 (by omega) (by omega)

public theorem k1_ptr_vals_of_flags (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) + BitVec.setWidth 64 (E.mv32 <<< (2 : Nat)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oVals) := by
  have hev := kittenSub_effV_bounds hE; have hmv := kittenSub_mv32_toNat hE
  have hsl : (E.mv32 <<< (2 : Nat)).toNat = 4 * E.effV := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hmv]; omega
  have hov : E.oVals = E.oFlags + 4 * E.effV := by
    simp only [KittenSub.oVals, KittenSub.oFlags]; omega
  have hb := k1_effV_o_bounds hE
  have hle : E.oFlags ≤ E.oVals := by omega
  exact k1_ptr_step_mul4 kPtr (by rw [hsl, hov]; omega) hle (by omega) (by omega)

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
