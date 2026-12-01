/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Logic.Arith

/-!
# Shared Pure Helpers for Definition DFa2 (`Proofs.Definition.Fa2Helpers`)

Pure `BitVec`/`List` arithmetic helpers and loop invariants (`FidSolveInv`, `FidCoreInv`) for
`kissat_def_kitten_solve` and `kissat_def_kitten_core` (`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Pure `BitVec` Arithmetic & Bitmask Helpers -/

public theorem fa2_bv32_shl1_toNat {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x <<< 1#32).toNat = 2 * x.toNat := by
  change (x <<< 1).toNat = 2 * x.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

public theorem fa2_bv32_shl2_toNat {x : BitVec 32} (hx : x.toNat < 2 ^ 30) :
    (x <<< 2#32).toNat = 4 * x.toNat := by
  change (x <<< 2).toNat = 4 * x.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

public theorem fa2_bv32_lshr1_toNat (x : BitVec 32) :
    (x >>> 1#32).toNat = x.toNat / 2 := by
  change (x >>> 1).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem fa2_bv32_and_ffff_toNat (x : BitVec 32) :
    (x &&& 0xFFFF#32).toNat = x.toNat % 65536 := by
  rw [BitVec.toNat_and, show (0xFFFF#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem fa2_bv32_and_ffff_le (x : BitVec 32) :
    (x &&& 0xFFFF#32).toNat ≤ 65535 := by
  rw [fa2_bv32_and_ffff_toNat]; omega

public theorem fa2_bv32_add1_toNat {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem fa2_bv32_sub1_toNat {x : BitVec 32} (hx : 0 < x.toNat) :
    (x - 1#32).toNat = x.toNat - 1 := by
  have hle : 1#32 ≤ x := BitVec.le_def.mpr (by change 1 ≤ x.toNat; omega)
  exact BitVec.toNat_sub_of_le hle

public theorem fa2_bv64_sub1_toNat {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  have hle : 1#64 ≤ x := BitVec.le_def.mpr (by change 1 ≤ x.toNat; omega)
  exact BitVec.toNat_sub_of_le hle

private theorem fa2_bv32_bit_disj (x mask target : BitVec 32)
    (hdisj : mask &&& target = 0#32) :
    ((x ||| mask) &&& target) = (x &&& target) ∧
    ((x &&& ~~~mask) &&& target) = (x &&& target) := by
  constructor
  · ext i hi
    have h0 : (mask &&& target)[i] = false := by rw [hdisj]; simp
    simp only [BitVec.getElem_and, BitVec.getElem_or] at h0 ⊢
    cases hm : mask[i] <;> cases ht : target[i] <;> simp_all
  · ext i hi
    have h0 : (mask &&& target)[i] = false := by rw [hdisj]; simp
    simp only [BitVec.getElem_and, BitVec.getElem_not] at h0 ⊢
    cases hm : mask[i] <;> cases ht : target[i] <;> simp_all

public theorem fa2_km_core_clear_pres (x : BitVec 32) :
    ((x &&& ~~~0x80000000#32) &&& 0xFFFF#32) = (x &&& 0xFFFF#32) ∧
    ((x &&& ~~~0x80000000#32) &&& 0x40000000#32) = (x &&& 0x40000000#32) :=
  ⟨(fa2_bv32_bit_disj x 0x80000000#32 0xFFFF#32 (by decide)).2,
   (fa2_bv32_bit_disj x 0x80000000#32 0x40000000#32 (by decide)).2⟩

public theorem fa2_km_core_or_pres (x : BitVec 32) :
    ((x ||| 0x80000000#32) &&& 0xFFFF#32) = (x &&& 0xFFFF#32) ∧
    ((x ||| 0x80000000#32) &&& 0x40000000#32) = (x &&& 0x40000000#32) :=
  ⟨(fa2_bv32_bit_disj x 0x80000000#32 0xFFFF#32 (by decide)).1,
   (fa2_bv32_bit_disj x 0x80000000#32 0x40000000#32 (by decide)).1⟩

public theorem fa2_zext32_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem fa2_mul4_div4 {x : BitVec 32} :
    ((x.setWidth 64) * 4#64).toNat / 4 = x.toNat := by
  have hx : (x.setWidth 64).toNat = x.toNat := fa2_zext32_toNat x
  have hlt : x.toNat < 2 ^ 32 := x.isLt
  rw [BitVec.toNat_mul, hx, show (4#64 : BitVec 64).toNat = 4 by decide,
    Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by omega)]

public theorem fa2_list_getElem?_getD_eq {xs : List (BitVec 32)} {i : Nat} (hi : i < xs.length) :
    xs[i]?.getD 0#32 = xs[i]'hi := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]

/-! ## 2. `FidSolveInv` & Preservation Lemmas -/

/-- Loop invariant for `kissat_def_kitten_solve`. -/
@[expose] public def FidSolveInv (scr0 : List (BitVec 32)) (mv nc0 : Nat)
    (scr : List (BitVec 32)) : Prop :=
  FidK6BufOk scr ∧ scr.length = scr0.length ∧
  (∀ i < fidK6Base, scr[i]? = scr0[i]?) ∧
  scr[fkhOrigNc]? = scr0[fkhOrigNc]? ∧
  scr[fkhMaxV]? = scr0[fkhMaxV]? ∧
  nc0 ≤ (scr[fkhNc]?.getD 0#32).toNat ∧
  (∀ cid < nc0, scr[4224 + 37 * mv + cid]? = scr0[4224 + 37 * mv + cid]?)

public theorem fidSolveInv_refl {scr0 : List (BitVec 32)}
    (hok : FidK6BufOk scr0)
    (hnc : (scr0[fkhOrigNc]?.getD 0#32).toNat ≤ (scr0[fkhNc]?.getD 0#32).toNat) :
    FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scr0 :=
  ⟨hok, rfl, fun _ _ => rfl, rfl, rfl, hnc, fun _ _ => rfl⟩

public theorem fidSolveInv_set {scr0 scr : List (BitVec 32)} {mv nc0 : Nat}
    (hk : FidSolveInv scr0 mv nc0 scr) (idx : Nat) (v : BitVec 32)
    (hlo : 4195 ≤ idx) (hhi : idx < 4224)
    (h4206 : idx ≠ fkhAlen) (h4207 : idx ≠ fkhAcap) (h4214 : idx ≠ fkhMaxV) :
    FidSolveInv scr0 mv nc0 (scr.set idx v) := by
  rcases hk with ⟨hok, hlen, hbase, horig, hmv, hnc, haux⟩
  have hok' : FidK6BufOk (scr.set idx v) := by
    refine fidK6BufOk_of_pres hok List.length_set
      (List.getElem?_set_ne h4214)
      (List.getElem?_set_ne (by unfold fkhNc; omega))
      (List.getElem?_set_ne h4206)
      (List.getElem?_set_ne h4207) ?_
    intro cid _
    have hmv_lo := hok.1
    refine ⟨List.getElem?_set_ne (by omega),
      by rw [List.getElem?_set_ne (by omega)],
      by rw [List.getElem?_set_ne (by omega)],
      List.getElem?_set_ne (by omega)⟩
  refine ⟨hok', by simp [hlen], fun i hi => ?_, ?_, ?_, ?_, fun cid hc => ?_⟩
  · rw [List.getElem?_set_ne (by unfold fidK6Base at hi; omega)]; exact hbase i hi
  · rw [List.getElem?_set_ne (by unfold fkhOrigNc; omega)]; exact horig
  · rw [List.getElem?_set_ne h4214]; exact hmv
  · rw [List.getElem?_set_ne (by unfold fkhNc; omega)]; exact hnc
  · rw [List.getElem?_set_ne (by omega)]; exact haux cid hc

public theorem fidSolveInv_of_backtrack {scr0 scra scrb : List (BitVec 32)}
    (hka : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scra)
    (hlen : scrb.length = scra.length)
    (hpres : ∀ idx < scra.length,
      (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4224) ∨
        (4224 + 2 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx ∧
          idx < 4224 + 9 * (scra[fkhMaxV]?.getD 0#32).toNat) ∨
        4224 + 11 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      scrb[idx]? = scra[idx]?) :
    FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scrb := by
  rcases hka with ⟨hoka, hla, hbase, horig, hmv, hnc, haux⟩
  have hmv_eq : scra[fkhMaxV]?.getD 0#32 = scr0[fkhMaxV]?.getD 0#32 := by rw [hmv]
  have hmv_lo := hoka.1; have hfit := hoka.2.2.1; have hnc_le := hoka.2.2.2.2.1
  have hokb : FidK6BufOk scrb := by
    refine fidK6BufOk_of_pres hoka hlen
      (hpres fkhMaxV (by unfold fkhMaxV; omega) (Or.inr (Or.inl (by unfold fkhMaxV; omega))))
      (hpres fkhNc (by unfold fkhNc; omega) (Or.inl (by unfold fkhNc; omega)))
      (hpres fkhAlen (by unfold fkhAlen; omega) (Or.inr (Or.inl (by unfold fkhAlen; omega))))
      (hpres fkhAcap (by unfold fkhAcap; omega) (Or.inr (Or.inl (by unfold fkhAcap; omega)))) ?_
    intro cid hcid
    refine ⟨hpres _ (by omega) (Or.inr (Or.inr (Or.inr (by omega)))),
      by rw [hpres _ (by omega) (Or.inr (Or.inr (Or.inr (by omega))))],
      by rw [hpres _ (by omega) (Or.inr (Or.inr (Or.inr (by omega))))],
      hpres _ (by omega) (Or.inr (Or.inr (Or.inr (by omega))))⟩
  refine ⟨hokb, hlen.trans hla, fun i hi => ?_, ?_, ?_, ?_, fun cid hc => ?_⟩
  · rw [hpres i (by unfold fidK6Base at hi; omega) (Or.inl (by unfold fidK6Base at hi; omega))]
    exact hbase i hi
  · rw [hpres fkhOrigNc (by unfold fkhOrigNc; omega) (Or.inl (by unfold fkhOrigNc; omega))]
    exact horig
  · rw [hpres fkhMaxV (by unfold fkhMaxV; omega) (Or.inr (Or.inl (by unfold fkhMaxV; omega)))]
    exact hmv
  · rw [hpres fkhNc (by unfold fkhNc; omega) (Or.inl (by unfold fkhNc; omega))]; exact hnc
  · rw [hpres _ (by rw [hmv_eq] at hfit hnc_le; omega)
      (Or.inr (Or.inr (Or.inr (by rw [hmv_eq]; omega))))]
    exact haux cid hc

public theorem fidSolveInv_of_assign {scr0 scra scrb : List (BitVec 32)}
    (hka : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scra)
    (hlen : scrb.length = scra.length)
    (hpres : ∀ idx < scra.length, idx ≠ fkhTrlEnd → idx ≠ fkhUnass →
      (idx < 4224 ∨ 4224 + 2 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      (idx < 4224 + 5 * (scra[fkhMaxV]?.getD 0#32).toNat ∨
        4224 + 7 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      (idx < 4224 + 9 * (scra[fkhMaxV]?.getD 0#32).toNat ∨
        4224 + 11 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      scrb[idx]? = scra[idx]?) :
    FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scrb := by
  rcases hka with ⟨hoka, hla, hbase, horig, hmv, hnc, haux⟩
  have hmv_eq : scra[fkhMaxV]?.getD 0#32 = scr0[fkhMaxV]?.getD 0#32 := by rw [hmv]
  have hmv_lo := hoka.1; have hfit := hoka.2.2.1; have hnc_le := hoka.2.2.2.2.1
  have hlo : ∀ i < 4224, i ≠ fkhTrlEnd → i ≠ fkhUnass → scrb[i]? = scra[i]? :=
    fun i hi h97 h98 =>
      hpres i (by omega) h97 h98 (Or.inl hi) (Or.inl (by omega)) (Or.inl (by omega))
  have hhi : ∀ i, 4224 + 11 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ i → i < scra.length →
      scrb[i]? = scra[i]? :=
    fun i hi hlt => hpres i hlt (by unfold fkhTrlEnd; omega) (by unfold fkhUnass; omega)
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr hi)
  have hokb : FidK6BufOk scrb := by
    refine fidK6BufOk_of_pres hoka hlen
      (hlo fkhMaxV (by decide) (by decide) (by decide))
      (hlo fkhNc (by decide) (by decide) (by decide))
      (hlo fkhAlen (by decide) (by decide) (by decide))
      (hlo fkhAcap (by decide) (by decide) (by decide)) ?_
    intro cid hcid
    refine ⟨hhi _ (by omega) (by omega),
      by rw [hhi _ (by omega) (by omega)],
      by rw [hhi _ (by omega) (by omega)],
      hhi _ (by omega) (by omega)⟩
  refine ⟨hokb, hlen.trans hla, fun i hi => ?_, ?_, ?_, ?_, fun cid hc => ?_⟩
  · rw [hlo i (by unfold fidK6Base at hi; omega)
      (by unfold fidK6Base fkhTrlEnd at *; omega)
      (by unfold fidK6Base fkhUnass at *; omega)]
    exact hbase i hi
  · rw [hlo fkhOrigNc (by decide) (by decide) (by decide)]; exact horig
  · rw [hlo fkhMaxV (by decide) (by decide) (by decide)]; exact hmv
  · rw [hlo fkhNc (by decide) (by decide) (by decide)]; exact hnc
  · rw [hhi _ (by rw [hmv_eq]; omega) (by rw [hmv_eq] at hfit hnc_le; omega)]
    exact haux cid hc

public theorem fidSolveInv_of_propagate {scr0 scra scrb : List (BitVec 32)}
    (hka : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scra)
    (hokb : FidK6BufOk scrb) (hlen : scrb.length = scra.length)
    (h_lo : ∀ i < 4195, scrb[i]? = scra[i]?)
    (h_mid : ∀ i, 4205 ≤ i → i < 4224 → scrb[i]? = scra[i]?)
    (h_hi : ∀ i, 4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ i →
      i < 4224 + 45 * (scra[fkhMaxV]?.getD 0#32).toNat → scrb[i]? = scra[i]?) :
    FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scrb := by
  rcases hka with ⟨hoka, hla, hbase, horig, hmv, hnc, haux⟩
  have hmv_eq : scra[fkhMaxV]?.getD 0#32 = scr0[fkhMaxV]?.getD 0#32 := by rw [hmv]
  have hnc_le := hoka.2.2.2.2.1
  refine ⟨hokb, hlen.trans hla, fun i hi => ?_, ?_, ?_, ?_, fun cid hc => ?_⟩
  · rw [h_lo i (by unfold fidK6Base at hi; omega)]; exact hbase i hi
  · rw [h_lo fkhOrigNc (by decide)]; exact horig
  · rw [h_mid fkhMaxV (by decide) (by decide)]; exact hmv
  · rw [h_lo fkhNc (by decide)]; exact hnc
  · rw [h_hi (4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + cid)
      (by rw [hmv_eq]; omega) (by rw [hmv_eq] at hnc_le ⊢; omega)]
    exact haux cid hc

public theorem fidSolveInv_of_analyze {scr0 scra scrb : List (BitVec 32)}
    (hka : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scra)
    (hokb : FidK6BufOk scrb) (hlen : scrb.length = scra.length)
    (h_lo : ∀ i < 4193, scrb[i]? = scra[i]?)
    (h4194 : scrb[fkhOrigNc]? = scra[fkhOrigNc]?)
    (hnc_mono : (scra[fkhNc]?.getD 0#32).toNat ≤ (scrb[fkhNc]?.getD 0#32).toNat)
    (hclauses : ∀ cid < (scra[fkhNc]?.getD 0#32).toNat,
      scrb[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scra[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + cid]?)
    (h4214 : scrb[fkhMaxV]? = scra[fkhMaxV]?) :
    FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scrb := by
  rcases hka with ⟨_, hla, hbase, horig, hmv, hnc, haux⟩
  have hmv_eq : scra[fkhMaxV]?.getD 0#32 = scr0[fkhMaxV]?.getD 0#32 := by rw [hmv]
  refine ⟨hokb, hlen.trans hla, fun i hi => ?_, ?_, ?_, Nat.le_trans hnc hnc_mono, fun cid hc => ?_⟩
  · rw [h_lo i (by unfold fidK6Base at hi; omega)]; exact hbase i hi
  · rw [h4194]; exact horig
  · rw [h4214]; exact hmv
  · have hcl := hclauses cid (Nat.lt_of_lt_of_le hc hnc)
    rw [hmv_eq] at hcl
    rw [hcl]; exact haux cid hc

/-! ## 3. `FidCoreInv` & Preservation Lemmas -/

/-- Loop invariant for `kissat_def_kitten_core`. -/
@[expose] public def FidCoreInv (scr0 : List (BitVec 32)) (mv nc : Nat)
    (scr : List (BitVec 32)) : Prop :=
  FidK6BufOk scr ∧ scr.length = scr0.length ∧
  (∀ idx < scr0.length,
    (idx < 4224 + 6 * mv ∨ (4224 + 7 * mv ≤ idx ∧ idx < 4224 + 33 * mv) ∨
      4224 + 37 * mv ≤ idx) →
    scr[idx]? = scr0[idx]?) ∧
  (∀ cid < nc,
    let m0 := scr0[4224 + 33 * mv + cid]?.getD 0#32
    let m1 := scr[4224 + 33 * mv + cid]?.getD 0#32
    (m1 &&& 0xFFFF#32) = (m0 &&& 0xFFFF#32) ∧
    (m1 &&& 0x40000000#32) = (m0 &&& 0x40000000#32))

public theorem fidCoreInv_refl {scr0 : List (BitVec 32)} (hok : FidK6BufOk scr0) (mv nc : Nat) :
    FidCoreInv scr0 mv nc scr0 :=
  ⟨hok, rfl, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

public theorem fidCoreInv_hdr {scr0 scr : List (BitVec 32)} {mv nc idx : Nat}
    (hik : FidCoreInv scr0 mv nc scr) (hidx : idx < 4224) :
    scr[idx]? = scr0[idx]? := by
  have hmin := fidK6BufOk_min_len hik.1
  rw [hik.2.1] at hmin
  exact hik.2.2.1 idx (by unfold fidK6MinLen at hmin; omega) (Or.inl (by omega))

public theorem fidCoreInv_set_flags {scr0 scr : List (BitVec 32)} {mv nc v : Nat}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hik : FidCoreInv scr0 mv nc scr) (hv : v < mv) (val : BitVec 32) :
    FidCoreInv scr0 mv nc (scr.set (4224 + 6 * mv + v) val) := by
  rcases hik with ⟨hok, hlen, hpres, hmeta⟩
  have hmv_s : (scr[fkhMaxV]?.getD 0#32).toNat = mv := by
    have hmin := fidK6BufOk_min_len hok
    have := hpres fkhMaxV (by unfold fidK6MinLen fkhMaxV at *; omega)
      (Or.inl (by unfold fkhMaxV; omega))
    rw [this, hmv_eq]
  have hok' : FidK6BufOk (scr.set (4224 + 6 * mv + v) val) := by
    refine fidK6BufOk_of_pres hok List.length_set
      (List.getElem?_set_ne (by unfold fkhMaxV; omega))
      (List.getElem?_set_ne (by unfold fkhNc; omega))
      (List.getElem?_set_ne (by unfold fkhAlen; omega))
      (List.getElem?_set_ne (by unfold fkhAcap; omega)) ?_
    intro cid _
    rw [hmv_s]
    refine ⟨List.getElem?_set_ne (by omega),
      by rw [List.getElem?_set_ne (by omega)],
      by rw [List.getElem?_set_ne (by omega)],
      List.getElem?_set_ne (by omega)⟩
  refine ⟨hok', by simp [hlen], fun idx hi hor => ?_, fun j hj => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hpres idx hi hor
  · dsimp only; rw [List.getElem?_set_ne (by omega)]; exact hmeta j hj

public theorem fidCoreInv_set_meta {scr0 scr : List (BitVec 32)} {mv nc cid : Nat}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_le : nc ≤ 4 * mv)
    (hik : FidCoreInv scr0 mv nc scr) (hcid : cid < nc) {val : BitVec 32}
    (hsz : (val &&& 0xFFFF#32) = ((scr[4224 + 33 * mv + cid]?.getD 0#32) &&& 0xFFFF#32))
    (hlrn : (val &&& 0x40000000#32) = ((scr[4224 + 33 * mv + cid]?.getD 0#32) &&& 0x40000000#32)) :
    FidCoreInv scr0 mv nc (scr.set (4224 + 33 * mv + cid) val) := by
  rcases hik with ⟨hok, hlen, hpres, hmeta⟩
  have hmv_s : (scr[fkhMaxV]?.getD 0#32).toNat = mv := by
    have hmin := fidK6BufOk_min_len hok
    have := hpres fkhMaxV (by unfold fidK6MinLen fkhMaxV at *; omega)
      (Or.inl (by unfold fkhMaxV; omega))
    rw [this, hmv_eq]
  have hfit := hok.2.2.1; rw [hmv_s] at hfit
  have hok' : FidK6BufOk (scr.set (4224 + 33 * mv + cid) val) := by
    refine fidK6BufOk_of_pres hok List.length_set
      (List.getElem?_set_ne (by unfold fkhMaxV; omega))
      (List.getElem?_set_ne (by unfold fkhNc; omega))
      (List.getElem?_set_ne (by unfold fkhAlen; omega))
      (List.getElem?_set_ne (by unfold fkhAcap; omega)) ?_
    intro j hj
    have hnc_le_s := hok.2.2.2.2.1
    rw [hmv_s] at hnc_le_s ⊢
    refine ⟨List.getElem?_set_ne (by omega), ?_, ?_, List.getElem?_set_ne (by omega)⟩
    · by_cases heq : j = cid
      · subst heq; rw [List.getElem?_set_self (by omega), Option.getD_some, hsz]
      · rw [List.getElem?_set_ne (by omega)]
    · by_cases heq : j = cid
      · subst heq; rw [List.getElem?_set_self (by omega), Option.getD_some, hlrn]
      · rw [List.getElem?_set_ne (by omega)]
  refine ⟨hok', by simp [hlen], fun idx hi hor => ?_, fun j hj => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hpres idx hi hor
  · dsimp only
    by_cases heq : j = cid
    · subst heq; rw [List.getElem?_set_self (by omega), Option.getD_some, hsz, hlrn]
      exact hmeta j hj
    · rw [List.getElem?_set_ne (by omega)]; exact hmeta j hj

public theorem fidCoreInv_clause_ok {scr0 scr : List (BitVec 32)} {mv nc cid : Nat}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_eq : (scr0[fkhNc]?.getD 0#32).toNat = nc)
    (hik : FidCoreInv scr0 mv nc scr) (hcid : cid < nc) :
    let off := (scr[4224 + 29 * mv + cid]?.getD 0#32).toNat
    let cm := scr[4224 + 33 * mv + cid]?.getD 0#32
    let sz := (cm &&& 0xFFFF#32).toNat
    let aux := (scr[4224 + 37 * mv + cid]?.getD 0#32).toNat
    let acap := (scr0[fkhAcap]?.getD 0#32).toNat
    off + sz ≤ acap ∧ ((cm &&& 0x40000000#32) ≠ 0#32 → off + sz + aux ≤ acap) := by
  have hmv_s : scr[fkhMaxV]? = scr0[fkhMaxV]? := fidCoreInv_hdr hik (by decide)
  have hnc_s : scr[fkhNc]? = scr0[fkhNc]? := fidCoreInv_hdr hik (by decide)
  have hac_s : scr[fkhAcap]? = scr0[fkhAcap]? := fidCoreInv_hdr hik (by decide)
  have hcl := hik.1.2.2.2.2.2.2 cid (by rw [hnc_s, hnc_eq]; exact hcid)
  dsimp only at hcl ⊢
  rw [hmv_s, hmv_eq, hac_s] at hcl
  exact hcl

end LeanQbe.T.Examples.Kissat.Proofs.Definition
