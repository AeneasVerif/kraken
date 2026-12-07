/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64Prog
public import LeanQbe.T.Examples.GrindCheckers.CommRing.MonProofs
public import LeanQbe.T.Examples.GrindCheckers.CommRing.PolyLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CommRing.Bv64Proofs`: Profile A Polynomial Arithmetic WP Proofs

Proves (`<= std3`, `0` sorry):
* Workspace pointer & `Bv64Extends` preservation lemmas.
* `crp_bv64_copy_terms_wp`, `crp_bv64_scan_group_wp`, `crp_bv64_combine_wp`.
* `crp_bv64_op_neg_wp`, `crp_bv64_op_addsub_wp`.
* `crp_bv64_mul_row_wp`, `crp_bv64_mul_slices_wp`, `crp_bv64_pow_step_wp`, `crp_bv64_op_pow_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. Workspace Pointer & Array Helpers -/

public theorem bv64_mul8_div8 (x : BitVec 64) (hx : x.toNat < 2 ^ 60) :
    (x * 8#64).toNat / 8 = x.toNat := by bv_omega

public theorem bv64_add_toNat (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

public theorem bv64_add1_toNat (a : BitVec 64) (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1).toNat = a.toNat + 1 := by bv_omega

public theorem bv64_slot_idx (c k : Nat) (sp : BitVec 64) (hc : c < 2000)
    (hk : k ≤ sp.toNat) (hsp : sp.toNat ≤ 64) :
    ((BitVec.ofNat 64 c + sp - BitVec.ofNat 64 k) * 8#64).toNat / 8 = c + (sp.toNat - k) := by
  bv_omega

public theorem bv64_add_mul8_div8 (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 60) :
    ((a + b) * 8#64).toNat / 8 = a.toNat + b.toNat := by
  rw [bv64_mul8_div8 (a + b) (by rw [bv64_add_toNat a b (by omega)]; omega),
    bv64_add_toNat a b (by omega)]

public theorem bv64_add3_mul8_div8 (a b c : BitVec 64) (h : a.toNat + b.toNat + c.toNat < 2 ^ 60) :
    ((a + b + c) * 8#64).toNat / 8 = a.toNat + b.toNat + c.toNat := by
  have hab : (a + b).toNat = a.toNat + b.toNat := bv64_add_toNat a b (by omega)
  rw [bv64_add_mul8_div8 (a + b) c (by omega), hab]

public theorem bv64_getElem_getD0 (l : List (BitVec 64)) {i j : Nat}
    (hi : i < l.length) (hij : i = j) : l[i] = l.getD j 0#64 := by
  subst hij; simp [List.getD_eq_getElem?_getD, hi]

public theorem bv64_take_set_ge (l : List (BitVec 64)) (n i : Nat) (v : BitVec 64) (h : n ≤ i) :
    (l.set i v).take n = l.take n := by
  apply List.ext_getElem
  · simp [List.length_take]
  · intro k hk1 hk2
    have hkn : k < n ∧ k < l.length := by
      have : k < min n l.length := by simpa [List.length_take] using hk2
      omega
    simp only [List.getElem_take]
    rw [List.getElem_set_ne (by omega)]

public theorem bv64_getD_set_self (l : List (BitVec 64)) (i : Nat) (v : BitVec 64)
    (hi : i < l.length) : (l.set i v).getD i 0#64 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hi),
    Option.getD_some, List.getElem_set_self (by simp; exact hi)]

public theorem bv64_getD_set_ne (l : List (BitVec 64)) (i j : Nat) (v : BitVec 64)
    (hne : i ≠ j) : (l.set i v).getD j 0#64 = l.getD j 0#64 := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hj),
      Option.getD_some, List.getElem_set_ne hne,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

/-- Canonical C0 pointer expressions for Profile A's 8 workspace arrays. -/
public abbrev bv64PtrPool (work : BitVec 64) : BitVec 64 := work + 2048 * 8
public abbrev bv64PtrTmon (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrPool work + 2 * unit * 8
public abbrev bv64PtrTcoef (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrTmon work unit + unit * 8
public abbrev bv64PtrTmpMon (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrTcoef work unit + unit * 8
public abbrev bv64PtrTmpCoef (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrTmpMon work unit + unit * 8
public abbrev bv64PtrIx (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrTmpCoef work unit + unit * 8
public abbrev bv64PtrIx2 (work unit : BitVec 64) : BitVec 64 :=
  bv64PtrIx work unit + unit * 8

public theorem bv64PtrPool_eq (work : BitVec 64) :
    bv64PtrPool work = work + BitVec.ofNat 64 (8 * 2048) := by bv_omega

public theorem bv64PtrTmon_eq (work unit : BitVec 64) :
    bv64PtrTmon work unit = work + BitVec.ofNat 64 (8 * (2048 + 2 * unit.toNat)) := by bv_omega

public theorem bv64PtrTcoef_eq (work unit : BitVec 64) :
    bv64PtrTcoef work unit = work + BitVec.ofNat 64 (8 * (2048 + 3 * unit.toNat)) := by bv_omega

public theorem bv64PtrTmpMon_eq (work unit : BitVec 64) :
    bv64PtrTmpMon work unit = work + BitVec.ofNat 64 (8 * (2048 + 4 * unit.toNat)) := by bv_omega

public theorem bv64PtrTmpCoef_eq (work unit : BitVec 64) :
    bv64PtrTmpCoef work unit = work + BitVec.ofNat 64 (8 * (2048 + 5 * unit.toNat)) := by bv_omega

public theorem bv64PtrIx_eq (work unit : BitVec 64) :
    bv64PtrIx work unit = work + BitVec.ofNat 64 (8 * (2048 + 6 * unit.toNat)) := by bv_omega

public theorem bv64PtrIx_from_tcoef (work unit : BitVec 64) :
    bv64PtrTcoef work unit + 3 * unit * 8 = bv64PtrIx work unit := by bv_omega

public theorem bv64PtrIx2_eq (work unit : BitVec 64) :
    bv64PtrIx2 work unit = work + BitVec.ofNat 64 (8 * (2048 + 7 * unit.toNat)) := by bv_omega

public theorem bv64WorkMem_to_sep {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 2 * unit.toNat ∧
    tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    tmpMon.length = unit.toNat ∧ tmpCoef.length = unit.toNat ∧
    ix.length = unit.toNat ∧ ix2.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 8 * unit.toNat < 2 ^ 58 ∧
    (array64 work hdr ⋆
     array64 (bv64PtrPool work) pool ⋆
     array64 (bv64PtrTmon work unit) tmon ⋆
     array64 (bv64PtrTcoef work unit) tcoef ⋆
     array64 (bv64PtrTmpMon work unit) tmpMon ⋆
     array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
     array64 (bv64PtrIx work unit) ix ⋆
     array64 (bv64PtrIx2 work unit) ix2 ⋆ R) m := by
  rcases (sep_iff.mp hm) with ⟨m1, m2, hdisj, hunion, hwm, hR⟩
  rcases hwm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsep⟩
  rw [← bv64PtrPool_eq work, ← bv64PtrTmon_eq work unit,
    ← bv64PtrTcoef_eq work unit, ← bv64PtrTmpMon_eq work unit,
    ← bv64PtrTmpCoef_eq work unit, ← bv64PtrIx_eq work unit,
    ← bv64PtrIx2_eq work unit] at hsep
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
  have hcomb : ((array64 work hdr ⋆
     array64 (bv64PtrPool work) pool ⋆
     array64 (bv64PtrTmon work unit) tmon ⋆
     array64 (bv64PtrTcoef work unit) tcoef ⋆
     array64 (bv64PtrTmpMon work unit) tmpMon ⋆
     array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
     array64 (bv64PtrIx work unit) ix ⋆
     array64 (bv64PtrIx2 work unit) ix2) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hdisj, hunion, hsep, hR⟩
  framecalc

public theorem bv64WorkMem_of_sep {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : hdr.length = 2048) (h2 : pool.length = 2 * unit.toNat)
    (h3 : tmon.length = unit.toNat) (h4 : tcoef.length = unit.toNat)
    (h5 : tmpMon.length = unit.toNat) (h6 : tmpCoef.length = unit.toNat)
    (h7 : ix.length = unit.toNat) (h8 : ix2.length = unit.toNat)
    (h9 : 64 ≤ unit.toNat) (h10 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hsep : (array64 work hdr ⋆
     array64 (bv64PtrPool work) pool ⋆
     array64 (bv64PtrTmon work unit) tmon ⋆
     array64 (bv64PtrTcoef work unit) tcoef ⋆
     array64 (bv64PtrTmpMon work unit) tmpMon ⋆
     array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
     array64 (bv64PtrIx work unit) ix ⋆
     array64 (bv64PtrIx2 work unit) ix2 ⋆ R) m) :
    (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m := by
  have hre : ((array64 work hdr ⋆
     array64 (bv64PtrPool work) pool ⋆
     array64 (bv64PtrTmon work unit) tmon ⋆
     array64 (bv64PtrTcoef work unit) tcoef ⋆
     array64 (bv64PtrTmpMon work unit) tmpMon ⋆
     array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
     array64 (bv64PtrIx work unit) ix ⋆
     array64 (bv64PtrIx2 work unit) ix2) ⋆ R) m := by framecalc
  rcases (sep_iff.mp hre) with ⟨m1, m2, hdisj, hunion, hwm, hR⟩
  rw [bv64PtrPool_eq work, bv64PtrTmon_eq work unit,
    bv64PtrTcoef_eq work unit, bv64PtrTmpMon_eq work unit,
    bv64PtrTmpCoef_eq work unit, bv64PtrIx_eq work unit,
    bv64PtrIx2_eq work unit] at hwm
  exact sep_iff.mpr
    ⟨m1, m2, hdisj, hunion, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hwm⟩, hR⟩

/-- Opaque package of the 7 workspace base pointer equalities, hidden from `grind` inside loops. -/
public def Bv64PtrsEq (work unit pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64) : Prop :=
  pP = bv64PtrPool work ∧ pTM = bv64PtrTmon work unit ∧ pTC = bv64PtrTcoef work unit ∧
  pTmpM = bv64PtrTmpMon work unit ∧ pTmpC = bv64PtrTmpCoef work unit ∧
  pIx = bv64PtrIx work unit ∧ pIx2 = bv64PtrIx2 work unit

public theorem bv64WorkMem_to_ptrs {work unit pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hp : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2)
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 2 * unit.toNat ∧
    tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    tmpMon.length = unit.toNat ∧ tmpCoef.length = unit.toNat ∧
    ix.length = unit.toNat ∧ ix2.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 8 * unit.toNat < 2 ^ 58 ∧
    (array64 work hdr ⋆ array64 pP pool ⋆ array64 pTM tmon ⋆ array64 pTC tcoef ⋆
     array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆ array64 pIx2 ix2 ⋆ R) m := by
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact bv64WorkMem_to_sep hm

public theorem bv64WorkMem_of_ptrs {work unit pP pTM pTC pTmpM pTmpC pIx pIx2 : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hp : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2)
    (h1 : hdr.length = 2048) (h2 : pool.length = 2 * unit.toNat)
    (h3 : tmon.length = unit.toNat) (h4 : tcoef.length = unit.toNat)
    (h5 : tmpMon.length = unit.toNat) (h6 : tmpCoef.length = unit.toNat)
    (h7 : ix.length = unit.toNat) (h8 : ix2.length = unit.toNat)
    (h9 : 64 ≤ unit.toNat) (h10 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hsep : (array64 work hdr ⋆ array64 pP pool ⋆ array64 pTM tmon ⋆ array64 pTC tcoef ⋆
      array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆ array64 pIx2 ix2 ⋆ R) m) :
    (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m := by
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact bv64WorkMem_of_sep h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hsep

/-! ## 2. `Bv64Extends` Preservation Lemmas -/

public theorem bv64Extends_refl (hdr pool tmon tcoef : List (BitVec 64)) :
    Bv64Extends hdr pool tmon tcoef hdr pool tmon tcoef :=
  ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, Nat.le_refl _,
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

public theorem bv64Extends_trans {h1 p1 m1 c1 h2 p2 m2 c2 h3 p3 m3 c3 : List (BitVec 64)}
    (e12 : Bv64Extends h1 p1 m1 c1 h2 p2 m2 c2)
    (e23 : Bv64Extends h2 p2 m2 c2 h3 p3 m3 c3) :
    Bv64Extends h1 p1 m1 c1 h3 p3 m3 c3 := by
  rcases e12 with ⟨hm1, ht1, hp1, htm1, htc1, hnh1, hns1, hhy1, hst1⟩
  rcases e23 with ⟨hm2, ht2, hp2, htm2, htc2, hnh2, hns2, hhy2, hst2⟩
  refine ⟨Nat.le_trans hm1 hm2, Nat.le_trans ht1 ht2, ?_, ?_, ?_,
    hnh2.trans hnh1, Nat.le_trans hns1 hns2, ?_, ?_⟩
  · have := congrArg (List.take (h1.getD 0 0#64).toNat) hp2
    simp only [List.take_take, Nat.min_eq_left hm1] at this
    exact this.trans hp1
  · have := congrArg (List.take (h1.getD 1 0#64).toNat) htm2
    simp only [List.take_take, Nat.min_eq_left ht1] at this
    exact this.trans htm1
  · have := congrArg (List.take (h1.getD 1 0#64).toNat) htc2
    simp only [List.take_take, Nat.min_eq_left ht1] at this
    exact this.trans htc1
  · intro h hh
    have ⟨a1, b1⟩ := hhy1 h hh
    have ⟨a2, b2⟩ := hhy2 h (by rw [hnh1]; exact hh)
    exact ⟨a2.trans a1, b2.trans b1⟩
  · intro t ht
    have ⟨a1, b1⟩ := hst1 t ht
    have ⟨a2, b2⟩ := hst2 t (Nat.lt_of_lt_of_le ht hns1)
    exact ⟨a2.trans a1, b2.trans b1⟩

public theorem bv64Extends_polyDenA {unit : Nat} {hdr pool tmon tcoef hdr' pool' tmon' tcoef' :
    List (BitVec 64)}
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (_hpLen : pool.length = 2 * unit) (hpLen' : pool'.length = 2 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef')
    (hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef')
    {base len : Nat} (hb : base + len ≤ (hdr.getD 1 0#64).toNat)
    (ctx : Context (BitVec 64)) :
    polyDenA ctx pool' (polySlice tmon' tcoef' base len) =
      polyDenA ctx pool (polySlice tmon tcoef base len) := by
  rcases hwf with ⟨hm1, hmle, _, htle, _, _, _, hmV, _, _, _⟩
  rcases hwf' with ⟨_, hmle', _, _, _, _, _, _, _, _, _⟩
  rcases hext with ⟨hm_le, ht_le, hp_pref, htm_pref, htc_pref, _, _, _, _⟩
  rw [polySlice_prefix htm_pref htc_pref hb (by omega) (by omega) (by omega) (by omega)]
  have htv : TermsMonValid pool (hdr.getD 0 0#64).toNat (polySlice tmon tcoef base len) := by
    intro t ht
    rw [List.mem_iff_getElem] at ht
    rcases ht with ⟨i, hi, rfl⟩
    have hlen : (polySlice tmon tcoef base len).length = len :=
      polySlice_length _ _ _ _ (by omega) (by omega)
    rw [polySlice_getElem _ _ _ _ i (by omega) (by omega) (by omega)]
    rw [bv64_getElem_getD0 tmon (by omega) rfl]
    exact hmV (base + i) (by omega)
  exact (polyDenA_prefix ctx hp_pref hm_le (by omega) htv).2

public theorem bv64Extends_hypDen {unit : Nat} {hdr pool tmon tcoef hdr' pool' tmon' tcoef' :
    List (BitVec 64)}
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hpLen : pool.length = 2 * unit) (hpLen' : pool'.length = 2 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef')
    (hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef')
    {h : Nat} (hh : h < (hdr.getD 3 0#64).toNat) (ctx : Context (BitVec 64)) :
    bv64HypDen ctx hdr' pool' tmon' tcoef' h = bv64HypDen ctx hdr pool tmon tcoef h := by
  have ⟨hb, hl⟩ := hext.2.2.2.2.2.2.2.1 h hh
  have hbd := hwf.2.2.2.2.2.2.2.2.2.1 h hh
  unfold bv64HypDen; rw [hb, hl]
  exact bv64Extends_polyDenA hwf hpLen hpLen' htmLen htmLen' htcLen htcLen' hext hwf' hbd ctx

public theorem bv64Extends_stepDen {unit : Nat} {hdr pool tmon tcoef hdr' pool' tmon' tcoef' :
    List (BitVec 64)}
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hpLen : pool.length = 2 * unit) (hpLen' : pool'.length = 2 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef')
    (hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef')
    {t : Nat} (ht : t < (hdr.getD 4 0#64).toNat) (ctx : Context (BitVec 64)) :
    bv64StepDen ctx hdr' pool' tmon' tcoef' t = bv64StepDen ctx hdr pool tmon tcoef t := by
  have ⟨hb, hl⟩ := hext.2.2.2.2.2.2.2.2 t ht
  have hbd := hwf.2.2.2.2.2.2.2.2.2.2 t ht
  unfold bv64StepDen; rw [hb, hl]
  exact bv64Extends_polyDenA hwf hpLen hpLen' htmLen htmLen' htcLen htcLen' hext hwf' hbd ctx

public theorem bv64Extends_stkDen {unit : Nat} {hdr pool tmon tcoef hdr' pool' tmon' tcoef' :
    List (BitVec 64)}
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hpLen : pool.length = 2 * unit) (hpLen' : pool'.length = 2 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hext : Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef')
    (hwf' : Bv64StateWf unit hdr' pool' tmon' tcoef')
    {s : Nat} (hs : s < (hdr.getD 2 0#64).toNat)
    (hb : hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64)
    (hl : hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64)
    (ctx : Context (BitVec 64)) :
    bv64StkDen ctx hdr' pool' tmon' tcoef' s = bv64StkDen ctx hdr pool tmon tcoef s := by
  have hbd := (hwf.2.2.2.2.2.2.2.2.1 s hs).1
  unfold bv64StkDen; rw [hb, hl]
  exact bv64Extends_polyDenA hwf hpLen hpLen' htmLen htmLen' htcLen htcLen' hext hwf' hbd ctx

/-! ## 3. `crp_bv64_copy_terms_wp`, `crp_bv64_scan_group_wp`, `crp_bv64_combine_wp` -/

private def CombineOutInvA (pool tmon tcoef tmpMon tmpCoef ixs : List (BitVec 64))
    (base n i k : Nat) : Prop :=
  ∀ ctx : Context (BitVec 64),
    polyDenA ctx pool (polySlice tmpMon tmpCoef 0 k) +
      polyDenA ctx pool (gatherTerms tmon tcoef base ((ixs.take n).drop i)) =
    polyDenA ctx pool (polySlice tmon tcoef base n)

private def CombineGrpInvA (pool tmon tcoef ixs : List (BitVec 64))
    (base n i j : Nat) (m0 sum : BitVec 64) : Prop :=
  ∀ ctx : Context (BitVec 64),
    sum * monWordsDen ctx (monSlice pool m0.toNat) +
      polyDenA ctx pool (gatherTerms tmon tcoef base ((ixs.take n).drop j)) =
    polyDenA ctx pool (gatherTerms tmon tcoef base ((ixs.take n).drop i))

private theorem gatherTerms_drop_cons (tmon tcoef ixs : List (BitVec 64))
    (base n j : Nat) (hj : j < n) (hn : n ≤ ixs.length) :
    gatherTerms tmon tcoef base ((ixs.take n).drop j) =
      (tmon.getD (base + (ixs[j]'(by omega)).toNat) 0#64,
       tcoef.getD (base + (ixs[j]'(by omega)).toNat) 0#64) ::
      gatherTerms tmon tcoef base ((ixs.take n).drop (j + 1)) := by
  have hcons : (ixs.take n).drop j = ixs[j]'(by omega) :: (ixs.take n).drop (j + 1) := by
    apply List.ext_getElem
    · simp [List.length_drop, List.length_take]; omega
    · intro k hk1 hk2
      cases k with
      | zero => simp
      | succ k' =>
          simp only [List.getElem_drop, List.getElem_take, List.getElem_cons_succ]; congr 1; omega
  unfold gatherTerms
  rw [hcons, List.map_cons]

private theorem bv64_combine_inner_step {pool tmon tcoef ixs : List (BitVec 64)}
    {base n i j : Nat} {m0 sum : BitVec 64}
    (hj : j < n) (hn : n ≤ ixs.length)
    (heq : monSlice pool (tmon.getD (base + (ixs[j]'(by omega)).toNat) 0#64).toNat =
      monSlice pool m0.toNat)
    (hinv : CombineGrpInvA pool tmon tcoef ixs base n i j m0 sum) :
    CombineGrpInvA pool tmon tcoef ixs base n i (j + 1) m0
      (sum + tcoef.getD (base + (ixs[j]'(by omega)).toNat) 0#64) := by
  intro ctx
  have h0 := hinv ctx
  rw [gatherTerms_drop_cons tmon tcoef ixs base n j hj hn] at h0
  simp only [polyDenA, heq] at h0
  rw [Semiring.right_distrib, BitVec.add_assoc, h0]

private theorem bv64_combine_outer_skip {pool tmon tcoef tmpMon tmpCoef ixs : List (BitVec 64)}
    {base n i j k : Nat} {m0 : BitVec 64}
    (hout : CombineOutInvA pool tmon tcoef tmpMon tmpCoef ixs base n i k)
    (hgrp : CombineGrpInvA pool tmon tcoef ixs base n i j m0 0#64) :
    CombineOutInvA pool tmon tcoef tmpMon tmpCoef ixs base n j k := by
  intro ctx
  have h1 := hout ctx
  have h2 := hgrp ctx
  simp only [BitVec.zero_mul, BitVec.zero_add] at h2
  rw [h2, h1]

private theorem bv64_combine_outer_emit {pool tmon tcoef tmpMon tmpCoef ixs : List (BitVec 64)}
    {base n i j k : Nat} {m0 sum : BitVec 64}
    (hk : k < tmpMon.length) (hkc : k < tmpCoef.length)
    (hout : CombineOutInvA pool tmon tcoef tmpMon tmpCoef ixs base n i k)
    (hgrp : CombineGrpInvA pool tmon tcoef ixs base n i j m0 sum) :
    CombineOutInvA pool tmon tcoef (tmpMon.set k m0) (tmpCoef.set k sum) ixs base n j (k + 1) := by
  intro ctx
  have h1 := hout ctx
  have h2 := hgrp ctx
  have hps : polySlice (tmpMon.set k m0) (tmpCoef.set k sum) 0 (k + 1) =
      polySlice tmpMon tmpCoef 0 k ++ [(m0, sum)] := by
    have hs := polySlice_succ (tmpMon.set k m0) (tmpCoef.set k sum) 0 k
      (by simp; omega) (by simp; omega)
    simp only [Nat.zero_add, List.getElem_set_self (by simp; exact hk),
      List.getElem_set_self (by simp; exact hkc)] at hs
    rw [hs, polySlice_prefix (bv64_take_set_ge tmpMon k k m0 (Nat.le_refl _))
      (bv64_take_set_ge tmpCoef k k sum (Nat.le_refl _)) (by omega)
      (by omega) (by simp; omega) (by omega) (by simp; omega)]
  rw [hps, polyDenA_append]
  simp only [polyDenA]
  rw [BitVec.add_zero, BitVec.add_assoc, h2, h1]

private theorem perm_range_getD_lt_bv64 {ixs : List (BitVec 64)} {n : Nat}
    (hn : n ≤ ixs.length) (hfit : n < 2 ^ 64)
    (hp : (ixs.take n).Perm ((List.range n).map (BitVec.ofNat 64)))
    (k : Nat) (hk : k < n) : (ixs.getD k 0#64).toNat < n := by
  have hmem : ixs[k]'(by omega) ∈ ixs.take n := by
    have h1 : (ixs.take n)[k]'(by simp [List.length_take]; omega) = ixs[k]'(by omega) := by simp
    rw [← h1]; exact List.getElem_mem _
  have hmemR := hp.subset hmem
  rw [List.mem_map] at hmemR
  rcases hmemR with ⟨r, hr, hrEq⟩
  rw [List.mem_range] at hr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, ← hrEq,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hr

private theorem copy_step_slice (dst src : List (BitVec 64)) (base t : Nat)
    (hbt : base + t < dst.length) (ht : t < src.length)
    (hprev : (dst.drop base).take t = src.take t) :
    ((dst.set (base + t) (src[t]'ht)).drop base).take (t + 1) = src.take (t + 1) := by
  rw [List.take_succ_eq_append_getElem ht, ← hprev]
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro u hu1 hu2
    have huk : u < t + 1 := by
      have : u < min (t + 1) (dst.length - base) := by
        simpa [List.length_take, List.length_drop, List.length_set] using hu1
      omega
    have hlen : ((dst.drop base).take t).length = t := by
      simp [List.length_take, List.length_drop]; omega
    simp only [List.getElem_take, List.getElem_drop]
    by_cases hlt : u < t
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by rw [hlen]; exact hlt)]
      simp
    · have hue : u = t := by omega
      subst hue
      rw [List.getElem_set_self (by simp; omega), List.getElem_append_right (by rw [hlen]; omega)]
      simp [hlen]

/-- `crp_bv64_copy_terms` satisfies `bv64CopyTermsSpec`. -/
public theorem crp_bv64_copy_terms_wp (Γ : Env) :
    ∀ xs m Q X, bv64CopyTermsSpec xs m Q X → Func.wp Γ crp_bv64_copy_terms_body xs m Q X := by
  rintro ⟨tmon, tcoef, tmpMon, tmpCoef, base, k, ⟨⟩⟩ mem Q X
    ⟨tms, tcs, tmps, tmpcs, R, hsep, htm59, htc59, htmp59, htmpc59, hbktm, hbktc, hktmp, hktmpc, hQ⟩
  unfold Func.wp crp_bv64_copy_terms_body
  refine wp_loop_inv (ts := [i64])
    (fun (t, ()) ml =>
      ∃ (tms' tcs' : List (BitVec 64)),
        tms'.length = tms.length ∧ tcs'.length = tcs.length ∧
        (array64 tmon tms' ⋆ array64 tcoef tcs' ⋆ array64 tmpMon tmps ⋆ array64 tmpCoef tmpcs ⋆ R)
          ml ∧
        t.toNat ≤ k.toNat ∧
        tms'.take base.toNat = tms.take base.toNat ∧
        tcs'.take base.toNat = tcs.take base.toNat ∧
        (tms'.drop base.toNat).take t.toNat = tmps.take t.toNat ∧
        (tcs'.drop base.toNat).take t.toNat = tmpcs.take t.toNat)
    (fun (t, ()) _ => k.toNat - t.toNat)
    (fun J hJ => ?_) (fun J (t, ()) ml ht_inv ih => ?_)
  · sym =>
      fsteps
      tactic => exact ⟨tms, tcs, rfl, rfl, hsep, Nat.zero_le _, rfl, rfl, by simp, by simp⟩
  · rcases ht_inv with ⟨tms', tcs', htm'L, htc'L, hml, htle, htmpref, htcpref, htmcopy, htccopy⟩
    sym =>
      fsteps
      · tactic => bv_omega
      · tactic =>
          rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ hmem2
          have htlt : t.toNat < k.toNat := by bv_omega
          have ht_idx : (t * 8#64).toNat / 8 = t.toNat := bv64_mul8_div8 t (by omega)
          have hbt_idx : ((base + t) * 8#64).toNat / 8 = base.toNat + t.toNat := by bv_omega
          have htm_get : tmps[(t * 8#64).toNat / 8]'(by omega) =
              tmps[t.toNat]'(by omega) := by congr 1
          have htc_get : tmpcs[(t * 8#64).toNat / 8]'(by omega) =
              tmpcs[t.toNat]'(by omega) := by congr 1
          have hpk1' : pk1 = tms'.set (base.toNat + t.toNat) (tmps[t.toNat]'(by omega)) :=
            hpk1.trans (by rw [htm_get, hbt_idx])
          have hpk2' : pk2 = tcs'.set (base.toNat + t.toNat) (tmpcs[t.toNat]'(by omega)) :=
            hpk2.trans (by rw [htc_get, hbt_idx])
          have ht1 : (t + 1).toNat = t.toNat + 1 := by bv_omega
          refine ⟨pk1, pk2, by rw [hpk1']; simp [htm'L], by rw [hpk2']; simp [htc'L],
            by framecalc, by omega,
            by rw [hpk1', bv64_take_set_ge _ _ _ _ (by omega)]; exact htmpref,
            by rw [hpk2', bv64_take_set_ge _ _ _ _ (by omega)]; exact htcpref, ?_, ?_⟩
          · rw [ht1, hpk1']
            exact copy_step_slice tms' tmps base.toNat t.toNat (by omega) (by omega) htmcopy
          · rw [ht1, hpk2']
            exact copy_step_slice tcs' tmpcs base.toNat t.toNat (by omega) (by omega) htccopy
      · tactic =>
          have hteq : t.toNat = k.toNat := by bv_omega
          rw [hteq] at htmcopy htccopy
          exact hQ tms' tcs' ml htm'L htc'L hml htmpref htcpref htmcopy htccopy

/-- `crp_bv64_scan_group` satisfies `bv64ScanGroupSpec`. -/
public theorem crp_bv64_scan_group_wp (Γ : Env) (hCmp : Γ.Has "crp_mon_cmp" monCmpSpec) :
    ∀ xs m Q X, bv64ScanGroupSpec xs m Q X → Func.wp Γ crp_bv64_scan_group_body xs m Q X := by
  rintro ⟨work, unit, base, n, i, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, mtop, R, hm, hmtop, hbn, hilt,
      hixBnd, hmonV, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  rw [← bv64PtrIx_from_tcoef work unit] at hsep
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  unfold Func.wp crp_bv64_scan_group_body
  sym =>
    fsteps_nogrp
    ftactic =>
      generalize hpIx2 : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
          unit * 8 + unit * 8 = pIx2 at hsep ⊢
      generalize hpIx : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + 3 * unit * 8 = pIx at hsep ⊢
      generalize hpTmpC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 +
          unit * 8 = pTmpC at hsep ⊢
      generalize hpTmpM : work + 2048 * 8 + 2 * unit * 8 + unit * 8 +
          unit * 8 = pTmpM at hsep ⊢
      generalize hpTC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 = pTC at hsep ⊢
      generalize hpTM : work + 2048 * 8 + 2 * unit * 8 = pTM at hsep ⊢
      generalize hpP : work + 2048 * 8 = pP at hsep ⊢
      have hpIxEq : pIx = bv64PtrIx work unit := by
        rw [← hpIx, ← bv64PtrIx_from_tcoef]
      have hptrs : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2 :=
        ⟨hpP.symm, hpTM.symm, hpTC.symm, hpTmpM.symm, hpTmpC.symm, hpIxEq, hpIx2.symm⟩
      clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2 hpIxEq hm
      have hidx0 : (ix[(i * 8#64).toNat / 8]'(by bv_omega)).toNat < n.toNat := by
        rw [bv64_getElem_getD0 ix (by bv_omega) (bv64_mul8_div8 i (by omega))]
        exact hixBnd i.toNat hilt
      have hbi0 : ((base + ix[(i * 8#64).toNat / 8]'(by bv_omega)) * 8#64).toNat / 8 =
          base.toNat + (ix[(i * 8#64).toNat / 8]'(by bv_omega)).toNat := by bv_omega
    fsteps_nogrp
    ftactic =>
      let idx0 := ix[(i * 8#64).toNat / 8]'(by bv_omega)
      let m0 := tmon[((base + idx0) * 8#64).toNat / 8]'(by rw [hbi0]; omega)
      let sum0 := tcoef[((base + idx0) * 8#64).toNat / 8]'(by rw [hbi0]; omega)
      have hm0V : MonValid pool mtop m0.toNat := by
        dsimp only [m0]
        rw [bv64_getElem_getD0 tmon (by rw [hbi0]; omega) hbi0]
        exact hmonV idx0.toNat hidx0
      have hgrp0 : CombineGrpInvA pool tmon tcoef ix base.toNat n.toNat i.toNat
          (i.toNat + 1) m0 sum0 := by
        intro ctx
        rw [gatherTerms_drop_cons tmon tcoef ix base.toNat n.toNat i.toNat hilt (by omega)]
        simp only [polyDenA]
        have hixEq : ix[i.toNat]'(by omega) = idx0 := by
          dsimp only [idx0]; congr 1; exact (bv64_mul8_div8 i (by omega)).symm
        have hm0Eq : m0 = tmon.getD (base.toNat + (ix[i.toNat]'(by omega)).toNat) 0#64 := by
          dsimp only [m0]; rw [hixEq]
          exact bv64_getElem_getD0 tmon (by rw [hbi0]; omega) hbi0
        have hs0Eq : sum0 = tcoef.getD (base.toNat + (ix[i.toNat]'(by omega)).toNat) 0#64 := by
          dsimp only [sum0]; rw [hixEq]
          exact bv64_getElem_getD0 tcoef (by rw [hbi0]; omega) hbi0
        rw [hm0Eq, hs0Eq]
      refine wp_join_group (ts := [i64, i64])
        (fun (sum, j, ()) mlj =>
          mlj = mem ∧ i.toNat < j.toNat ∧ j.toNat ≤ n.toNat ∧
          CombineGrpInvA pool tmon tcoef ix base.toNat n.toNat i.toNat j.toNat m0 sum)
        (fun _ (sum, j, ()) mlj hj_exit => ?_) (fun Jexit hJexit => ?_)
      · rcases hj_exit with ⟨rfl, hij, hjn, hgrp⟩
        sym =>
          fsteps
          tactic =>
            rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ _
            have hpk1' : pk1 = hdr.set 14 m0 := hpk1
            have hpk2' : pk2 = (hdr.set 14 m0).set 15 sum := hpk2.trans (by rw [hpk1'])
            have hwm' : (Bv64WorkMem work unit.toNat pk2 pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆
                R) m2 :=
              bv64WorkMem_of_ptrs hptrs (by rw [hpk2']; simp [hhL]) hpL htmL htcL htmpML htmpCL
                hixL hix2L hu64 hu58 (by framecalc)
            refine hQ j pk2 m2 hwm' ?_ hij hjn ?_ ?_
            · intro u hu14 hu15
              rw [hpk2', bv64_getD_set_ne _ _ _ _ (by omega),
                bv64_getD_set_ne _ _ _ _ (by omega)]
            · rw [hpk2', bv64_getD_set_ne _ _ _ _ (by omega),
                bv64_getD_set_self _ _ _ (by omega)]
              exact hm0V
            · intro ctx
              rw [hpk2', bv64_getD_set_self _ _ _ (by simp; omega),
                bv64_getD_set_ne _ _ _ _ (by omega),
                bv64_getD_set_self _ _ _ (by omega)]
              exact hgrp ctx
      · refine wp_loop_inv (ts := [i64, i64])
          (fun (sum, j, ()) mlj =>
            mlj = mem ∧ i.toNat < j.toNat ∧ j.toNat ≤ n.toNat ∧
            CombineGrpInvA pool tmon tcoef ix base.toNat n.toNat i.toNat j.toNat m0 sum)
          (fun (_, j, ()) _ => n.toNat - j.toNat)
          (fun J2 hJ2 => ?_) (fun J2 (sum, j, ()) mlj hj_inv ih2 => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ⟨rfl, by bv_omega, by bv_omega, by
                rw [show (i + 1).toNat = i.toNat + 1 by bv_omega]; exact hgrp0⟩
        · rcases hj_inv with ⟨rfl, hij, hjn, hgrp⟩
          sym =>
            fsteps
            · ftactic =>
                have hjlt : j.toNat < n.toNat := by bv_omega
                have hidxj : (ix[(j * 8#64).toNat / 8]'(by bv_omega)).toNat < n.toNat := by
                  rw [bv64_getElem_getD0 ix (by bv_omega) (bv64_mul8_div8 j (by omega))]
                  exact hixBnd j.toNat hjlt
              fsteps
              ftactic =>
                have hbij : ((base + ix[(j * 8#64).toNat / 8]'(by bv_omega)) * 8#64).toNat / 8 =
                    base.toNat + (ix[(j * 8#64).toNat / 8]'(by bv_omega)).toNat := by bv_omega
                have hmjV : MonValid pool mtop
                    (tmon[((base + ix[(j * 8#64).toNat / 8]'(by bv_omega)) * 8#64).toNat /
                      8]'(by rw [hbij]; omega)).toNat := by
                  rw [bv64_getElem_getD0 tmon (by rw [hbij]; omega) hbij]
                  exact hmonV _ hidxj
              fcall hCmp
              fsteps
              · tactic => exact ⟨rfl, hij, hjn, hgrp⟩
              · tactic => bv_omega
              · tactic =>
                  rename_i cmp hcmp
                  have hixEq : ix[j.toNat]'(by omega) = ix[(j * 8#64).toNat / 8]'(by bv_omega) := by
                    congr 1; exact (bv64_mul8_div8 j (by omega)).symm
                  have heqSlice : monSlice pool
                      (tmon.getD (base.toNat + (ix[j.toNat]'(by omega)).toNat) 0#64).toNat =
                      monSlice pool m0.toNat := by
                    have h0 := hcmp (by bv_omega)
                    have hmjEq : tmon[((base + ix[(j * 8#64).toNat / 8]'(by bv_omega)) *
                        8#64).toNat / 8]'(by rw [hbij]; omega) =
                        tmon.getD (base.toNat + (ix[j.toNat]'(by omega)).toNat) 0#64 := by
                      rw [hixEq]; exact bv64_getElem_getD0 tmon (by rw [hbij]; omega) hbij
                    rw [← hmjEq]; exact h0
                  have htcEq : tcoef[((base + ix[(j * 8#64).toNat / 8]'(by bv_omega)) *
                      8#64).toNat / 8]'(by rw [hbij]; omega) =
                      tcoef.getD (base.toNat + (ix[j.toNat]'(by omega)).toNat) 0#64 := by
                    rw [hixEq]; exact bv64_getElem_getD0 tcoef (by rw [hbij]; omega) hbij
                  refine ⟨rfl, by bv_omega, by bv_omega, ?_⟩
                  rw [show (j + 1).toNat = j.toNat + 1 by bv_omega, htcEq]
                  exact bv64_combine_inner_step hjlt (by omega) heqSlice hgrp
            · tactic => exact ⟨rfl, hij, hjn, hgrp⟩

/-- `crp_bv64_combine` satisfies `bv64CombineSpec`. -/
public theorem crp_bv64_combine_wp (Γ : Env)
    (hSort : Γ.Has "crp_sort_ix" sortIxSpec)
    (hScan : Γ.Has "crp_bv64_scan_group" bv64ScanGroupSpec)
    (hCopy : Γ.Has "crp_bv64_copy_terms" bv64CopyTermsSpec) :
    ∀ xs m Q X, bv64CombineSpec xs m Q X → Func.wp Γ crp_bv64_combine_body xs m Q X := by
  rintro ⟨work, unit, base, n, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, mtop, R, hm, hmtop, hbn, hmonV, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  have hbase_tmon : array64 (work + 2048 * 8 + 2 * unit * 8) tmon =
      (array64 (work + 2048 * 8 + 2 * unit * 8) (tmon.take base.toNat) ⋆
       array64 (work + 2048 * 8 + 2 * unit * 8 + base * 8#64) (tmon.drop base.toNat)) := by
    have hsp := array64_split (work + 2048 * 8 + 2 * unit * 8) tmon base.toNat (by omega) (by omega)
    have hp : work + 2048 * 8 + 2 * unit * 8 + BitVec.ofNat 64 (8 * base.toNat) =
        work + 2048 * 8 + 2 * unit * 8 + base * 8#64 := by bv_omega
    rw [hp] at hsp; exact hsp
  unfold Func.wp crp_bv64_combine_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hn0 : n.toNat = 0 := by bv_omega
        refine hQ 0#64 hdr tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun _ _ _ => rfl)
          (Nat.zero_le _) rfl rfl (fun _ hj => by simp at hj)
          (fun ctx => by simp [hn0, polySlice_zero])
    · ftactic =>
        generalize hpIx2 : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 + unit * 8 = pIx2 at hsep ⊢
        generalize hpIx : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pIx at hsep ⊢
        generalize hpTmpC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pTmpC at hsep ⊢
        generalize hpTmpM : work + 2048 * 8 + 2 * unit * 8 + unit * 8 +
            unit * 8 = pTmpM at hsep ⊢
        generalize hpTC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 = pTC at hsep ⊢
        generalize hpTM : work + 2048 * 8 + 2 * unit * 8 = pTM at hsep hbase_tmon ⊢
        generalize hpP : work + 2048 * 8 = pP at hsep ⊢
        have hptrs : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2 :=
          ⟨hpP.symm, hpTM.symm, hpTC.symm, hpTmpM.symm, hpTmpC.symm, hpIx.symm, hpIx2.symm⟩
        clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2
        have hsepSplit :
            (array64 pP pool ⋆
             array64 (pTM + base * 8#64) (tmon.drop base.toNat) ⋆
             array64 pIx ix ⋆
             array64 pIx2 ix2 ⋆
             (array64 work hdr ⋆
              array64 pTM (tmon.take base.toNat) ⋆
              array64 pTC tcoef ⋆
              array64 pTmpM tmpMon ⋆
              array64 pTmpC tmpCoef ⋆ R)) mem := by
          rw [hbase_tmon] at hsep; framecalc
        have hdropV : ∀ k < n.toNat,
            MonValid pool mtop ((tmon.drop base.toNat).getD k 0#64).toNat := fun k hk => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
            Option.getD_some, List.getElem_drop, bv64_getElem_getD0 tmon (by omega) rfl]
          exact hmonV k hk
      fcall hSort using hsepSplit
      rename_i ix' ix2' mem1 hix'L hix2'L hperm
      ftactic =>
        have hixBnd : ∀ u < n.toNat, (ix'.getD u 0#64).toNat < n.toNat :=
          perm_range_getD_lt_bv64 (by omega) (by omega) hperm
        have hwm1 : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix' ix2' ⋆
            R) mem1 :=
          bv64WorkMem_of_ptrs hptrs hhL hpL htmL htcL htmpML htmpCL (by omega) (by omega) hu64
            hu58 (by rw [hbase_tmon]; framecalc)
        have hinitDen : CombineOutInvA pool tmon tcoef tmpMon tmpCoef ix' base.toNat n.toNat 0 0 :=
            by
          intro ctx
          simp only [polySlice_zero, polyDenA, BitVec.zero_add, List.drop_zero]
          have hgp := gatherTerms_perm tmon tcoef base.toNat hperm
          rw [polyDenA_perm ctx pool hgp, gatherTerms_range tmon tcoef base.toNat n.toNat
            (by omega) (by omega) (by omega)]
        clear hsep hsepSplit hbase_tmon hm hperm hdropV
        refine wp_loop_inv (ts := [i64, i64])
          (fun (k, i, ()) ml =>
            ∃ (hdr' tm' tc' : List (BitVec 64)),
              (Bv64WorkMem work unit.toNat hdr' pool tmon tcoef tm' tc' ix' ix2' ⋆ R) ml ∧
              (∀ u, u ≠ 14 → u ≠ 15 → hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
              i.toNat ≤ n.toNat ∧ k.toNat ≤ i.toNat ∧
              (∀ u < k.toNat, MonValid pool mtop (tm'.getD u 0#64).toNat) ∧
              CombineOutInvA pool tmon tcoef tm' tc' ix' base.toNat n.toNat i.toNat k.toNat)
          (fun (_, i, ()) _ => n.toNat - i.toNat)
          (fun J hJ => ?_) (fun J (k, i, ()) ml hi_inv ih => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ⟨hdr, tmpMon, tmpCoef, hwm1, fun _ _ _ => rfl, Nat.zero_le _, Nat.le_refl _,
                fun _ hu => by simp at hu, hinitDen⟩
        · rcases hi_inv with ⟨hdr', tm', tc', hml, hhdrEq, hile, hki, htmV, houtDen⟩
          clear hwm1 hinitDen
          sym =>
            fsteps
            · ftactic =>
                have hilt : i.toNat < n.toNat := by bv_omega
              fcall hScan using hml
              rename_i j hdr'' mem2 hhdr2Eq hij hjn hm0V hgrp
              ftactic =>
                obtain ⟨hh2L, _, _, _, htm'L, htc'L, hix'L', hix2'L', _, _, hsep2⟩ :=
                  bv64WorkMem_to_ptrs hptrs hm
                have hhdrAll : ∀ u, u ≠ 14 → u ≠ 15 → hdr''.getD u 0#64 = hdr.getD u 0#64 :=
                  fun u h14 h15 => (hhdr2Eq u h14 h15).trans (hhdrEq u h14 h15)
                have hgrpInv : CombineGrpInvA pool tmon tcoef ix' base.toNat n.toNat i.toNat
                    j.toNat (hdr''.getD 14 0#64) (hdr''.getD 15 0#64) := hgrp
                clear hgrp hml hm
              fsteps
              · tactic => omega
              · tactic =>
                  have hs0 : hdr''.getD 15 0#64 = 0#64 := by
                    rw [← bv64_getElem_getD0 hdr'' (by omega) rfl]; bv_omega
                  rw [hs0] at hgrpInv
                  have hwm2 := bv64WorkMem_of_ptrs hptrs hh2L hpL htmL htcL htm'L htc'L
                    hix'L' hix2'L' hu64 hu58 hsep2
                  exact ⟨hdr'', tm', tc', hwm2, hhdrAll, hjn, by omega, htmV,
                    bv64_combine_outer_skip houtDen hgrpInv⟩
              · tactic => omega
              · tactic =>
                  rename_i _ pk1 hpk1 _ _ m3 pk2 hpk2 _ _
                  have hk_idx : (k * 8#64).toNat / 8 = k.toNat := bv64_mul8_div8 k (by omega)
                  have hm0g : hdr''[14]'(by omega) = hdr''.getD 14 0#64 :=
                    bv64_getElem_getD0 hdr'' (by omega) rfl
                  have hs0g : hdr''[15]'(by omega) = hdr''.getD 15 0#64 :=
                    bv64_getElem_getD0 hdr'' (by omega) rfl
                  have hpk1' : pk1 = tm'.set k.toNat (hdr''.getD 14 0#64) :=
                    hpk1.trans (by rw [hm0g, hk_idx])
                  have hpk2' : pk2 = tc'.set k.toNat (hdr''.getD 15 0#64) :=
                    hpk2.trans (by rw [hs0g, hk_idx])
                  have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                  have hwm3 : (Bv64WorkMem work unit.toNat hdr'' pool tmon tcoef pk1 pk2 ix' ix2' ⋆
                      R) m3 :=
                    bv64WorkMem_of_ptrs hptrs hh2L hpL htmL htcL (by rw [hpk1']; simp [htm'L])
                      (by rw [hpk2']; simp [htc'L]) hix'L' hix2'L' hu64 hu58 (by framecalc)
                  refine ⟨hdr'', pk1, pk2, hwm3, hhdrAll, hjn, by omega, ?_, ?_⟩
                  · intro u hu
                    rw [hpk1']
                    by_cases huk : u < k.toNat
                    · rw [bv64_getD_set_ne _ _ _ _ (by omega)]; exact htmV u huk
                    · have hue : u = k.toNat := by omega
                      subst hue; rw [bv64_getD_set_self _ _ _ (by omega)]; exact hm0V
                  · rw [hk1, hpk1', hpk2']
                    exact bv64_combine_outer_emit (by omega) (by omega) houtDen hgrpInv
            · ftactic =>
                have hieq : i.toNat = n.toNat := by bv_omega
                obtain ⟨hh'L, _, _, _, htm'L, htc'L, hix'L', hix2'L', _, _, hsepEnd⟩ :=
                  bv64WorkMem_to_ptrs hptrs hml
                have hcopySep :
                    (array64 pTM tmon ⋆ array64 pTC tcoef ⋆ array64 pTmpM tm' ⋆ array64 pTmpC tc' ⋆
                     (array64 work hdr' ⋆ array64 pP pool ⋆ array64 pIx ix' ⋆
                      array64 pIx2 ix2' ⋆ R)) ml := by framecalc
              fcall hCopy using hcopySep
              rename_i tmon' tcoef' mem3 htm1L htc1L htmpref htcpref htmcopy htccopy
              fsteps
              tactic =>
                have hwmEnd : (Bv64WorkMem work unit.toNat hdr' pool tmon' tcoef' tm' tc' ix' ix2' ⋆
                    R) mem3 :=
                  bv64WorkMem_of_ptrs hptrs hh'L hpL (by omega) (by omega) htm'L htc'L
                    hix'L' hix2'L' hu64 hu58 (by framecalc)
                refine hQ k hdr' tmon' tcoef' tm' tc' ix' ix2' mem3 hwmEnd hhdrEq (by omega)
                  htmpref htcpref ?_ ?_
                · intro u hu
                  have h1 : tmon'.getD (base.toNat + u) 0#64 = tm'.getD u 0#64 := by
                    have he : ((tmon'.drop base.toNat).take k.toNat)[u]'(by
                        simp [List.length_take, List.length_drop]; omega) =
                        (tm'.take k.toNat)[u]'(by simp [List.length_take]; omega) := by congr 1
                    simp only [List.getElem_take, List.getElem_drop] at he
                    rw [← bv64_getElem_getD0 tmon' (by omega) rfl,
                      ← bv64_getElem_getD0 tm' (by omega) rfl, he]
                  rw [h1]; exact htmV u hu
                · intro ctx
                  have hpsEq : polySlice tmon' tcoef' base.toNat k.toNat =
                      polySlice tm' tc' 0 k.toNat := by
                    unfold polySlice; rw [htmcopy, htccopy]; simp
                  rw [hpsEq]
                  have h := houtDen ctx
                  rw [hieq] at h
                  have hdrop : (ix'.take n.toNat).drop n.toNat = [] := by
                    apply List.drop_eq_nil_of_le
                    simp [List.length_take]; exact Nat.min_le_left _ _
                  rw [hdrop] at h
                  simpa [gatherTerms, polyDenA] using h

/-! ## 4. `crp_bv64_op_neg_wp` & `crp_bv64_op_addsub_wp` -/

private theorem bv64_polySlice_eq_of_getD {tm1 tc1 tm2 tc2 : List (BitVec 64)}
    {b1 b2 len : Nat}
    (hb1m : b1 + len ≤ tm1.length) (hb1c : b1 + len ≤ tc1.length)
    (hb2m : b2 + len ≤ tm2.length) (hb2c : b2 + len ≤ tc2.length)
    (hm : ∀ u < len, tm1.getD (b1 + u) 0#64 = tm2.getD (b2 + u) 0#64)
    (hc : ∀ u < len, tc1.getD (b1 + u) 0#64 = tc2.getD (b2 + u) 0#64) :
    polySlice tm1 tc1 b1 len = polySlice tm2 tc2 b2 len := by
  apply List.ext_getElem
  · rw [polySlice_length _ _ _ _ hb1m hb1c, polySlice_length _ _ _ _ hb2m hb2c]
  · intro i hi1 hi2
    have hlt : i < len := by rw [polySlice_length _ _ _ _ hb1m hb1c] at hi1; exact hi1
    rw [polySlice_getElem _ _ _ _ i hlt hb1m hb1c, polySlice_getElem _ _ _ _ i hlt hb2m hb2c]
    rw [bv64_getElem_getD0 tm1 (by omega) rfl, bv64_getElem_getD0 tc1 (by omega) rfl,
      bv64_getElem_getD0 tm2 (by omega) rfl, bv64_getElem_getD0 tc2 (by omega) rfl,
      hm i hlt, hc i hlt]

private theorem bv64_polySlice_neg_of_getD {tm1 tc1 tm2 tc2 : List (BitVec 64)}
    {b1 b2 len : Nat}
    (hb1m : b1 + len ≤ tm1.length) (hb1c : b1 + len ≤ tc1.length)
    (hb2m : b2 + len ≤ tm2.length) (hb2c : b2 + len ≤ tc2.length)
    (hm : ∀ u < len, tm1.getD (b1 + u) 0#64 = tm2.getD (b2 + u) 0#64)
    (hc : ∀ u < len, tc1.getD (b1 + u) 0#64 = 0#64 - tc2.getD (b2 + u) 0#64) :
    polySlice tm1 tc1 b1 len =
      (polySlice tm2 tc2 b2 len).map (fun t => (t.1, -t.2)) := by
  apply List.ext_getElem
  · rw [polySlice_length _ _ _ _ hb1m hb1c, List.length_map, polySlice_length _ _ _ _ hb2m hb2c]
  · intro i hi1 hi2
    have hlt : i < len := by rw [polySlice_length _ _ _ _ hb1m hb1c] at hi1; exact hi1
    rw [polySlice_getElem _ _ _ _ i hlt hb1m hb1c, List.getElem_map,
      polySlice_getElem _ _ _ _ i hlt hb2m hb2c]
    rw [bv64_getElem_getD0 tm1 (by omega) rfl, bv64_getElem_getD0 tc1 (by omega) rfl,
      bv64_getElem_getD0 tm2 (by omega) rfl, bv64_getElem_getD0 tc2 (by omega) rfl,
      hm i hlt, hc i hlt]
    simp

private theorem bv64_polySlice_split {tm tc : List (BitVec 64)} {b n1 n2 : Nat}
    (hm : b + (n1 + n2) ≤ tm.length) (hc : b + (n1 + n2) ≤ tc.length) :
    polySlice tm tc b (n1 + n2) =
      polySlice tm tc b n1 ++ polySlice tm tc (b + n1) n2 := by
  apply List.ext_getElem
  · rw [polySlice_length _ _ _ _ hm hc, List.length_append,
      polySlice_length _ _ _ _ (by omega) (by omega),
      polySlice_length _ _ _ _ (by omega) (by omega)]
  · intro i hi1 hi2
    have hlt : i < n1 + n2 := by rw [polySlice_length _ _ _ _ hm hc] at hi1; exact hi1
    rw [polySlice_getElem _ _ _ _ i hlt hm hc]
    have hl1 : (polySlice tm tc b n1).length = n1 :=
      polySlice_length _ _ _ _ (by omega) (by omega)
    by_cases h1 : i < n1
    · rw [List.getElem_append_left (by omega), polySlice_getElem _ _ _ _ i h1 (by omega) (by omega)]
    · rw [List.getElem_append_right (by omega)]
      simp only [hl1]
      rw [polySlice_getElem _ _ _ _ (i - n1) (by omega) (by omega) (by omega)]
      congr 1 <;> congr 1 <;> omega

private theorem bv64_band_ideal_eq1 {a b : BitVec 64}
    (ha : a = 0#64 ∨ a = 1#64) (hb : b = 0#64 ∨ b = 1#64) :
    (a &&& b = 0#64 ∨ a &&& b = 1#64) ∧ (a &&& b = 1#64 ↔ a = 1#64 ∧ b = 1#64) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- Pure postcondition assembly for `crp_bv64_op_neg`. -/
private theorem bv64_op_neg_post {unit : Nat} {hdr pool tmon tcoef tm' tc' : List (BitVec 64)}
    {abase alen ttop : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htm'L : tm'.length = unit)
    (htcL : tcoef.length = unit) (htc'L : tc'.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat)
    (habEq : abase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (halEq : alen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (httEq : ttop = hdr.getD 1 0#64)
    (hfit : ttop.toNat + alen.toNat ≤ unit) (hu58 : 2048 + 8 * unit < 2 ^ 58)
    (htmpref : tm'.take ttop.toNat = tmon.take ttop.toNat)
    (htcpref : tc'.take ttop.toNat = tcoef.take ttop.toNat)
    (hneg : ∀ u < alen.toNat,
      tm'.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      tc'.getD (ttop.toNat + u) 0#64 = 0#64 - tcoef.getD (abase.toNat + u) 0#64) :
    let pk3 := ((hdr.set 1 (ttop + alen)).set (64 + ((hdr.getD 2 0#64).toNat - 1)) ttop).set
      (128 + ((hdr.getD 2 0#64).toNat - 1)) alen
    Bv64StateWf unit pk3 pool tm' tc' ∧
    Bv64IdealSound pk3 pool tm' tc' ∧
    Bv64Extends hdr pool tmon tcoef pk3 pool tm' tc' ∧
    pk3.getD 2 0#64 = hdr.getD 2 0#64 ∧
    pk3.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ s < (hdr.getD 2 0#64).toNat - 1,
      pk3.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      pk3.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      pk3.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
    (∀ ctx : Context (BitVec 64),
      bv64StkDen ctx pk3 pool tm' tc' ((hdr.getD 2 0#64).toNat - 1) =
        - bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)) := by
  intro pk3
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
  have habnd : abase.toNat + alen.toNat ≤ ttop.toNat := by
    rw [habEq, halEq, httEq]
    exact (hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1) (by omega)).1
  have htt1 : (ttop + alen).toNat = ttop.toNat + alen.toNat := by bv_omega
  have hg1 : pk3.getD 1 0#64 = ttop + alen := by
    dsimp only [pk3]
    rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by omega)]
  have hgOth : ∀ u, u ≠ 1 → u ≠ 64 + ((hdr.getD 2 0#64).toNat - 1) →
      u ≠ 128 + ((hdr.getD 2 0#64).toNat - 1) →
      pk3.getD u 0#64 = hdr.getD u 0#64 := fun u h1 h2 h3 => by
    dsimp only [pk3]
    rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega)]
  have hgTopB : pk3.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 = ttop := by
    dsimp only [pk3]
    rw [bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp only [List.length_set, hhL]; omega)]
  have hgTopL : pk3.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 = alen := by
    dsimp only [pk3]
    rw [bv64_getD_set_self _ _ _ (by simp only [List.length_set, hhL]; omega)]
  have hext : Bv64Extends hdr pool tmon tcoef pk3 pool tm' tc' := by
    refine ⟨by rw [hgOth 0 (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
      by rw [hg1, htt1, httEq]; omega, rfl,
      by rw [← httEq]; exact htmpref, by rw [← httEq]; exact htcpref,
      by rw [hgOth 3 (by omega) (by omega) (by omega)],
      by rw [hgOth 4 (by omega) (by omega) (by omega)]; exact Nat.le_refl _,
      fun h hh => ⟨hgOth (256 + h) (by omega) (by omega) (by omega),
        hgOth (512 + h) (by omega) (by omega) (by omega)⟩,
      fun t ht => ⟨hgOth (768 + t) (by omega) (by omega) (by omega),
        hgOth (1280 + t) (by omega) (by omega) (by omega)⟩⟩
  have hwf' : Bv64StateWf unit pk3 pool tm' tc' := by
    rcases hwf with ⟨hm1, hmle, hp0, _, hsp, hnh, hns, hmV, hstk, hhyp, hstp⟩
    refine ⟨by rw [hgOth 0 (by omega) (by omega) (by omega)]; exact hm1,
      by rw [hgOth 0 (by omega) (by omega) (by omega)]; exact hmle, hp0,
      by rw [hg1, htt1]; exact hfit,
      by rw [hgOth 2 (by omega) (by omega) (by omega)]; exact hsp,
      by rw [hgOth 3 (by omega) (by omega) (by omega)]; exact hnh,
      by rw [hgOth 4 (by omega) (by omega) (by omega)]; exact hns, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hgOth 0 (by omega) (by omega) (by omega)]
      rw [hg1, htt1] at hk
      by_cases hkt : k < ttop.toNat
      · have h1 : (tm'.take ttop.toNat)[k]'(by simp [List.length_take]; omega) =
            (tmon.take ttop.toNat)[k]'(by simp [List.length_take]; omega) := by congr 1
        simp only [List.getElem_take] at h1
        rw [← bv64_getElem_getD0 tm' (by omega) rfl, h1, bv64_getElem_getD0 tmon (by omega) rfl]
        exact hmV k (by rw [← httEq]; exact hkt)
      · have hku : k - ttop.toNat < alen.toNat := by omega
        have hkeq : ttop.toNat + (k - ttop.toNat) = k := by omega
        rw [← hkeq, (hneg (k - ttop.toNat) hku).1]
        exact hmV (abase.toNat + (k - ttop.toNat)) (by rw [← httEq]; omega)
    · intro s hs
      rw [hgOth 2 (by omega) (by omega) (by omega)] at hs
      rw [hg1, htt1, hgOth (192 + s) (by omega) (by omega) (by omega)]
      by_cases hlt : s < (hdr.getD 2 0#64).toNat - 1
      · rw [hgOth (64 + s) (by omega) (by omega) (by omega),
          hgOth (128 + s) (by omega) (by omega) (by omega)]
        have ⟨hb, hi⟩ := hstk s hs
        exact ⟨by rw [httEq]; omega, hi⟩
      · have hse : s = (hdr.getD 2 0#64).toNat - 1 := by omega
        subst hse; rw [hgTopB, hgTopL]
        exact ⟨Nat.le_refl _, (hstk _ hs).2⟩
    · intro h hh
      rw [hgOth 3 (by omega) (by omega) (by omega)] at hh
      rw [hg1, htt1, hgOth (256 + h) (by omega) (by omega) (by omega),
        hgOth (512 + h) (by omega) (by omega) (by omega)]
      have := hhyp h hh; rw [httEq]; omega
    · intro t ht
      rw [hgOth 4 (by omega) (by omega) (by omega)] at ht
      rw [hg1, htt1, hgOth (768 + t) (by omega) (by omega) (by omega),
        hgOth (1280 + t) (by omega) (by omega) (by omega)]
      have := hstp t ht; rw [httEq]; omega
  have htopDen : ∀ ctx : Context (BitVec 64),
      bv64StkDen ctx pk3 pool tm' tc' ((hdr.getD 2 0#64).toNat - 1) =
        - bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1) := by
    intro ctx
    unfold bv64StkDen
    rw [hgTopB, hgTopL, ← habEq, ← halEq]
    have hps := bv64_polySlice_neg_of_getD (by omega) (by omega) (by omega) (by omega)
      (fun u hu => (hneg u hu).1) (fun u hu => (hneg u hu).2)
    rw [hps, polyDenA_neg]
  have hideal' : Bv64IdealSound pk3 pool tm' tc' := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat,
        bv64HypDen ctx hdr pool tmon tcoef h = 0#64 := fun h hh => by
      have h1 := hhyps h (by rw [hgOth 3 (by omega) (by omega) (by omega)]; exact hh)
      rwa [bv64Extends_hypDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' hh ctx] at h1
    have ⟨hstk0, hstp0⟩ := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hgOth 2 (by omega) (by omega) (by omega)] at hs
      rw [hgOth (192 + s) (by omega) (by omega) (by omega)] at hid
      by_cases hlt : s < (hdr.getD 2 0#64).toNat - 1
      · rw [bv64Extends_stkDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' hs
          (hgOth (64 + s) (by omega) (by omega) (by omega))
          (hgOth (128 + s) (by omega) (by omega) (by omega)) ctx]
        exact hstk0 s hs hid
      · have hse : s = (hdr.getD 2 0#64).toNat - 1 := by omega
        subst hse; rw [htopDen ctx, hstk0 _ hs hid]; decide
    · rw [hgOth 4 (by omega) (by omega) (by omega)] at ht
      rw [bv64Extends_stepDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' ht ctx]
      exact hstp0 t ht
  exact ⟨hwf', hideal', hext, hgOth 2 (by omega) (by omega) (by omega),
    hgOth 4 (by omega) (by omega) (by omega),
    fun s hs => ⟨hgOth (64 + s) (by omega) (by omega) (by omega),
      hgOth (128 + s) (by omega) (by omega) (by omega),
      hgOth (192 + s) (by omega) (by omega) (by omega)⟩, htopDen⟩

/-- `crp_bv64_op_neg` satisfies `bv64OpNegSpec`. -/
public theorem crp_bv64_op_neg_wp (Γ : Env) :
    ∀ xs m Q X, bv64OpNegSpec xs m Q X → Func.wp Γ crp_bv64_op_neg_body xs m Q X := by
  rintro ⟨work, unit, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  have hspLe0 : (hdr[2]'(by omega)).toNat ≤ 64 := by
    rw [bv64_getElem_getD0 hdr (by omega) rfl]; exact hwf.2.2.2.2.1
  unfold Func.wp crp_bv64_op_neg_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ 0#64 hdr tmon tcoef mem hm (fun h => absurd rfl h)
    · tactic => exact hQ 0#64 hdr tmon tcoef mem hm (fun h => absurd rfl h)
    · ftactic =>
        rename_i hcSp
        have hspEq0 : hdr[2]'(by omega) = hdr.getD 2 0#64 :=
          bv64_getElem_getD0 hdr (by omega) rfl
        have hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat := by
          have h1 : hdr[16 / 8]'(by omega) = hdr.getD 2 0#64 :=
              bv64_getElem_getD0 hdr (by omega) rfl
          rw [h1] at hcSp; change ¬(hdr.getD 2 0#64).toNat < 1 at hcSp; omega
        have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
        have httopLe : (hdr.getD 1 0#64).toNat ≤ unit.toNat := hwf.2.2.2.1
        have hidxA0 : ((64#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            64 + ((hdr.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 64 1 _ (by omega) hsp1 hspLe
        have hidxL0 : ((128#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            128 + ((hdr.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 128 1 _ (by omega) hsp1 hspLe
        have hfit0 : (hdr[8 / 8]'(by omega)).toNat +
            (hdr[((128#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
              rw [hidxL0]; omega)).toNat ≤ unit.toNat := by
          have htt0 : (hdr[8 / 8]'(by omega)).toNat ≤ unit.toNat := by
            rw [bv64_getElem_getD0 hdr (by omega) rfl]; exact httopLe
          have heqIdx : (2 ^ 64 - 1 % 2 ^ 64 + (128 + (hdr[2]'(by omega)).toNat)) % 2 ^ 64 *
              (8 % 2 ^ 64) % 2 ^ 64 / 8 =
              ((128#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8 := by
            rw [hidxL0, hspEq0]; omega
          simp only [heqIdx] at hc; omega
        generalize habV : hdr[((64#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
            rw [hidxA0]; omega) = abase
        generalize halV : hdr[((128#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
            rw [hidxL0]; omega) = alen at hfit0 ⊢
        generalize httV : hdr[8 / 8]'(by omega) = ttop at hfit0 ⊢
        generalize hspV : hdr[16 / 8]'(by omega) = sp
        have hspEq : sp = hdr.getD 2 0#64 :=
          hspV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
        have hidxA : ((64#64 + sp - 1#64) * 8#64).toNat / 8 =
            64 + ((hdr.getD 2 0#64).toNat - 1) := by
          rw [hspEq]; exact bv64_slot_idx 64 1 _ (by omega) hsp1 hspLe
        have hidxL : ((128#64 + sp - 1#64) * 8#64).toNat / 8 =
            128 + ((hdr.getD 2 0#64).toNat - 1) := by
          rw [hspEq]; exact bv64_slot_idx 128 1 _ (by omega) hsp1 hspLe
        have habEq : abase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
          habV.symm.trans (bv64_getElem_getD0 hdr (by rw [hidxA0]; omega) hidxA0)
        have halEq : alen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
          halV.symm.trans (bv64_getElem_getD0 hdr (by rw [hidxL0]; omega) hidxL0)
        have httEq : ttop = hdr.getD 1 0#64 :=
          httV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
        have habnd : abase.toNat + alen.toNat ≤ ttop.toNat := by
          rw [habEq, halEq, httEq]
          exact (hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1) (by omega)).1
        generalize hpIx2 : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 + unit * 8 = pIx2 at hsep ⊢
        generalize hpIx : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pIx at hsep ⊢
        generalize hpTmpC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pTmpC at hsep ⊢
        generalize hpTmpM : work + 2048 * 8 + 2 * unit * 8 + unit * 8 +
            unit * 8 = pTmpM at hsep ⊢
        generalize hpTC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 = pTC at hsep ⊢
        generalize hpTM : work + 2048 * 8 + 2 * unit * 8 = pTM at hsep ⊢
        generalize hpP : work + 2048 * 8 = pP at hsep ⊢
        have hptrs : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2 :=
          ⟨hpP.symm, hpTM.symm, hpTC.symm, hpTmpM.symm, hpTmpC.symm, hpIx.symm, hpIx2.symm⟩
        clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2 hm hspV hspEq0 hidxA0 hidxL0
          habV halV httV hcSp hc hspLe0
        refine wp_loop_inv (ts := [i64])
          (fun (i, ()) ml =>
            ∃ (tm' tc' : List (BitVec 64)),
              tm'.length = unit.toNat ∧ tc'.length = unit.toNat ∧
              (array64 work hdr ⋆ array64 pP pool ⋆ array64 pTM tm' ⋆ array64 pTC tc' ⋆
               array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆
               array64 pIx2 ix2 ⋆ R) ml ∧
              i.toNat ≤ alen.toNat ∧
              tm'.take ttop.toNat = tmon.take ttop.toNat ∧
              tc'.take ttop.toNat = tcoef.take ttop.toNat ∧
              (∀ u < i.toNat,
                tm'.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
                tc'.getD (ttop.toNat + u) 0#64 = 0#64 - tcoef.getD (abase.toNat + u) 0#64))
          (fun (i, ()) _ => alen.toNat - i.toNat)
          (fun J hJ => ?_) (fun J (i, ()) ml hi_inv ih => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ⟨tmon, tcoef, htmL, htcL, hsep, Nat.zero_le _, rfl, rfl,
                fun _ hu => by simp at hu⟩
        · rcases hi_inv with ⟨tm', tc', htm'L, htc'L, hml, hile, htmpref, htcpref, hneg⟩
          clear hsep
          sym =>
            fsteps
            · tactic =>
                have : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
                omega
            · tactic =>
                rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ _
                have hilt : i.toNat < alen.toNat := by omega
                have hsrc : ((abase + i) * 8#64).toNat / 8 = abase.toNat + i.toNat :=
                  bv64_add_mul8_div8 abase i (by omega)
                have hdst : ((ttop + i) * 8#64).toNat / 8 = ttop.toNat + i.toNat :=
                  bv64_add_mul8_div8 ttop i (by omega)
                have hsrcM : tm'[((abase + i) * 8#64).toNat / 8]'(by omega) =
                    tmon.getD (abase.toNat + i.toNat) 0#64 := by
                  have h1 : (tm'.take ttop.toNat)[abase.toNat + i.toNat]'(by
                      simp [List.length_take]; omega) =
                      (tmon.take ttop.toNat)[abase.toNat + i.toNat]'(by
                        simp [List.length_take]; omega) := by congr 1
                  simp only [List.getElem_take] at h1
                  rw [← bv64_getElem_getD0 tmon (by omega) rfl, ← h1]; congr 1
                have hsrcC : tc'[((abase + i) * 8#64).toNat / 8]'(by omega) =
                    tcoef.getD (abase.toNat + i.toNat) 0#64 := by
                  have h1 : (tc'.take ttop.toNat)[abase.toNat + i.toNat]'(by
                      simp [List.length_take]; omega) =
                      (tcoef.take ttop.toNat)[abase.toNat + i.toNat]'(by
                        simp [List.length_take]; omega) := by congr 1
                  simp only [List.getElem_take] at h1
                  rw [← bv64_getElem_getD0 tcoef (by omega) rfl, ← h1]; congr 1
                have hpk1' : pk1 = tm'.set (ttop.toNat + i.toNat)
                    (tmon.getD (abase.toNat + i.toNat) 0#64) :=
                  hpk1.trans (by rw [hdst, hsrcM])
                have hpk2' : pk2 = tc'.set (ttop.toNat + i.toNat)
                    (0#64 - tcoef.getD (abase.toNat + i.toNat) 0#64) :=
                  hpk2.trans (by rw [hdst, hsrcC])
                have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
                refine ⟨pk1, pk2, by rw [hpk1']; simp [htm'L], by rw [hpk2']; simp [htc'L],
                  by framecalc, by omega,
                  by rw [hpk1', bv64_take_set_ge _ _ _ _ (by omega)]; exact htmpref,
                  by rw [hpk2', bv64_take_set_ge _ _ _ _ (by omega)]; exact htcpref, ?_⟩
                intro u hu
                rw [hpk1', hpk2']
                by_cases hlt : u < i.toNat
                · rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
                  exact hneg u hlt
                · have hue : u = i.toNat := by omega
                  subst hue
                  rw [bv64_getD_set_self _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
                  exact ⟨rfl, rfl⟩
            · tactic =>
                rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ m3 pk3 hpk3 _ _
                have hieq : i.toNat = alen.toNat := by omega
                rw [hieq] at hneg
                have hpk3' : pk3 = ((hdr.set 1 (ttop + alen)).set
                    (64 + ((hdr.getD 2 0#64).toNat - 1)) ttop).set
                    (128 + ((hdr.getD 2 0#64).toNat - 1)) alen := by
                  rw [hpk3, hpk2, hpk1, hidxA, hidxL]
                have hwm3 : (Bv64WorkMem work unit.toNat pk3 pool tm' tc' tmpMon tmpCoef ix ix2 ⋆
                    R) m3 :=
                  bv64WorkMem_of_ptrs hptrs (by rw [hpk3']; simp [hhL]) hpL htm'L htc'L htmpML
                    htmpCL hixL hix2L hu64 hu58 (by framecalc)
                have hpost := bv64_op_neg_post hhL hpL htmL htm'L htcL htc'L hwf hideal hsp1
                  habEq halEq httEq hfit0 hu58 htmpref htcpref hneg
                rw [← hpk3'] at hpost
                exact hQ 1#64 pk3 tm' tc' m3 hwm3 fun _ => ⟨hsp1, hpost⟩

/-- Pure postcondition assembly for `crp_bv64_op_addsub`. -/
private theorem bv64_op_addsub_post {unit : Nat}
    {hdr hdr' pool tmon tcoef tm1 tc1 tm2 tc2 tmon' tcoef' : List (BitVec 64)}
    {abase alen aid bbase blen bid ttop k neg_b : BitVec 64}
    (hh'L : hdr'.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htm1L : tm1.length = unit) (htm2L : tm2.length = unit)
    (htm'L : tmon'.length = unit) (htcL : tcoef.length = unit) (htc1L : tc1.length = unit)
    (htc2L : tc2.length = unit) (htc'L : tcoef'.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat)
    (habEq : abase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 2)) 0#64)
    (halEq : alen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 2)) 0#64)
    (haiEq : aid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 2)) 0#64)
    (hbbEq : bbase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (hblEq : blen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (hbiEq : bid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64)
    (httEq : ttop = hdr.getD 1 0#64)
    (hfit : ttop.toNat + alen.toNat + blen.toNat ≤ unit) (hu58 : 2048 + 8 * unit < 2 ^ 58)
    (hhdr'Eq : ∀ u, u ≠ 14 → u ≠ 15 → hdr'.getD u 0#64 = hdr.getD u 0#64)
    (hkLe : k.toNat ≤ (alen + blen).toNat)
    (htmPrefAll : tmon'.take ttop.toNat = tmon.take ttop.toNat)
    (htcPrefAll : tcoef'.take ttop.toNat = tcoef.take ttop.toNat)
    (htmpref2 : tm2.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat))
    (htcpref2 : tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat))
    (hcopyA : ∀ u < alen.toNat,
      tm1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      tc1.getD (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64)
    (hcopyB : ∀ u < blen.toNat,
      tm2.getD (ttop.toNat + alen.toNat + u) 0#64 = tmon.getD (bbase.toNat + u) 0#64 ∧
      tc2.getD (ttop.toNat + alen.toNat + u) 0#64 =
        if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
        else tcoef.getD (bbase.toNat + u) 0#64)
    (hmonV3 : ∀ j < k.toNat, MonValid pool (hdr.getD 0 0#64).toNat
      (tmon'.getD (ttop.toNat + j) 0#64).toNat)
    (hcombDen : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool (polySlice tmon' tcoef' ttop.toNat k.toNat) =
        polyDenA ctx pool (polySlice tm2 tc2 ttop.toNat (alen + blen).toNat)) :
    let pk5 := ((((hdr'.set 1 (ttop + k)).set 2 (hdr.getD 2 0#64 - 1#64)).set
      (64 + ((hdr.getD 2 0#64).toNat - 2)) ttop).set
      (128 + ((hdr.getD 2 0#64).toNat - 2)) k).set
      (192 + ((hdr.getD 2 0#64).toNat - 2)) (aid &&& bid)
    Bv64StateWf unit pk5 pool tmon' tcoef' ∧
    Bv64IdealSound pk5 pool tmon' tcoef' ∧
    Bv64Extends hdr pool tmon tcoef pk5 pool tmon' tcoef' ∧
    (pk5.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat - 1 ∧
    pk5.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ s < (hdr.getD 2 0#64).toNat - 2,
      pk5.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      pk5.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      pk5.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
    (∀ ctx : Context (BitVec 64),
      bv64StkDen ctx pk5 pool tmon' tcoef' ((hdr.getD 2 0#64).toNat - 2) =
        if neg_b ≠ 0#64 then
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) -
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)
        else
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) +
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)) := by
  intro pk5
  have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
  have haInfo := hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 2) (by omega)
  have hbInfo := hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1) (by omega)
  have habnd : abase.toNat + alen.toNat ≤ ttop.toNat := by rw [habEq, halEq, httEq]; exact haInfo.1
  have hbbnd : bbase.toNat + blen.toNat ≤ ttop.toNat := by rw [hbbEq, hblEq, httEq]; exact hbInfo.1
  have habLen : (alen + blen).toNat = alen.toNat + blen.toNat := by bv_omega
  have httNew : (ttop + k).toNat = ttop.toNat + k.toNat := by bv_omega
  have hg1 : pk5.getD 1 0#64 = ttop + k := by
    dsimp only [pk5]
    rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by omega)]
  have hg2 : pk5.getD 2 0#64 = hdr.getD 2 0#64 - 1#64 := by
    dsimp only [pk5]
    rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp only [List.length_set, hh'L]; omega)]
  have hgTopB : pk5.getD (64 + ((hdr.getD 2 0#64).toNat - 2)) 0#64 = ttop := by
    dsimp only [pk5]
    rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp only [List.length_set, hh'L]; omega)]
  have hgTopL : pk5.getD (128 + ((hdr.getD 2 0#64).toNat - 2)) 0#64 = k := by
    dsimp only [pk5]
    rw [bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_self _ _ _ (by simp only [List.length_set, hh'L]; omega)]
  have hgTopI : pk5.getD (192 + ((hdr.getD 2 0#64).toNat - 2)) 0#64 = aid &&& bid := by
    dsimp only [pk5]
    rw [bv64_getD_set_self _ _ _ (by simp only [List.length_set, hh'L]; omega)]
  have hgOth : ∀ u, u ≠ 1 → u ≠ 2 → u ≠ 14 → u ≠ 15 →
      u ≠ 64 + ((hdr.getD 2 0#64).toNat - 2) → u ≠ 128 + ((hdr.getD 2 0#64).toNat - 2) →
      u ≠ 192 + ((hdr.getD 2 0#64).toNat - 2) →
      pk5.getD u 0#64 = hdr.getD u 0#64 := fun u h1 h2 h14 h15 h3 h4 h5 => by
    dsimp only [pk5]
    rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega),
      bv64_getD_set_ne _ _ _ _ (by omega), hhdr'Eq u h14 h15]
  have hspNew : (pk5.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat - 1 := by rw [hg2]; bv_omega
  have hext : Bv64Extends hdr pool tmon tcoef pk5 pool tmon' tcoef' := by
    refine ⟨by
          rw [hgOth 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact Nat.le_refl _,
      by rw [hg1, httNew, httEq]; omega, rfl,
      by rw [← httEq]; exact htmPrefAll, by rw [← httEq]; exact htcPrefAll,
      by rw [hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)],
      by rw [hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact Nat.le_refl _,
      fun h hh => ⟨hgOth (256 + h) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega),
        hgOth (512 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)⟩,
      fun t ht => ⟨hgOth (768 + t) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega),
        hgOth (1280 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)⟩⟩
  have haid01 : aid = 0#64 ∨ aid = 1#64 := by rw [haiEq]; exact haInfo.2
  have hbid01 : bid = 0#64 ∨ bid = 1#64 := by rw [hbiEq]; exact hbInfo.2
  have hband := bv64_band_ideal_eq1 haid01 hbid01
  have hwf' : Bv64StateWf unit pk5 pool tmon' tcoef' := by
    rcases hwf with ⟨hm1, hmle, hp0, _, hsp, hnh, hns, hmV, hstk, hhyp, hstp⟩
    refine ⟨by
          rw [hgOth 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact hm1,
      by rw [hgOth 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact hmle, hp0,
      by rw [hg1, httNew]; omega,
      by rw [hspNew]; omega,
      by rw [hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact hnh,
      by rw [hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact hns, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rw [hgOth 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [hg1, httNew] at hu
      by_cases hut : u < ttop.toNat
      · have h1 : (tmon'.take ttop.toNat)[u]'(by simp [List.length_take]; omega) =
            (tmon.take ttop.toNat)[u]'(by simp [List.length_take]; omega) := by congr 1
        simp only [List.getElem_take] at h1
        rw [← bv64_getElem_getD0 tmon' (by omega) rfl, h1, bv64_getElem_getD0 tmon (by omega) rfl]
        exact hmV u (by rw [← httEq]; exact hut)
      · have h1 := hmonV3 (u - ttop.toNat) (by omega)
        have hue : ttop.toNat + (u - ttop.toNat) = u := by omega
        rwa [hue] at h1
    · intro s hs
      rw [hspNew] at hs; rw [hg1, httNew]
      by_cases hlt : s < (hdr.getD 2 0#64).toNat - 2
      · rw [hgOth (64 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega),
          hgOth (128 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega),
          hgOth (192 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)]
        have ⟨hb, hi⟩ := hstk s (by omega)
        exact ⟨by rw [httEq]; omega, hi⟩
      · have hse : s = (hdr.getD 2 0#64).toNat - 2 := by omega
        subst hse; rw [hgTopB, hgTopL, hgTopI]
        exact ⟨Nat.le_refl _, hband.1⟩
    · intro h hh
      rw [hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)] at hh
      rw [hg1, httNew,
        hgOth (256 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega),
        hgOth (512 + h) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)]
      have := hhyp h hh; rw [httEq]; omega
    · intro t ht
      rw [hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)] at ht
      rw [hg1, httNew,
        hgOth (768 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega),
        hgOth (1280 + t) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)]
      have := hstp t ht; rw [httEq]; omega
  have htopDen : ∀ ctx : Context (BitVec 64),
      bv64StkDen ctx pk5 pool tmon' tcoef' ((hdr.getD 2 0#64).toNat - 2) =
        if neg_b ≠ 0#64 then
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) -
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)
        else
          bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) +
            bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1) := by
    intro ctx
    unfold bv64StkDen
    rw [hgTopB, hgTopL, ← habEq, ← halEq, ← hbbEq, ← hblEq, hcombDen ctx,
      habLen, bv64_polySlice_split (by omega) (by omega), polyDenA_append]
    have hpsA : polySlice tm2 tc2 ttop.toNat alen.toNat =
        polySlice tmon tcoef abase.toNat alen.toNat := by
      apply bv64_polySlice_eq_of_getD (by omega) (by omega) (by omega) (by omega)
      · intro u hu
        have h1 : (tm2.take (ttop.toNat + alen.toNat))[ttop.toNat + u]'(by
            simp [List.length_take]; omega) =
            (tm1.take (ttop.toNat + alen.toNat))[ttop.toNat + u]'(by
              simp [List.length_take]; omega) := by congr 1
        simp only [List.getElem_take] at h1
        rw [← bv64_getElem_getD0 tm2 (by omega) rfl, h1,
          bv64_getElem_getD0 tm1 (by omega) rfl, (hcopyA u hu).1]
      · intro u hu
        have h1 : (tc2.take (ttop.toNat + alen.toNat))[ttop.toNat + u]'(by
            simp [List.length_take]; omega) =
            (tc1.take (ttop.toNat + alen.toNat))[ttop.toNat + u]'(by
              simp [List.length_take]; omega) := by congr 1
        simp only [List.getElem_take] at h1
        rw [← bv64_getElem_getD0 tc2 (by omega) rfl, h1,
          bv64_getElem_getD0 tc1 (by omega) rfl, (hcopyA u hu).2]
    rw [hpsA]
    split
    · rename_i hneg
      have hpsB : polySlice tm2 tc2 (ttop.toNat + alen.toNat) blen.toNat =
          (polySlice tmon tcoef bbase.toNat blen.toNat).map (fun t => (t.1, -t.2)) :=
        bv64_polySlice_neg_of_getD (by omega) (by omega) (by omega) (by omega)
          (fun u hu => (hcopyB u hu).1)
          (fun u hu => by have h := (hcopyB u hu).2; simpa [hneg] using h)
      rw [hpsB, polyDenA_neg]; bv_omega
    · rename_i hneg
      have hpsB : polySlice tm2 tc2 (ttop.toNat + alen.toNat) blen.toNat =
          polySlice tmon tcoef bbase.toNat blen.toNat :=
        bv64_polySlice_eq_of_getD (by omega) (by omega) (by omega) (by omega)
          (fun u hu => (hcopyB u hu).1)
          (fun u hu => by have h := (hcopyB u hu).2; simpa [hneg] using h)
      rw [hpsB]
  have hideal' : Bv64IdealSound pk5 pool tmon' tcoef' := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat,
        bv64HypDen ctx hdr pool tmon tcoef h = 0#64 := fun h hh => by
      have h1 := hhyps h (by
        rw [hgOth 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hh)
      rwa [bv64Extends_hypDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' hh ctx] at h1
    have ⟨hstk0, hstp0⟩ := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hspNew] at hs
      by_cases hlt : s < (hdr.getD 2 0#64).toNat - 2
      · rw [hgOth (192 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)] at hid
        rw [bv64Extends_stkDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' (by omega)
          (hgOth (64 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega))
          (hgOth (128 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)) ctx]
        exact hstk0 s (by omega) hid
      · have hse : s = (hdr.getD 2 0#64).toNat - 2 := by omega
        subst hse; rw [hgTopI] at hid
        have ⟨ha1, hb1⟩ := hband.2.mp hid
        rw [haiEq] at ha1; rw [hbiEq] at hb1
        have hda := hstk0 ((hdr.getD 2 0#64).toNat - 2) (by omega) ha1
        have hdb := hstk0 ((hdr.getD 2 0#64).toNat - 1) (by omega) hb1
        rw [htopDen ctx, hda, hdb]; split <;> decide
    · rw [hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)] at ht
      rw [bv64Extends_stepDen hwf hpL hpL htmL htm'L htcL htc'L hext hwf' ht ctx]
      exact hstp0 t ht
  exact ⟨hwf', hideal', hext, hspNew,
    hgOth 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun s hs => ⟨hgOth (64 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega),
      hgOth (128 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hgOth (192 + s) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)⟩, htopDen⟩

private theorem bv64_addsub_loop2_step
    {tmon tcoef tm1 tc1 tm2 tc2 : List (BitVec 64)}
    {unit ttop alen bbase blen j neg_b : BitVec 64}
    (htmL : tmon.length = unit.toNat) (htcL : tcoef.length = unit.toNat)
    (htm2L : tm2.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hfit0 : ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat)
    (hbbnd : bbase.toNat + blen.toNat ≤ ttop.toNat)
    (hjlt : j.toNat < blen.toNat)
    (htmpref1 : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htmpref2 : tm2.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat))
    (htcpref2 : tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat))
    (hcopyB : ∀ u < j.toNat,
      tm2.getD (ttop.toNat + alen.toNat + u) 0#64 = tmon.getD (bbase.toNat + u) 0#64 ∧
      tc2.getD (ttop.toNat + alen.toNat + u) 0#64 =
        if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
        else tcoef.getD (bbase.toNat + u) 0#64)
    {pk1 pk2 : List (BitVec 64)} {cv : BitVec 64}
    (hcv : cv = if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + j.toNat) 0#64
      else tcoef.getD (bbase.toNat + j.toNat) 0#64)
    (hpk1 : pk1 = tm2.set (((ttop + alen + j) * 8#64).toNat / 8)
      (tm2[((bbase + j) * 8#64).toNat / 8]'(by
        rw [bv64_add_mul8_div8 bbase j (by omega)]; omega)))
    (hpk2 : pk2 = tc2.set (((ttop + alen + j) * 8#64).toNat / 8) cv) :
    pk1.length = unit.toNat ∧ pk2.length = unit.toNat ∧
    (j + 1).toNat ≤ blen.toNat ∧
    pk1.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat) ∧
    pk2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat) ∧
    (∀ u < (j + 1).toNat,
      pk1.getD (ttop.toNat + alen.toNat + u) 0#64 = tmon.getD (bbase.toNat + u) 0#64 ∧
      pk2.getD (ttop.toNat + alen.toNat + u) 0#64 =
        if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
        else tcoef.getD (bbase.toNat + u) 0#64) := by
  have hsrc : ((bbase + j) * 8#64).toNat / 8 = bbase.toNat + j.toNat :=
    bv64_add_mul8_div8 bbase j (by omega)
  have hdst : ((ttop + alen + j) * 8#64).toNat / 8 = ttop.toNat + alen.toNat + j.toNat :=
    bv64_add3_mul8_div8 ttop alen j (by omega)
  have htm2p : tm2.take ttop.toNat = tmon.take ttop.toNat := by
    have h := congrArg (List.take ttop.toNat) htmpref2
    simp only [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)] at h
    exact h.trans htmpref1
  have hsrcM : tm2[((bbase + j) * 8#64).toNat / 8]'(by rw [hsrc]; omega) =
      tmon.getD (bbase.toNat + j.toNat) 0#64 := by
    have h1 : (tm2.take ttop.toNat)[bbase.toNat + j.toNat]'(by simp [List.length_take]; omega) =
        (tmon.take ttop.toNat)[bbase.toNat + j.toNat]'(by simp [List.length_take]; omega) := by
      congr 1
    simp only [List.getElem_take] at h1
    rw [← bv64_getElem_getD0 tmon (by omega) rfl, ← h1]; congr 1
  have hpk1' : pk1 = tm2.set (ttop.toNat + alen.toNat + j.toNat)
      (tmon.getD (bbase.toNat + j.toNat) 0#64) := hpk1.trans (by rw [hdst, hsrcM])
  have hpk2' : pk2 = tc2.set (ttop.toNat + alen.toNat + j.toNat) cv := hpk2.trans (by rw [hdst])
  have hj1 : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
  refine ⟨by rw [hpk1']; simp [htm2L], by rw [hpk2']; simp [htc2L], by omega,
    by rw [hpk1', bv64_take_set_ge _ _ _ _ (by omega)]; exact htmpref2,
    by rw [hpk2', bv64_take_set_ge _ _ _ _ (by omega)]; exact htcpref2, ?_⟩
  intro u hu
  rw [hpk1', hpk2']
  by_cases hlt : u < j.toNat
  · rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
    exact hcopyB u hlt
  · have hue : u = j.toNat := by omega
    subst hue
    rw [bv64_getD_set_self _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
    exact ⟨rfl, hcv⟩

private theorem bv64_addsub_srcC
    {tcoef tc1 tc2 : List (BitVec 64)} {unit ttop alen bbase blen j : BitVec 64}
    (htcL : tcoef.length = unit.toNat) (htc2L : tc2.length = unit.toNat)
    (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hfit0 : ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat)
    (hbbnd : bbase.toNat + blen.toNat ≤ ttop.toNat) (hjlt : j.toNat < blen.toNat)
    (htcpref1 : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (htcpref2 : tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat)) :
    tc2[((bbase + j) * 8#64).toNat / 8]'(by
      rw [bv64_add_mul8_div8 bbase j (by omega)]; omega) =
    tcoef.getD (bbase.toNat + j.toNat) 0#64 := by
  have hsrc : ((bbase + j) * 8#64).toNat / 8 = bbase.toNat + j.toNat :=
    bv64_add_mul8_div8 bbase j (by omega)
  have htc2p : tc2.take ttop.toNat = tcoef.take ttop.toNat := by
    have h := congrArg (List.take ttop.toNat) htcpref2
    simp only [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)] at h
    exact h.trans htcpref1
  have h1 : (tc2.take ttop.toNat)[bbase.toNat + j.toNat]'(by simp [List.length_take]; omega) =
      (tcoef.take ttop.toNat)[bbase.toNat + j.toNat]'(by simp [List.length_take]; omega) := by
    congr 1
  simp only [List.getElem_take] at h1
  rw [← bv64_getElem_getD0 tcoef (by omega) rfl, ← h1]; congr 1

private theorem bv64_addsub_loop1_step
    {tmon tcoef tm1 tc1 : List (BitVec 64)}
    {unit ttop abase alen blen i : BitVec 64}
    (htmL : tmon.length = unit.toNat) (htcL : tcoef.length = unit.toNat)
    (htm1L : tm1.length = unit.toNat) (htc1L : tc1.length = unit.toNat)
    (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hfit0 : ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat)
    (habnd : abase.toNat + alen.toNat ≤ ttop.toNat)
    (hilt : i.toNat < alen.toNat)
    (htmpref1 : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htcpref1 : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (hcopyA : ∀ u < i.toNat,
      tm1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      tc1.getD (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64)
    {pk1 pk2 : List (BitVec 64)}
    (hpk1 : pk1 = tm1.set (((ttop + i) * 8#64).toNat / 8)
      (tm1[((abase + i) * 8#64).toNat / 8]'(by
        rw [bv64_add_mul8_div8 abase i (by omega)]; omega)))
    (hpk2 : pk2 = tc1.set (((ttop + i) * 8#64).toNat / 8)
      (tc1[((abase + i) * 8#64).toNat / 8]'(by
        rw [bv64_add_mul8_div8 abase i (by omega)]; omega))) :
    pk1.length = unit.toNat ∧ pk2.length = unit.toNat ∧
    (i + 1).toNat ≤ alen.toNat ∧
    pk1.take ttop.toNat = tmon.take ttop.toNat ∧
    pk2.take ttop.toNat = tcoef.take ttop.toNat ∧
    (∀ u < (i + 1).toNat,
      pk1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      pk2.getD (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64) := by
  have hsrc : ((abase + i) * 8#64).toNat / 8 = abase.toNat + i.toNat :=
    bv64_add_mul8_div8 abase i (by omega)
  have hdst : ((ttop + i) * 8#64).toNat / 8 = ttop.toNat + i.toNat :=
    bv64_add_mul8_div8 ttop i (by omega)
  have hsrcM : tm1[((abase + i) * 8#64).toNat / 8]'(by rw [hsrc]; omega) =
      tmon.getD (abase.toNat + i.toNat) 0#64 := by
    have h1 : (tm1.take ttop.toNat)[abase.toNat + i.toNat]'(by simp [List.length_take]; omega) =
        (tmon.take ttop.toNat)[abase.toNat + i.toNat]'(by simp [List.length_take]; omega) := by
      congr 1
    simp only [List.getElem_take] at h1
    rw [← bv64_getElem_getD0 tmon (by omega) rfl, ← h1]; congr 1
  have hsrcC : tc1[((abase + i) * 8#64).toNat / 8]'(by rw [hsrc]; omega) =
      tcoef.getD (abase.toNat + i.toNat) 0#64 := by
    have h1 : (tc1.take ttop.toNat)[abase.toNat + i.toNat]'(by simp [List.length_take]; omega) =
        (tcoef.take ttop.toNat)[abase.toNat + i.toNat]'(by simp [List.length_take]; omega) := by
      congr 1
    simp only [List.getElem_take] at h1
    rw [← bv64_getElem_getD0 tcoef (by omega) rfl, ← h1]; congr 1
  have hpk1' : pk1 = tm1.set (ttop.toNat + i.toNat) (tmon.getD (abase.toNat + i.toNat) 0#64) :=
    hpk1.trans (by rw [hdst, hsrcM])
  have hpk2' : pk2 = tc1.set (ttop.toNat + i.toNat) (tcoef.getD (abase.toNat + i.toNat) 0#64) :=
    hpk2.trans (by rw [hdst, hsrcC])
  have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
  refine ⟨by rw [hpk1']; simp [htm1L], by rw [hpk2']; simp [htc1L], by omega,
    by rw [hpk1', bv64_take_set_ge _ _ _ _ (by omega)]; exact htmpref1,
    by rw [hpk2', bv64_take_set_ge _ _ _ _ (by omega)]; exact htcpref1, ?_⟩
  intro u hu
  rw [hpk1', hpk2']
  by_cases hlt : u < i.toNat
  · rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)]
    exact hcopyA u hlt
  · have hue : u = i.toNat := by omega
    subst hue
    rw [bv64_getD_set_self _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
    exact ⟨rfl, rfl⟩

private theorem bv64_addsub_pre_combine
    {hdr pool tmon tcoef tm1 tc1 tm2 tc2 : List (BitVec 64)}
    {unit ttop abase alen bbase blen neg_b : BitVec 64}
    (htm1L : tm1.length = unit.toNat) (htm2L : tm2.length = unit.toNat)
    (hu58 : 2048 + 8 * unit.toNat < 2 ^ 58)
    (hwf : Bv64StateWf unit.toNat hdr pool tmon tcoef)
    (httEq : ttop = hdr.getD 1 0#64)
    (hfit0 : ttop.toNat + alen.toNat + blen.toNat ≤ unit.toNat)
    (habnd : abase.toNat + alen.toNat ≤ ttop.toNat)
    (hbbnd : bbase.toNat + blen.toNat ≤ ttop.toNat)
    (htmpref1 : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htcpref1 : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (htmpref2 : tm2.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat))
    (htcpref2 : tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat))
    (hcopyA : ∀ u < alen.toNat,
      tm1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
      tc1.getD (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64)
    (hcopyB : ∀ u < blen.toNat,
      tm2.getD (ttop.toNat + alen.toNat + u) 0#64 = tmon.getD (bbase.toNat + u) 0#64 ∧
      tc2.getD (ttop.toNat + alen.toNat + u) 0#64 =
        if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
        else tcoef.getD (bbase.toNat + u) 0#64) :
    tm2.take ttop.toNat = tmon.take ttop.toNat ∧
    tc2.take ttop.toNat = tcoef.take ttop.toNat ∧
    (∀ u < (alen + blen).toNat,
      MonValid pool (hdr.getD 0 0#64).toNat (tm2.getD (ttop.toNat + u) 0#64).toNat) := by
  have htm2p : tm2.take ttop.toNat = tmon.take ttop.toNat := by
    have h := congrArg (List.take ttop.toNat) htmpref2
    simp only [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)] at h
    exact h.trans htmpref1
  have htc2p : tc2.take ttop.toNat = tcoef.take ttop.toNat := by
    have h := congrArg (List.take ttop.toNat) htcpref2
    simp only [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)] at h
    exact h.trans htcpref1
  have habLen : (alen + blen).toNat = alen.toNat + blen.toNat :=
    bv64_add_toNat alen blen (by omega)
  refine ⟨htm2p, htc2p, ?_⟩
  intro u hu
  rw [habLen] at hu
  by_cases hua : u < alen.toNat
  · have h1 : (tm2.take (ttop.toNat + alen.toNat))[ttop.toNat + u]'(by
        simp [List.length_take]; omega) =
        (tm1.take (ttop.toNat + alen.toNat))[ttop.toNat + u]'(by
          simp [List.length_take]; omega) := by congr 1
    simp only [List.getElem_take] at h1
    rw [← bv64_getElem_getD0 tm2 (by omega) rfl, h1,
      bv64_getElem_getD0 tm1 (by omega) rfl, (hcopyA u hua).1]
    exact hwf.2.2.2.2.2.2.2.1 (abase.toNat + u) (by rw [← httEq]; omega)
  · have hub : u - alen.toNat < blen.toNat := by omega
    have hue : ttop.toNat + alen.toNat + (u - alen.toNat) = ttop.toNat + u := by omega
    rw [← hue, (hcopyB (u - alen.toNat) hub).1]
    exact hwf.2.2.2.2.2.2.2.1 (bbase.toNat + (u - alen.toNat)) (by rw [← httEq]; omega)

/-- `crp_bv64_op_addsub` satisfies `bv64OpAddSubSpec`. -/
public theorem crp_bv64_op_addsub_wp (Γ : Env)
    (hComb : Γ.Has "crp_bv64_combine" bv64CombineSpec) :
    ∀ xs m Q X, bv64OpAddSubSpec xs m Q X → Func.wp Γ crp_bv64_op_addsub_body xs m Q X := by
  rintro ⟨work, unit, neg_b, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, htmpML, htmpCL, hixL, hix2L, hu64, hu58, hsep⟩ :=
    bv64WorkMem_to_sep hm
  dsimp only [bv64PtrPool, bv64PtrTmon, bv64PtrTcoef, bv64PtrTmpMon, bv64PtrTmpCoef,
    bv64PtrIx, bv64PtrIx2] at hsep
  have hspLe0 : (hdr[2]'(by omega)).toNat ≤ 64 := by
    rw [bv64_getElem_getD0 hdr (by omega) rfl]; exact hwf.2.2.2.2.1
  unfold Func.wp crp_bv64_op_addsub_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ 0#64 hdr tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
    · tactic => exact hQ 0#64 hdr tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
    · tactic => exact hQ 0#64 hdr tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
    · ftactic =>
        rename_i hcSp hcFitA
        have hspEq0 : hdr[2]'(by omega) = hdr.getD 2 0#64 :=
          bv64_getElem_getD0 hdr (by omega) rfl
        have hsp2 : 2 ≤ (hdr.getD 2 0#64).toNat := by
          have h1 : hdr[16 / 8]'(by omega) = hdr.getD 2 0#64 :=
              bv64_getElem_getD0 hdr (by omega) rfl
          rw [h1] at hcSp; change ¬(hdr.getD 2 0#64).toNat < 2 at hcSp; omega
        have hspLe : (hdr.getD 2 0#64).toNat ≤ 64 := hwf.2.2.2.2.1
        have httopLe : (hdr.getD 1 0#64).toNat ≤ unit.toNat := hwf.2.2.2.1
        have hidxAB0 : ((64#64 + hdr[2]'(by omega) - 2#64) * 8#64).toNat / 8 =
            64 + ((hdr.getD 2 0#64).toNat - 2) := by
          rw [hspEq0]; exact bv64_slot_idx 64 2 _ (by omega) hsp2 hspLe
        have hidxAL0 : ((128#64 + hdr[2]'(by omega) - 2#64) * 8#64).toNat / 8 =
            128 + ((hdr.getD 2 0#64).toNat - 2) := by
          rw [hspEq0]; exact bv64_slot_idx 128 2 _ (by omega) hsp2 hspLe
        have hidxAI0 : ((192#64 + hdr[2]'(by omega) - 2#64) * 8#64).toNat / 8 =
            192 + ((hdr.getD 2 0#64).toNat - 2) := by
          rw [hspEq0]; exact bv64_slot_idx 192 2 _ (by omega) hsp2 hspLe
        have hidxBB0 : ((64#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            64 + ((hdr.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 64 1 _ (by omega) (by omega) hspLe
        have hidxBL0 : ((128#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            128 + ((hdr.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 128 1 _ (by omega) (by omega) hspLe
        have hidxBI0 : ((192#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8 =
            192 + ((hdr.getD 2 0#64).toNat - 1) := by
          rw [hspEq0]; exact bv64_slot_idx 192 1 _ (by omega) (by omega) hspLe
        have hfit0 : (hdr[8 / 8]'(by omega)).toNat +
            (hdr[((128#64 + hdr[2]'(by omega) - 2#64) * 8#64).toNat / 8]'(by
              rw [hidxAL0]; omega)).toNat +
            (hdr[((128#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
              rw [hidxBL0]; omega)).toNat ≤ unit.toNat := by
          have htt0 : (hdr[8 / 8]'(by omega)).toNat ≤ unit.toNat := by
            rw [bv64_getElem_getD0 hdr (by omega) rfl]; exact httopLe
          have heqA : (2 ^ 64 - 2 % 2 ^ 64 + (128 + (hdr[2]'(by omega)).toNat)) % 2 ^ 64 *
              (8 % 2 ^ 64) % 2 ^ 64 / 8 =
              ((128#64 + hdr[2]'(by omega) - 2#64) * 8#64).toNat / 8 := by
            rw [hidxAL0, hspEq0]; omega
          have heqB : (2 ^ 64 - 1 % 2 ^ 64 + (128 + (hdr[2]'(by omega)).toNat)) % 2 ^ 64 *
              (8 % 2 ^ 64) % 2 ^ 64 / 8 =
              ((128#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8 := by
            rw [hidxBL0, hspEq0]; omega
          simp only [heqA, heqB] at hcFitA hc; omega
        generalize habV : hdr[((64#64 + hdr[2]'(by omega) - 2#64) * 8#64).toNat / 8]'(by
            rw [hidxAB0]; omega) = abase
        generalize halV : hdr[((128#64 + hdr[2]'(by omega) - 2#64) * 8#64).toNat / 8]'(by
            rw [hidxAL0]; omega) = alen at hfit0 ⊢
        generalize haiV : hdr[((192#64 + hdr[2]'(by omega) - 2#64) * 8#64).toNat / 8]'(by
            rw [hidxAI0]; omega) = aid
        generalize hbbV : hdr[((64#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
            rw [hidxBB0]; omega) = bbase
        generalize hblV : hdr[((128#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
            rw [hidxBL0]; omega) = blen at hfit0 ⊢
        generalize hbiV : hdr[((192#64 + hdr[2]'(by omega) - 1#64) * 8#64).toNat / 8]'(by
            rw [hidxBI0]; omega) = bid
        generalize httV : hdr[8 / 8]'(by omega) = ttop at hfit0 ⊢
        generalize hspV : hdr[16 / 8]'(by omega) = sp
        have hspEq : sp = hdr.getD 2 0#64 :=
          hspV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
        have hidxAB : ((64#64 + sp - 2#64) * 8#64).toNat / 8 =
            64 + ((hdr.getD 2 0#64).toNat - 2) := by
          rw [hspEq]; exact bv64_slot_idx 64 2 _ (by omega) hsp2 hspLe
        have hidxAL : ((128#64 + sp - 2#64) * 8#64).toNat / 8 =
            128 + ((hdr.getD 2 0#64).toNat - 2) := by
          rw [hspEq]; exact bv64_slot_idx 128 2 _ (by omega) hsp2 hspLe
        have hidxAI : ((192#64 + sp - 2#64) * 8#64).toNat / 8 =
            192 + ((hdr.getD 2 0#64).toNat - 2) := by
          rw [hspEq]; exact bv64_slot_idx 192 2 _ (by omega) hsp2 hspLe
        have habEq : abase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 2)) 0#64 :=
          habV.symm.trans (bv64_getElem_getD0 hdr (by rw [hidxAB0]; omega) hidxAB0)
        have halEq : alen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 2)) 0#64 :=
          halV.symm.trans (bv64_getElem_getD0 hdr (by rw [hidxAL0]; omega) hidxAL0)
        have haiEq : aid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 2)) 0#64 :=
          haiV.symm.trans (bv64_getElem_getD0 hdr (by rw [hidxAI0]; omega) hidxAI0)
        have hbbEq : bbase = hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
          hbbV.symm.trans (bv64_getElem_getD0 hdr (by rw [hidxBB0]; omega) hidxBB0)
        have hblEq : blen = hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
          hblV.symm.trans (bv64_getElem_getD0 hdr (by rw [hidxBL0]; omega) hidxBL0)
        have hbiEq : bid = hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
          hbiV.symm.trans (bv64_getElem_getD0 hdr (by rw [hidxBI0]; omega) hidxBI0)
        have httEq : ttop = hdr.getD 1 0#64 :=
          httV.symm.trans (bv64_getElem_getD0 hdr (by omega) rfl)
        have habnd : abase.toNat + alen.toNat ≤ ttop.toNat := by
          rw [habEq, halEq, httEq]
          exact (hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 2) (by omega)).1
        have hbbnd : bbase.toNat + blen.toNat ≤ ttop.toNat := by
          rw [hbbEq, hblEq, httEq]
          exact (hwf.2.2.2.2.2.2.2.2.1 ((hdr.getD 2 0#64).toNat - 1) (by omega)).1
        generalize hpIx2 : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 + unit * 8 = pIx2 at hsep ⊢
        generalize hpIx : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pIx at hsep ⊢
        generalize hpTmpC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 + unit * 8 +
            unit * 8 = pTmpC at hsep ⊢
        generalize hpTmpM : work + 2048 * 8 + 2 * unit * 8 + unit * 8 +
            unit * 8 = pTmpM at hsep ⊢
        generalize hpTC : work + 2048 * 8 + 2 * unit * 8 + unit * 8 = pTC at hsep ⊢
        generalize hpTM : work + 2048 * 8 + 2 * unit * 8 = pTM at hsep ⊢
        generalize hpP : work + 2048 * 8 = pP at hsep ⊢
        have hptrs : Bv64PtrsEq work unit pP pTM pTC pTmpM pTmpC pIx pIx2 :=
          ⟨hpP.symm, hpTM.symm, hpTC.symm, hpTmpM.symm, hpTmpC.symm, hpIx.symm, hpIx2.symm⟩
        clear hpP hpTM hpTC hpTmpM hpTmpC hpIx hpIx2 hm hspV hspEq0 hidxAB0 hidxAL0 hidxAI0
          hidxBB0 hidxBL0 hidxBI0 habV halV haiV hbbV hblV hbiV httV hcSp hcFitA hc hspLe0
        -- Loop 1: copy A into [ttop .. ttop + alen)
        refine wp_loop_inv (ts := [i64])
          (fun (i, ()) ml =>
            ∃ (tm1 tc1 : List (BitVec 64)),
              tm1.length = unit.toNat ∧ tc1.length = unit.toNat ∧
              (array64 work hdr ⋆ array64 pP pool ⋆ array64 pTM tm1 ⋆ array64 pTC tc1 ⋆
               array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆
               array64 pIx2 ix2 ⋆ R) ml ∧
              i.toNat ≤ alen.toNat ∧
              tm1.take ttop.toNat = tmon.take ttop.toNat ∧
              tc1.take ttop.toNat = tcoef.take ttop.toNat ∧
              (∀ u < i.toNat,
                tm1.getD (ttop.toNat + u) 0#64 = tmon.getD (abase.toNat + u) 0#64 ∧
                tc1.getD (ttop.toNat + u) 0#64 = tcoef.getD (abase.toNat + u) 0#64))
          (fun (i, ()) _ => alen.toNat - i.toNat)
          (fun J hJ => ?_) (fun J (i, ()) ml hi_inv ih => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ⟨tmon, tcoef, htmL, htcL, hsep, Nat.zero_le _, rfl, rfl,
                fun _ hu => by simp at hu⟩
        · rcases hi_inv with ⟨tm1, tc1, htm1L, htc1L, hml, hile, htmpref1, htcpref1, hcopyA⟩
          clear hsep
          sym =>
            fsteps_nogrp
            · tactic =>
                have : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
                omega
            · tactic =>
                rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ _
                have hst := bv64_addsub_loop1_step htmL htcL htm1L htc1L hu58 hfit0 habnd
                  (by omega) htmpref1 htcpref1 hcopyA hpk1 hpk2
                exact ⟨pk1, pk2, hst.1, hst.2.1, by framecalc, hst.2.2.1,
                  hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
            · -- Loop 1 done -> Loop 2: copy ±B into [ttop + alen .. ttop + alen + blen)
              ftactic =>
                have hieq : i.toNat = alen.toNat := by omega
                rw [hieq] at hcopyA
                refine wp_loop_inv (ts := [i64])
                  (fun (j, ()) ml2 =>
                    ∃ (tm2 tc2 : List (BitVec 64)),
                      tm2.length = unit.toNat ∧ tc2.length = unit.toNat ∧
                      (array64 work hdr ⋆ array64 pP pool ⋆ array64 pTM tm2 ⋆ array64 pTC tc2 ⋆
                       array64 pTmpM tmpMon ⋆ array64 pTmpC tmpCoef ⋆ array64 pIx ix ⋆
                       array64 pIx2 ix2 ⋆ R) ml2 ∧
                      j.toNat ≤ blen.toNat ∧
                      tm2.take (ttop.toNat + alen.toNat) = tm1.take (ttop.toNat + alen.toNat) ∧
                      tc2.take (ttop.toNat + alen.toNat) = tc1.take (ttop.toNat + alen.toNat) ∧
                      (∀ u < j.toNat,
                        tm2.getD (ttop.toNat + alen.toNat + u) 0#64 =
                          tmon.getD (bbase.toNat + u) 0#64 ∧
                        tc2.getD (ttop.toNat + alen.toNat + u) 0#64 =
                          if neg_b ≠ 0#64 then 0#64 - tcoef.getD (bbase.toNat + u) 0#64
                          else tcoef.getD (bbase.toNat + u) 0#64))
                  (fun (j, ()) _ => blen.toNat - j.toNat)
                  (fun J2 hJ2 => ?_) (fun J2 (j, ()) ml2 hj_inv ih2 => ?_)
                · sym =>
                    fsteps
                    tactic =>
                      exact ⟨tm1, tc1, htm1L, htc1L, hml, Nat.zero_le _, rfl, rfl,
                        fun _ hu => by simp at hu⟩
                · rcases hj_inv with ⟨tm2, tc2, htm2L, htc2L, hml2, hjle, htmpref2, htcpref2,
                      hcopyB⟩
                  clear hml
                  sym =>
                    fstep
                    fstep
                    · ftactic =>
                        clear hComb hwf hideal hQ hcopyA hptrs hhL hpL htmpML htmpCL hixL hix2L hu64
                          hsp2 hspLe httopLe hspEq hidxAB hidxAL hidxAI habEq halEq haiEq hbbEq
                          hblEq hbiEq httEq habnd hieq ih
                      fsteps_nogrp
                      · tactic =>
                          have : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                          omega
                      · tactic =>
                          rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ _
                          have hjlt : j.toNat < blen.toNat := by omega
                          have hnegNe : neg_b ≠ 0#64 := hc
                          have hsrcC := bv64_addsub_srcC htcL htc2L hu58 hfit0 hbbnd hjlt
                            htcpref1 htcpref2
                          have hst := bv64_addsub_loop2_step htmL htcL htm2L htc2L hu58 hfit0 hbbnd
                            hjlt htmpref1 htmpref2 htcpref2 hcopyB
                            (cv := 0#64 - tcoef.getD (bbase.toNat + j.toNat) 0#64)
                            (by simp [hnegNe]) hpk1 (hpk2.trans (by rw [hsrcC]))
                          exact ⟨pk1, pk2, hst.1, hst.2.1, by framecalc, hst.2.2.1,
                            hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
                      · tactic =>
                          have : (j + 1).toNat = j.toNat + 1 := bv64_add1_toNat j (by omega)
                          omega
                      · tactic =>
                          rename_i _ pk1 hpk1 _ _ m2 pk2 hpk2 _ _
                          have hjlt : j.toNat < blen.toNat := by omega
                          have hnegEq : neg_b = 0#64 := hc
                          have hsrcC := bv64_addsub_srcC htcL htc2L hu58 hfit0 hbbnd hjlt
                            htcpref1 htcpref2
                          have hst := bv64_addsub_loop2_step htmL htcL htm2L htc2L hu58 hfit0 hbbnd
                            hjlt htmpref1 htmpref2 htcpref2 hcopyB
                            (cv := tcoef.getD (bbase.toNat + j.toNat) 0#64)
                            (by simp [hnegEq]) hpk1 (hpk2.trans (by rw [hsrcC]))
                          exact ⟨pk1, pk2, hst.1, hst.2.1, by framecalc, hst.2.2.1,
                            hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
                    · fsteps_nogrp
                      ftactic =>
                        have hjeq : j.toNat = blen.toNat := by omega
                        rw [hjeq] at hcopyB
                        have hwm2 : (Bv64WorkMem work unit.toNat hdr pool tm2 tc2 tmpMon tmpCoef
                            ix ix2 ⋆ R) ml2 :=
                          bv64WorkMem_of_ptrs hptrs hhL hpL htm2L htc2L htmpML htmpCL hixL hix2L
                            hu64 hu58 hml2
                        obtain ⟨htm2p, htc2p, hmonV2⟩ := bv64_addsub_pre_combine htm1L htm2L hu58
                          hwf httEq hfit0 habnd hbbnd htmpref1 htcpref1 htmpref2 htcpref2 hcopyA
                          hcopyB
                        have hmtopLe : (hdr.getD 0 0#64).toNat ≤ pool.length := by
                          rw [hpL]; exact hwf.2.1
                        have habFit : ttop.toNat + (alen + blen).toNat ≤ unit.toNat := by
                          rw [bv64_add_toNat alen blen (by omega)]; omega
                      fcall hComb using hwm2
                      rename_i k hdr' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' mem3 hhdr'Eq hkLe
                        htmpref3 htcpref3 hmonV3 hcombDen
                      ftactic =>
                        obtain ⟨hh'L, _, htm'L, htc'L, htmpM'L, htmpC'L, hix'L, hix2'L, _, _,
                            hsep3⟩ := bv64WorkMem_to_ptrs hptrs hm
                        clear hml2 hwm2 hm
                      fsteps_nogrp
                      tactic =>
                        rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _
                          m4 pk5 hpk5 _ _
                        have hpk5' : pk5 = ((((hdr'.set 1 (ttop + k)).set 2
                            (hdr.getD 2 0#64 - 1#64)).set
                            (64 + ((hdr.getD 2 0#64).toNat - 2)) ttop).set
                            (128 + ((hdr.getD 2 0#64).toNat - 2)) k).set
                            (192 + ((hdr.getD 2 0#64).toNat - 2)) (aid &&& bid) := by
                          rw [hpk5, hpk4, hpk3, hpk2, hpk1, hidxAB, hidxAL, hidxAI, hspEq]
                        have hwm4 : (Bv64WorkMem work unit.toNat pk5 pool tmon' tcoef' tmpMon'
                            tmpCoef' ix' ix2' ⋆ R) m4 :=
                          bv64WorkMem_of_ptrs hptrs (by rw [hpk5']; simp [hh'L]) hpL htm'L htc'L
                            htmpM'L htmpC'L hix'L hix2'L hu64 hu58 (by framecalc)
                        have hpost := bv64_op_addsub_post hh'L hpL htmL htm1L htm2L htm'L htcL
                          htc1L htc2L htc'L hwf hideal hsp2 habEq halEq haiEq hbbEq hblEq hbiEq
                          httEq hfit0 hu58 hhdr'Eq hkLe (htmpref3.trans htm2p)
                          (htcpref3.trans htc2p) htmpref2 htcpref2 hcopyA hcopyB hmonV3 hcombDen
                        rw [← hpk5'] at hpost
                        exact hQ 1#64 pk5 tmon' tcoef' tmpMon' tmpCoef' ix' ix2' m4 hwm4
                          fun _ => ⟨hsp2, hpost⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
