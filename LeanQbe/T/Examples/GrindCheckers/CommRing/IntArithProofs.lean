/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntProg
public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64Proofs
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_copy
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_zero
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp_fixed
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_sub
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CommRing.IntArithProofs`: Profile B Workspace & Tagged/BigNum Arithmetic WP

Proves (`<= std3`, `0` sorry):
* `IntWorkMem` pointer abbrevs, targeted split/rejoin lemmas (`intWorkMem_split_hdr`,
  `intWorkMem_split_bnPack`, `intWorkMem_split_bnOps`), and `IntExtends` preservation lemmas.
* `crp_bn_pack_wp`, `crp_bn_unpack_wp`, `crp_int_neg_wp`, `crp_int_add_wp`, `crp_int_mul_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Ref LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 1. Profile B Workspace Pointers & Targeted Split/Rejoin Lemmas -/

public abbrev intPtrPool (work : BitVec 64) : BitVec 64 := work + 2048 * 8
public abbrev intPtrTmon (work unit : BitVec 64) : BitVec 64 :=
  intPtrPool work + 3 * unit * 8
public abbrev intPtrTcoef (work unit : BitVec 64) : BitVec 64 :=
  intPtrTmon work unit + unit * 8
public abbrev intPtrTmpMon (work unit : BitVec 64) : BitVec 64 :=
  intPtrTcoef work unit + unit * 8
public abbrev intPtrTmpCoef (work unit : BitVec 64) : BitVec 64 :=
  intPtrTmpMon work unit + unit * 8
public abbrev intPtrIx (work unit : BitVec 64) : BitVec 64 :=
  intPtrTmpCoef work unit + unit * 8
public abbrev intPtrIx2 (work unit : BitVec 64) : BitVec 64 :=
  intPtrIx work unit + unit * 8
public abbrev intPtrBnPool (work unit : BitVec 64) : BitVec 64 :=
  work + 16384#64 + 9#64 * unit * 8#64
public abbrev intPtrBnA (work unit : BitVec 64) : BitVec 64 :=
  work + 16384#64 + 13#64 * unit * 8#64
public abbrev intPtrBnB (work unit : BitVec 64) : BitVec 64 :=
  work + 16384#64 + 14#64 * unit * 8#64
public abbrev intPtrBnOut (work unit : BitVec 64) : BitVec 64 :=
  work + 16384#64 + 15#64 * unit * 8#64

public theorem intPtrPool_eq (work : BitVec 64) :
    intPtrPool work = work + BitVec.ofNat 64 (8 * 2048) := by bv_omega

public theorem intPtrTmon_eq (work unit : BitVec 64) :
    intPtrTmon work unit = work + BitVec.ofNat 64 (8 * (2048 + 3 * unit.toNat)) := by bv_omega

public theorem intPtrTcoef_eq (work unit : BitVec 64) :
    intPtrTcoef work unit = work + BitVec.ofNat 64 (8 * (2048 + 4 * unit.toNat)) := by bv_omega

public theorem intPtrTmpMon_eq (work unit : BitVec 64) :
    intPtrTmpMon work unit = work + BitVec.ofNat 64 (8 * (2048 + 5 * unit.toNat)) := by bv_omega

public theorem intPtrTmpCoef_eq (work unit : BitVec 64) :
    intPtrTmpCoef work unit = work + BitVec.ofNat 64 (8 * (2048 + 6 * unit.toNat)) := by bv_omega

public theorem intPtrIx_eq (work unit : BitVec 64) :
    intPtrIx work unit = work + BitVec.ofNat 64 (8 * (2048 + 7 * unit.toNat)) := by bv_omega

public theorem intPtrIx_from_tcoef (work unit : BitVec 64) :
    intPtrTcoef work unit + 3 * unit * 8 = intPtrIx work unit := by bv_omega

public theorem intPtrIx2_eq (work unit : BitVec 64) :
    intPtrIx2 work unit = work + BitVec.ofNat 64 (8 * (2048 + 8 * unit.toNat)) := by bv_omega

public theorem intPtrBnPool_eq (work unit : BitVec 64) :
    intPtrBnPool work unit = work + BitVec.ofNat 64 (8 * (2048 + 9 * unit.toNat)) := by bv_omega

public theorem intPtrBnA_eq (work unit : BitVec 64) :
    intPtrBnA work unit = work + BitVec.ofNat 64 (8 * (2048 + 13 * unit.toNat)) := by bv_omega

public theorem intPtrBnB_eq (work unit : BitVec 64) :
    intPtrBnB work unit = work + BitVec.ofNat 64 (8 * (2048 + 14 * unit.toNat)) := by bv_omega

public theorem intPtrBnOut_eq (work unit : BitVec 64) :
    intPtrBnOut work unit = work + BitVec.ofNat 64 (8 * (2048 + 15 * unit.toNat)) := by bv_omega

public theorem intWorkMem_to_sep {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 3 * unit.toNat ∧
    tmon.length = unit.toNat ∧ tcoef.length = unit.toNat ∧
    tmpMon.length = unit.toNat ∧ tmpCoef.length = unit.toNat ∧
    ix.length = unit.toNat ∧ ix2.length = unit.toNat ∧
    bnPool.length = 4 * unit.toNat ∧
    bnA.length = unit.toNat ∧ bnB.length = unit.toNat ∧ bnOut.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    (array64 work hdr ⋆
     array64 (intPtrPool work) pool ⋆
     array64 (intPtrTmon work unit) tmon ⋆
     array64 (intPtrTcoef work unit) tcoef ⋆
     array64 (intPtrTmpMon work unit) tmpMon ⋆
     array64 (intPtrTmpCoef work unit) tmpCoef ⋆
     array64 (intPtrIx work unit) ix ⋆
     array64 (intPtrIx2 work unit) ix2 ⋆
     array64 (intPtrBnPool work unit) bnPool ⋆
     array64 (intPtrBnA work unit) bnA ⋆
     array64 (intPtrBnB work unit) bnB ⋆
     array64 (intPtrBnOut work unit) bnOut ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hd, hu, hwm, hR⟩
  rcases hwm with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsep⟩
  rw [← intPtrPool_eq work, ← intPtrTmon_eq work unit, ← intPtrTcoef_eq work unit,
    ← intPtrTmpMon_eq work unit, ← intPtrTmpCoef_eq work unit, ← intPtrIx_eq work unit,
    ← intPtrIx2_eq work unit, ← intPtrBnPool_eq work unit, ← intPtrBnA_eq work unit,
    ← intPtrBnB_eq work unit, ← intPtrBnOut_eq work unit] at hsep
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_⟩
  exact sep_iff.mpr ⟨m1, m2, hd, hu, hsep, hR⟩

public theorem intWorkMem_of_sep {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : hdr.length = 2048) (h2 : pool.length = 3 * unit.toNat)
    (h3 : tmon.length = unit.toNat) (h4 : tcoef.length = unit.toNat)
    (h5 : tmpMon.length = unit.toNat) (h6 : tmpCoef.length = unit.toNat)
    (h7 : ix.length = unit.toNat) (h8 : ix2.length = unit.toNat)
    (h9 : bnPool.length = 4 * unit.toNat)
    (h10 : bnA.length = unit.toNat) (h11 : bnB.length = unit.toNat)
    (h12 : bnOut.length = unit.toNat)
    (h13 : 64 ≤ unit.toNat) (h14 : 2048 + 16 * unit.toNat < 2 ^ 58)
    (hm : (array64 work hdr ⋆
     array64 (intPtrPool work) pool ⋆
     array64 (intPtrTmon work unit) tmon ⋆
     array64 (intPtrTcoef work unit) tcoef ⋆
     array64 (intPtrTmpMon work unit) tmpMon ⋆
     array64 (intPtrTmpCoef work unit) tmpCoef ⋆
     array64 (intPtrIx work unit) ix ⋆
     array64 (intPtrIx2 work unit) ix2 ⋆
     array64 (intPtrBnPool work unit) bnPool ⋆
     array64 (intPtrBnA work unit) bnA ⋆
     array64 (intPtrBnB work unit) bnB ⋆
     array64 (intPtrBnOut work unit) bnOut ⋆ R) m) :
    (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hd, hu, hsep, hR⟩
  rw [intPtrPool_eq work, intPtrTmon_eq work unit, intPtrTcoef_eq work unit,
    intPtrTmpMon_eq work unit, intPtrTmpCoef_eq work unit, intPtrIx_eq work unit,
    intPtrIx2_eq work unit, intPtrBnPool_eq work unit, intPtrBnA_eq work unit,
    intPtrBnB_eq work unit, intPtrBnOut_eq work unit] at hsep
  exact sep_iff.mpr ⟨m1, m2, hd, hu,
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsep⟩, hR⟩

/-- Targeted split exposing ONLY `hdr` (`2` conjuncts) from `IntWorkMem`. -/
public theorem intWorkMem_split_hdr {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 3 * unit.toNat ∧ tmon.length = unit.toNat ∧
    tcoef.length = unit.toNat ∧ bnPool.length = 4 * unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop, (array64 work hdr ⋆ Rrest) m ∧
      ∀ hdr' m', hdr'.length = 2048 → (array64 work hdr' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2
          bnPool bnA bnB bnOut ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsep⟩ :=
    intWorkMem_to_sep hm
  let tailP : Mem 64 → Prop :=
    array64 (intPtrPool work) pool ⋆ array64 (intPtrTmon work unit) tmon ⋆
    array64 (intPtrTcoef work unit) tcoef ⋆ array64 (intPtrTmpMon work unit) tmpMon ⋆
    array64 (intPtrTmpCoef work unit) tmpCoef ⋆ array64 (intPtrIx work unit) ix ⋆
    array64 (intPtrIx2 work unit) ix2 ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
    array64 (intPtrBnA work unit) bnA ⋆ array64 (intPtrBnB work unit) bnB ⋆
    array64 (intPtrBnOut work unit) bnOut ⋆ R
  refine ⟨h1, h2, h3, h4, h9, h13, h14, tailP, ?_, fun hdr' m' hh' hm' => ?_⟩
  · simp only [tailP, sep_assoc] at hsep ⊢; exact hsep
  · refine intWorkMem_of_sep hh' h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ?_
    simp only [tailP, sep_assoc] at hm' ⊢; exact hm'

/-- Targeted split exposing ONLY `hdr`, `bnPool`, `bnOut` (`4` conjuncts) for `crp_bn_pack` /
  `crp_int_neg`. -/
public theorem intWorkMem_split_bnPack {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ bnPool.length = 4 * unit.toNat ∧ bnOut.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
       array64 (intPtrBnOut work unit) bnOut ⋆ Rrest) m ∧
      ∀ hdr' bnPool' bnOut' m',
        hdr'.length = 2048 → bnPool'.length = 4 * unit.toNat → bnOut'.length = unit.toNat →
        (array64 work hdr' ⋆ array64 (intPtrBnPool work unit) bnPool' ⋆
         array64 (intPtrBnOut work unit) bnOut' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2
          bnPool' bnA bnB bnOut' ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsep⟩ :=
    intWorkMem_to_sep hm
  let midP : Mem 64 → Prop :=
    array64 (intPtrPool work) pool ⋆ array64 (intPtrTmon work unit) tmon ⋆
    array64 (intPtrTcoef work unit) tcoef ⋆ array64 (intPtrTmpMon work unit) tmpMon ⋆
    array64 (intPtrTmpCoef work unit) tmpCoef ⋆ array64 (intPtrIx work unit) ix ⋆
    array64 (intPtrIx2 work unit) ix2
  let abP : Mem 64 → Prop :=
    array64 (intPtrBnA work unit) bnA ⋆ array64 (intPtrBnB work unit) bnB
  let restP : Mem 64 → Prop := midP ⋆ abP ⋆ R
  have h0 : (array64 work hdr ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
      array64 (intPtrBnOut work unit) bnOut ⋆ restP) m := by
    have ha : (array64 work hdr ⋆ midP ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
        abP ⋆ array64 (intPtrBnOut work unit) bnOut ⋆ R) m := by
      simp only [midP, abP, sep_assoc] at hsep ⊢; exact hsep
    dsimp only [restP]; framecalc using ha
  refine ⟨h1, h9, h12, h13, h14, restP, h0, fun hdr' bnPool' bnOut' m' hh' hbp' hbo' hm' => ?_⟩
  have ha' : (array64 work hdr' ⋆ midP ⋆ array64 (intPtrBnPool work unit) bnPool' ⋆
      abP ⋆ array64 (intPtrBnOut work unit) bnOut' ⋆ R) m' := by
    dsimp only [restP] at hm'; framecalc using hm'
  refine intWorkMem_of_sep hh' h2 h3 h4 h5 h6 h7 h8 hbp' h10 h11 hbo' h13 h14 ?_
  simp only [midP, abP, sep_assoc] at ha' ⊢; exact ha'

/-- Targeted split exposing `hdr`, `bnPool`, `bnA`, `bnB`, `bnOut` (`6` conjuncts) for
  `crp_int_add`/`mul`. -/
public theorem intWorkMem_split_bnOps {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2
      bnPool bnA bnB bnOut ⋆ R) m) :
    hdr.length = 2048 ∧ bnPool.length = 4 * unit.toNat ∧
    bnA.length = unit.toNat ∧ bnB.length = unit.toNat ∧ bnOut.length = unit.toNat ∧
    64 ≤ unit.toNat ∧ 2048 + 16 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
       array64 (intPtrBnA work unit) bnA ⋆ array64 (intPtrBnB work unit) bnB ⋆
       array64 (intPtrBnOut work unit) bnOut ⋆ Rrest) m ∧
      ∀ hdr' bnPool' bnA' bnB' bnOut' m',
        hdr'.length = 2048 → bnPool'.length = 4 * unit.toNat →
        bnA'.length = unit.toNat → bnB'.length = unit.toNat → bnOut'.length = unit.toNat →
        (array64 work hdr' ⋆ array64 (intPtrBnPool work unit) bnPool' ⋆
         array64 (intPtrBnA work unit) bnA' ⋆ array64 (intPtrBnB work unit) bnB' ⋆
         array64 (intPtrBnOut work unit) bnOut' ⋆ Rrest) m' →
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2
          bnPool' bnA' bnB' bnOut' ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hsep⟩ :=
    intWorkMem_to_sep hm
  let midP : Mem 64 → Prop :=
    array64 (intPtrPool work) pool ⋆ array64 (intPtrTmon work unit) tmon ⋆
    array64 (intPtrTcoef work unit) tcoef ⋆ array64 (intPtrTmpMon work unit) tmpMon ⋆
    array64 (intPtrTmpCoef work unit) tmpCoef ⋆ array64 (intPtrIx work unit) ix ⋆
    array64 (intPtrIx2 work unit) ix2
  let restP : Mem 64 → Prop := midP ⋆ R
  have h0 : (array64 work hdr ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
      array64 (intPtrBnA work unit) bnA ⋆ array64 (intPtrBnB work unit) bnB ⋆
      array64 (intPtrBnOut work unit) bnOut ⋆ restP) m := by
    have ha : (array64 work hdr ⋆ midP ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
        array64 (intPtrBnA work unit) bnA ⋆ array64 (intPtrBnB work unit) bnB ⋆
        array64 (intPtrBnOut work unit) bnOut ⋆ R) m := by
      simp only [midP, sep_assoc] at hsep ⊢; exact hsep
    dsimp only [restP]; framecalc using ha
  refine ⟨h1, h9, h10, h11, h12, h13, h14, restP, h0,
    fun hdr' bnPool' bnA' bnB' bnOut' m' hh' hbp' hba' hbb' hbo' hm' => ?_⟩
  have ha' : (array64 work hdr' ⋆ midP ⋆ array64 (intPtrBnPool work unit) bnPool' ⋆
      array64 (intPtrBnA work unit) bnA' ⋆ array64 (intPtrBnB work unit) bnB' ⋆
      array64 (intPtrBnOut work unit) bnOut' ⋆ R) m' := by
    dsimp only [restP] at hm'; framecalc using hm'
  refine intWorkMem_of_sep hh' h2 h3 h4 h5 h6 h7 h8 hbp' hba' hbb' hbo' h13 h14 ?_
  simp only [midP, sep_assoc] at ha' ⊢; exact ha'

/-! ## 2. `IntExtends` & `hdr` Cell-8/9 Split Helpers -/

public theorem intExtends_refl (hdr pool tmon tcoef bnPool : List (BitVec 64)) :
    IntExtends hdr pool tmon tcoef bnPool hdr pool tmon tcoef bnPool :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
   fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

public theorem intExtends_trans
    {h0 p0 tm0 tc0 bp0 h1 p1 tm1 tc1 bp1 h2 p2 tm2 tc2 bp2 : List (BitVec 64)}
    (e1 : IntExtends h0 p0 tm0 tc0 bp0 h1 p1 tm1 tc1 bp1)
    (e2 : IntExtends h1 p1 tm1 tc1 bp1 h2 p2 tm2 tc2 bp2) :
    IntExtends h0 p0 tm0 tc0 bp0 h2 p2 tm2 tc2 bp2 := by
  have htake : ∀ {xs ys zs : List (BitVec 64)} {a b : Nat},
      a ≤ b → ys.take a = xs.take a → zs.take b = ys.take b → zs.take a = xs.take a :=
    fun {xs ys zs a b} hab h1 h2 => by
      have := congrArg (List.take a) h2
      rw [List.take_take, List.take_take, Nat.min_eq_left hab] at this
      exact this.trans h1
  refine ⟨Nat.le_trans e1.1 e2.1, Nat.le_trans e1.2.1 e2.2.1, Nat.le_trans e1.2.2.1 e2.2.2.1,
    htake e1.1 e1.2.2.2.1 e2.2.2.2.1,
    htake e1.2.1 e1.2.2.2.2.1 e2.2.2.2.2.1,
    htake e1.2.1 e1.2.2.2.2.2.1 e2.2.2.2.2.2.1,
    htake e1.2.2.1 e1.2.2.2.2.2.2.1 e2.2.2.2.2.2.2.1,
    e2.2.2.2.2.2.2.2.1.trans e1.2.2.2.2.2.2.2.1,
    Nat.le_trans e1.2.2.2.2.2.2.2.2.1 e2.2.2.2.2.2.2.2.2.1,
    fun h hh => by
      have h1 := e1.2.2.2.2.2.2.2.2.2.1 h hh
      have h2 := e2.2.2.2.2.2.2.2.2.2.1 h (by rw [e1.2.2.2.2.2.2.2.1]; exact hh)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩,
    fun t ht => by
      have h1 := e1.2.2.2.2.2.2.2.2.2.2 t ht
      have h2 := e2.2.2.2.2.2.2.2.2.2.2 t (Nat.lt_of_lt_of_le ht e1.2.2.2.2.2.2.2.2.1)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩⟩

public theorem intExtends_polyDenB {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' : List (BitVec 64)}
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (_hpLen : pool.length = 3 * unit) (hpLen' : pool'.length = 3 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (_hbpLen : bnPool.length = 4 * unit) (hbpLen' : bnPool'.length = 4 * unit)
    (hext : IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool')
    (hwf' : IntStateWf unit hdr' pool' tmon' tcoef' bnPool')
    {base len : Nat} (hbd : base + len ≤ (hdr.getD 1 0#64).toNat)
    {α : Type} [CommRing α] (ctx : Context α) :
    polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' base len) =
      polyDenB ctx pool bnPool (polySlice tmon tcoef base len) := by
  have hslice : polySlice tmon' tcoef' base len = polySlice tmon tcoef base len :=
    polySlice_prefix hext.2.2.2.2.1 hext.2.2.2.2.2.1 hbd (by have := hwf.2.2.2.2.2.1; omega)
      (by have := hwf.2.2.2.2.2.1; omega) (by have := hwf.2.2.2.2.2.1; omega)
      (by have := hwf.2.2.2.2.2.1; omega)
  rw [hslice]
  have hv : TermsValidB pool (hdr.getD 0 0#64).toNat bnPool (hdr.getD 7 0#64).toNat
      (polySlice tmon tcoef base len) := by
    intro t ht
    rw [List.mem_iff_getElem] at ht
    rcases ht with ⟨i, hi, rfl⟩
    have hlen : (polySlice tmon tcoef base len).length = len :=
      polySlice_length _ _ _ _ (by have := hwf.2.2.2.2.2.1; omega)
        (by have := hwf.2.2.2.2.2.1; omega)
    rw [polySlice_getElem _ _ _ _ i (by omega) (by have := hwf.2.2.2.2.2.1; omega)
      (by have := hwf.2.2.2.2.2.1; omega)]
    rw [bv64_getElem_getD0 tmon (by have := hwf.2.2.2.2.2.1; omega) rfl,
      bv64_getElem_getD0 tcoef (by have := hwf.2.2.2.2.2.1; omega) rfl]
    exact hwf.2.2.2.2.2.2.2.2.2.1 (base + i) (by omega)
  exact (polyDenB_prefix ctx hext.2.2.2.1 hext.1 (by have := hwf'.2.1; omega)
    hext.2.2.2.2.2.2.1 hext.2.2.1 (by have := hwf'.2.2.2.2.1; omega) hv).2

public theorem intExtends_hypDen {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' : List (BitVec 64)}
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hpLen : pool.length = 3 * unit) (hpLen' : pool'.length = 3 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hbpLen : bnPool.length = 4 * unit) (hbpLen' : bnPool'.length = 4 * unit)
    (hext : IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool')
    (hwf' : IntStateWf unit hdr' pool' tmon' tcoef' bnPool')
    {h : Nat} (hh : h < (hdr.getD 3 0#64).toNat) {α : Type} [CommRing α] (ctx : Context α) :
    intHypDen ctx hdr' pool' tmon' tcoef' bnPool' h =
      intHypDen ctx hdr pool tmon tcoef bnPool h := by
  obtain ⟨hb, hl⟩ := hext.2.2.2.2.2.2.2.2.2.1 h hh
  have hbd := hwf.2.2.2.2.2.2.2.2.2.2.2.1 h hh
  unfold intHypDen; rw [hb, hl]
  exact intExtends_polyDenB hwf hpLen hpLen' htmLen htmLen' htcLen htcLen' hbpLen hbpLen'
    hext hwf' hbd ctx

public theorem intExtends_stepDen {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' : List (BitVec 64)}
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hpLen : pool.length = 3 * unit) (hpLen' : pool'.length = 3 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hbpLen : bnPool.length = 4 * unit) (hbpLen' : bnPool'.length = 4 * unit)
    (hext : IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool')
    (hwf' : IntStateWf unit hdr' pool' tmon' tcoef' bnPool')
    {t : Nat} (ht : t < (hdr.getD 4 0#64).toNat) {α : Type} [CommRing α] (ctx : Context α) :
    intStepDen ctx hdr' pool' tmon' tcoef' bnPool' t =
      intStepDen ctx hdr pool tmon tcoef bnPool t := by
  obtain ⟨hb, hl⟩ := hext.2.2.2.2.2.2.2.2.2.2 t ht
  have hbd := hwf.2.2.2.2.2.2.2.2.2.2.2.2 t ht
  unfold intStepDen; rw [hb, hl]
  exact intExtends_polyDenB hwf hpLen hpLen' htmLen htmLen' htcLen htcLen' hbpLen hbpLen'
    hext hwf' hbd ctx

public theorem intExtends_stkDen {unit : Nat}
    {hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' : List (BitVec 64)}
    (hwf : IntStateWf unit hdr pool tmon tcoef bnPool)
    (hpLen : pool.length = 3 * unit) (hpLen' : pool'.length = 3 * unit)
    (htmLen : tmon.length = unit) (htmLen' : tmon'.length = unit)
    (htcLen : tcoef.length = unit) (htcLen' : tcoef'.length = unit)
    (hbpLen : bnPool.length = 4 * unit) (hbpLen' : bnPool'.length = 4 * unit)
    (hext : IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool')
    (hwf' : IntStateWf unit hdr' pool' tmon' tcoef' bnPool')
    {s : Nat} (hs : s < (hdr.getD 2 0#64).toNat)
    (hb : hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64)
    (hl : hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64)
    {α : Type} [CommRing α] (ctx : Context α) :
    intStkDen ctx hdr' pool' tmon' tcoef' bnPool' s =
      intStkDen ctx hdr pool tmon tcoef bnPool s := by
  have hbd := (hwf.2.2.2.2.2.2.2.2.2.2.1 s hs).1
  unfold intStkDen; rw [hb, hl]
  exact intExtends_polyDenB hwf hpLen hpLen' htmLen htmLen' htcLen htcLen' hbpLen hbpLen'
    hext hwf' hbd ctx

/-- Split `array64 work hdr` (`hdr.length = 2048`) to expose `cell64 (work + 64) hdr[8]` and
`cell64 (work + 72) hdr[9]` cleanly without absorbing the outer frame `R`. -/
private theorem hdr_split_cell89 {work : BitVec 64} {hdr : List (BitVec 64)}
    (hhL : hdr.length = 2048) :
    ∃ Rhdr : Mem 64 → Prop,
      array64 work hdr =
        (cell64 (work + 64#64) (hdr.getD 8 0#64) ⋆ cell64 (work + 72#64) (hdr.getD 9 0#64) ⋆
          Rhdr) ∧
      ∀ s8 s9,
        (cell64 (work + 64#64) s8 ⋆ cell64 (work + 72#64) s9 ⋆ Rhdr) =
          array64 work ((hdr.set 8 s8).set 9 s9) := by
  have h0 := array64_split work hdr 8 (by omega) (by omega)
  have h1 := array64_split (work + BitVec.ofNat 64 (8 * 8)) (hdr.drop 8) 1
    (by simp [hhL]) (by simp [hhL])
  have h2 := array64_split (work + BitVec.ofNat 64 (8 * 8) + BitVec.ofNat 64 (8 * 1))
    ((hdr.drop 8).drop 1) 1 (by simp [hhL]) (by simp [hhL])
  have ha8 : work + BitVec.ofNat 64 (8 * 8) = work + 64#64 := rfl
  have ha9 : work + BitVec.ofNat 64 (8 * 8) + BitVec.ofNat 64 (8 * 1) = work + 72#64 := by
    bv_omega
  have ha10 : work + BitVec.ofNat 64 (8 * 8) + BitVec.ofNat 64 (8 * 1) +
      BitVec.ofNat 64 (8 * 1) = work + 80#64 := by bv_omega
  have ht8 : (hdr.drop 8).take 1 = [hdr.getD 8 0#64] := by
    apply List.ext_getElem (by simp [hhL]); intro j hj _
    have hj0 : j = 0 := by simp [hhL] at hj; omega
    subst hj0; simp [bv64_getElem_getD0 hdr (by omega : 8 < hdr.length) rfl]
  have ht9 : ((hdr.drop 8).drop 1).take 1 = [hdr.getD 9 0#64] := by
    apply List.ext_getElem (by simp [hhL]); intro j hj _
    have hj0 : j = 0 := by simp [hhL] at hj; omega
    subst hj0; simp [bv64_getElem_getD0 hdr (by omega : 9 < hdr.length) rfl]
  have hd10 : ((hdr.drop 8).drop 1).drop 1 = hdr.drop 10 := by simp [List.drop_drop]
  have hcell : ∀ p v, array64 p [v] = cell64 p v := fun p v => by
    funext m'; simp [array64, sep_emp]
  let Rhdr : Mem 64 → Prop := array64 work (hdr.take 8) ⋆ array64 (work + 80#64) (hdr.drop 10)
  refine ⟨Rhdr, ?_, fun s8 s9 => ?_⟩
  · funext m'; apply propext; rw [h0, h1, h2, ha10, ha9, ha8, ht8, ht9, hd10, hcell, hcell]
    dsimp only [Rhdr]; constructor <;> intro h <;> framecalc using h
  · let hdr' := (hdr.set 8 s8).set 9 s9
    have hh'L : hdr'.length = 2048 := by simp [hdr', hhL]
    have h0' := array64_split work hdr' 8 (by omega) (by omega)
    have h1' := array64_split (work + BitVec.ofNat 64 (8 * 8)) (hdr'.drop 8) 1
      (by simp [hh'L]) (by simp [hh'L])
    have h2' := array64_split (work + BitVec.ofNat 64 (8 * 8) + BitVec.ofNat 64 (8 * 1))
      ((hdr'.drop 8).drop 1) 1 (by simp [hh'L]) (by simp [hh'L])
    have htk : hdr'.take 8 = hdr.take 8 := by
      dsimp only [hdr']
      rw [bv64_take_set_ge _ 8 9 s9 (by omega), bv64_take_set_ge _ 8 8 s8 (by omega)]
    have h8' : (hdr'.drop 8).take 1 = [s8] := by
      apply List.ext_getElem (by simp [hh'L]); intro j hj _
      have hj0 : j = 0 := by simp [hh'L] at hj; omega
      subst hj0
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_singleton]
      rw [bv64_getElem_getD0 hdr' (by omega) rfl]
      dsimp only [hdr']
      rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
    have h9' : ((hdr'.drop 8).drop 1).take 1 = [s9] := by
      apply List.ext_getElem (by simp [hh'L]); intro j hj _
      have hj0 : j = 0 := by simp [hh'L] at hj; omega
      subst hj0
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_singleton]
      rw [bv64_getElem_getD0 hdr' (by omega) rfl]
      dsimp only [hdr']
      rw [bv64_getD_set_self _ _ _ (by simp [hhL])]
    have hdp : ((hdr'.drop 8).drop 1).drop 1 = hdr.drop 10 := by
      rw [List.drop_drop, List.drop_drop]
      apply List.ext_getElem (by simp [hh'L, hhL]); intro j hj _
      simp only [List.getElem_drop, hdr']
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    funext m'; apply propext
    show (cell64 (work + 64#64) s8 ⋆ cell64 (work + 72#64) s9 ⋆ Rhdr) m' ↔ array64 work hdr' m'
    rw [h0', h1', h2', ha10, ha9, ha8, htk, h8', h9', hdp, hcell, hcell]
    dsimp only [Rhdr]; constructor <;> intro h <;> framecalc using h

/-! ## 3. Pure BitVec / Tagged-`i63` / BigNum Arithmetic Lemmas -/

private theorem bv64_toInt_small_range (c : BitVec 64) :
    -(2 ^ 62 : Int) ≤ (c.sshiftRight 1).toInt ∧ (c.sshiftRight 1).toInt < (2 ^ 62 : Int) := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hlo := c.le_toInt
  have hhi := c.toInt_lt
  change -(2 ^ 63 : Int) ≤ c.toInt at hlo
  change c.toInt < (2 ^ 63 : Int) at hhi
  omega

private theorem bv64_ofInt_eq_u64_of_nonneg (v : BitVec 64) (hv : v.toNat < 2 ^ 62) :
    BitVec.ofInt 64 (v.toNat : Int) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have hmod : (v.toNat : Int) % ((2 ^ 64 : Nat) : Int) = (v.toNat : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]; omega

private theorem bv64_ofInt_neg_eq_zero_sub (v : BitVec 64) (hv : v.toNat ≤ 2 ^ 62) :
    BitVec.ofInt 64 (-(v.toNat : Int)) = 0#64 - v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_sub]
  by_cases hv0 : v.toNat = 0
  · rw [hv0]; decide
  · have hmod : (-(v.toNat : Int)) % ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) - (v.toNat : Int) := by
      have h264 : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
      rw [h264]
      have h1 : -(v.toNat : Int) = (2 ^ 64 - v.toNat : Int) + (-1 : Int) * (2 ^ 64 : Int) :=
          by omega
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod, show (0#64 : BitVec 64).toNat = 0 from rfl]; omega

private theorem bv64_neg_toInt_eq (x : BitVec 64) (hlo : -(2 ^ 62 : Int) < x.toInt)
    (hhi : x.toInt < (2 ^ 62 : Int)) :
    BitVec.ofInt 64 (-x.toInt) = 0#64 - x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega),
    BitVec.toInt_sub, show (0#64 : BitVec 64).toInt = 0 from rfl,
    Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem bv64_add_toInt_eq (x y : BitVec 64)
    (hx1 : -(2 ^ 62 : Int) ≤ x.toInt) (hx2 : x.toInt < (2 ^ 62 : Int))
    (hy1 : -(2 ^ 62 : Int) ≤ y.toInt) (hy2 : y.toInt < (2 ^ 62 : Int)) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_mul_toInt_eq (x y : BitVec 64)
    (hx1 : -(2 ^ 31 : Int) < x.toInt) (hx2 : x.toInt < (2 ^ 31 : Int))
    (hy1 : -(2 ^ 31 : Int) < y.toInt) (hy2 : y.toInt < (2 ^ 31 : Int)) :
    (x * y).toInt = x.toInt * y.toInt ∧
      -(2 ^ 62 : Int) ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt < (2 ^ 62 : Int) := by
  have habs : x.toInt.natAbs < 2 ^ 31 ∧ y.toInt.natAbs < 2 ^ 31 := by omega
  have hprod : x.toInt.natAbs * y.toInt.natAbs < 2 ^ 62 := by
    calc x.toInt.natAbs * y.toInt.natAbs
        < 2 ^ 31 * 2 ^ 31 := Nat.mul_lt_mul_of_lt_of_lt habs.1 habs.2
      _ = 2 ^ 62 := by decide
  have hnat : (x.toInt * y.toInt).natAbs = x.toInt.natAbs * y.toInt.natAbs := Int.natAbs_mul _ _
  have hlo : -(2 ^ 62 : Int) ≤ x.toInt * y.toInt := by omega
  have hhi : x.toInt * y.toInt < (2 ^ 62 : Int) := by omega
  refine ⟨?_, hlo, hhi⟩
  rw [BitVec.toInt_mul, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_ofInt_toInt (x : BitVec 64) : BitVec.ofInt 64 x.toInt = x :=
  BitVec.ofInt_toInt

private theorem bv64_and1_eq_zero_or_one (c : BitVec 64) :
    (c &&& 1#64) = 0#64 ∨ (c &&& 1#64) = 1#64 := by
  have h : (c &&& 1#64).toNat = c.toNat % 2 := by
    rw [BitVec.toNat_and]
    change c.toNat &&& (2 ^ 1 - 1) = c.toNat % 2
    exact Nat.and_two_pow_sub_one_eq_mod c.toNat 1
  by_cases h0 : c.toNat % 2 = 0
  · left; apply BitVec.eq_of_toNat_eq; rw [h, h0]; rfl
  · right; apply BitVec.eq_of_toNat_eq; rw [h]; change c.toNat % 2 = 1; omega

private theorem cmpResult64_spec (x y : Nat) :
    (cmpResult64 x y = 0#64 → x = y) ∧
    (0 < (cmpResult64 x y).toInt → y < x) ∧
    (cmpResult64 x y ≠ 0#64 → ¬(0 < (cmpResult64 x y).toInt) → x < y) := by
  unfold cmpResult64
  by_cases hlt : x < y
  · simp only [hlt, ↓reduceIte]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ _ => trivial⟩
  · by_cases hgt : y < x
    · simp only [hlt, hgt, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun _ => trivial, fun _ h => absurd (by decide) h⟩
    · simp only [hlt, hgt, ↓reduceIte]
      exact ⟨fun _ => by omega, fun h => absurd h (by decide), fun h => absurd rfl h⟩

/-! ## 4. `crp_bn_pack_wp` & `crp_bn_unpack_wp` -/

private theorem bn_pack_alloc_post {bnPool bnOut : List (BitVec 64)}
    {btop sign n : BitVec 64} {nlimbs unit : Nat}
    (hbpL : bnPool.length = 4 * unit) (hboL : bnOut.length = unit)
    (hnl : nlimbs ≤ unit) (hu58 : 2048 + 16 * unit < 2 ^ 58)
    (hsign : sign = 0#64 ∨ sign = 1#64)
    (hnEq : n.toNat = trimLenLoop bnOut nlimbs) (hnPos : 1 ≤ n.toNat)
    (hbtop1 : 1 ≤ btop.toNat) (hfit : btop.toNat + 1 + n.toNat ≤ 4 * unit) :
    let hdrW := (n <<< 1) ||| (sign &&& 1#64)
    let bnPool1 := bnPool.set btop.toNat hdrW
    let bnPool' := bnPool1.take (btop.toNat + 1) ++
      (bnOut.take n.toNat ++ (bnPool1.drop (btop.toNat + 1)).drop n.toNat)
    let r := btop <<< 1
    bnPool'.length = 4 * unit ∧
    bnPool'.take btop.toNat = bnPool.take btop.toNat ∧
    r ≠ 0#64 ∧
    CoefValid bnPool' (btop.toNat + 1 + n.toNat) r ∧
    coefVal bnPool' r =
      if sign = 1#64 then -(limbsVal (bnOut.take nlimbs) : Int)
      else (limbsVal (bnOut.take nlimbs) : Int) := by
  intro hdrW bnPool1 bnPool' r
  have hbp1L : bnPool1.length = 4 * unit := by simp [bnPool1, hbpL]
  have hbp'L : bnPool'.length = 4 * unit := by
    simp only [bnPool', List.length_append, List.length_take, List.length_drop, hbp1L, hboL]
    have := trimLenLoop_le bnOut nlimbs; omega
  have hpref : bnPool'.take btop.toNat = bnPool.take btop.toNat := by
    dsimp only [bnPool']
    rw [List.take_append_of_le_length (by simp [hbp1L]; omega),
      List.take_take, Nat.min_eq_left (by omega)]
    exact bv64_take_set_ge bnPool btop.toNat btop.toNat hdrW (Nat.le_refl _)
  have hrNe0 : r ≠ 0#64 := by
    intro hz
    have h := congrArg BitVec.toNat hz
    simp only [r, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    change btop.toNat * 2 = 0 at h; omega
  have hrEven : (r &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl]
    change r.toNat &&& (2 ^ 1 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    simp only [r, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hrOff : (r >>> 1).toNat = btop.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [r, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hhdrGet : bnPool'.getD btop.toNat 0#64 = hdrW := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
        (by omega : btop.toNat < bnPool'.length),
      Option.getD_some]
    dsimp only [bnPool']
    rw [List.getElem_append_left (by simp [hbp1L]; omega), List.getElem_take]
    exact List.getElem_set_self (by rw [List.length_set, hbpL]; omega)
  have hhdrN : (hdrW >>> 1).toNat = n.toNat := by
    have hnLt : n.toNat < 2 ^ 58 := by have := trimLenLoop_le bnOut nlimbs; omega
    have hn1 : (n <<< 1).toNat = n.toNat * 2 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    have hand0 : ((n <<< 1) &&& (sign &&& 1#64)) = 0#64 := by
      rcases hsign with rfl | rfl
      · simp
      · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
        change (n <<< 1).toNat &&& (2 ^ 1 - 1) = 0
        rw [Nat.and_two_pow_sub_one_eq_mod, hn1]; omega
    have hadd := (BitVec.add_eq_or_of_and_eq_zero (x := n <<< 1) (y := sign &&& 1#64) hand0).symm
    have hhdrNat : hdrW.toNat = n.toNat * 2 + (sign &&& 1#64).toNat := by
      dsimp only [hdrW]; rw [hadd, BitVec.toNat_add, hn1]
      rcases hsign with rfl | rfl
      · rw [show (0#64 &&& 1#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)]
      · rw [show (1#64 &&& 1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hhdrNat]
    rcases hsign with rfl | rfl
    · rw [show (0#64 &&& 1#64 : BitVec 64).toNat = 0 from rfl]; omega
    · rw [show (1#64 &&& 1#64 : BitVec 64).toNat = 1 from rfl]; omega
  have hhdrS : (hdrW &&& 1#64) = sign := by
    apply BitVec.eq_of_getLsbD_eq; intro j
    dsimp only [hdrW]; simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases j with
    | zero =>
      rcases hsign with rfl | rfl <;> simp
    | succ k =>
      rcases hsign with rfl | rfl <;> simp
  have hlimbsEq : (bnPool'.drop (btop.toNat + 1)).take n.toNat = bnOut.take n.toNat := by
    dsimp only [bnPool']
    have htkL : (bnPool1.take (btop.toNat + 1)).length = btop.toNat + 1 := by
      rw [List.length_take, hbp1L]; omega
    rw [List.drop_left' htkL, List.take_left' (by
        rw [List.length_take, hboL];
        have := trimLenLoop_le bnOut nlimbs; omega)]
  have htopNz : bnPool'.getD (btop.toNat + n.toNat) 0#64 ≠ 0#64 := by
    have hnz := trimLenLoop_nonzero bnOut nlimbs (by omega)
    rw [← hnEq] at hnz
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : btop.toNat + n.toNat < bnPool'.length), Option.getD_some]
    have hget : bnPool'[btop.toNat + n.toNat]'(by omega) =
        ((bnPool'.drop (btop.toNat + 1)).take n.toNat)[n.toNat - 1]'(by
            rw [hlimbsEq,
            List.length_take, hboL]; have := trimLenLoop_le bnOut nlimbs; omega) := by
      simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
    rw [hget]
    simp only [hlimbsEq, List.getElem_take]
    have hltOut : n.toNat - 1 < bnOut.length := by have := trimLenLoop_le bnOut nlimbs; omega
    simpa [getElem!_pos bnOut (n.toNat - 1) hltOut] using hnz
  refine ⟨hbp'L, hpref, hrNe0, Or.inr ⟨hrEven, hrNe0, ?_, by omega, ?_, ?_, ?_⟩, ?_⟩
  · rw [hrOff]; omega
  · change 1 ≤ ((bnPool'.getD (r >>> 1).toNat 0#64) >>> 1).toNat
    rw [hrOff, hhdrGet, hhdrN]; exact hnPos
  · change (r >>> 1).toNat + 1 + ((bnPool'.getD (r >>> 1).toNat 0#64) >>> 1).toNat ≤ _
    rw [hrOff, hhdrGet, hhdrN]; exact Nat.le_refl _
  · change bnPool'.getD ((r >>> 1).toNat + ((bnPool'.getD (r >>> 1).toNat 0#64) >>> 1).toNat) 0#64 ≠
        0#64
    rw [hrOff, hhdrGet, hhdrN]; exact htopNz
  · unfold coefVal
    simp only [hrEven, show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte,
      hrOff, hhdrGet, hhdrN, hlimbsEq, hhdrS]
    rw [hnEq, limbsVal_trimLenLoop bnOut nlimbs (by omega)]

/-- `crp_bn_pack` satisfies `intBnPackSpec`. -/
public theorem crp_bn_pack_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, intBnPackSpec xs m Q X → Func.wp Γ crp_bn_pack_body xs m Q X := by
  rintro ⟨work, unit, sign, nlimbs, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB, bnOut, R,
      hm, hsign, hnl, hbtop1, hbtopLe, hQ⟩
  obtain ⟨hhL, hbpL, hboL, hu64, hu58, Rrest, hsep, hre⟩ := intWorkMem_split_bnPack hm
  clear hm
  unfold Func.wp crp_bn_pack_body
  sym =>
    fsteps_nogrp
    ftactic =>
      have hsepT : (array64 (intPtrBnOut work unit) bnOut ⋆
          (array64 work hdr ⋆ array64 (intPtrBnPool work unit) bnPool ⋆ Rrest)) mem := by
        framecalc using hsep
    fcall hTrim using hsepT
    ftactic =>
      clear hsepT
      let tn := trimLenLoop bnOut nlimbs.toNat
      have htnLe : tn ≤ nlimbs.toNat := trimLenLoop_le bnOut nlimbs.toNat
      have htnNat : (BitVec.ofNat 64 tn).toNat = tn := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hlvEq : limbsVal (bnOut.take tn) = limbsVal (bnOut.take nlimbs.toNat) :=
        limbsVal_trimLenLoop bnOut nlimbs.toNat (by omega)
    fsteps_nogrp
    · -- n == 0: return 1
      tactic =>
        have htn0 : tn = 0 := by
          have := congrArg BitVec.toNat hc; rw [htnNat] at this; exact this
        have hlv0 : limbsVal (bnOut.take nlimbs.toNat) = 0 := by
          rw [← hlvEq, htn0]; rfl
        refine hQ 1#64 hdr bnPool mem (hre hdr bnPool bnOut mem hhL hbpL hboL hsep)
          (fun _ _ => rfl) ⟨Nat.le_refl _, hbtopLe, rfl⟩ fun _ => ⟨Or.inl rfl, ?_⟩
        rw [coefVal_one, hlv0]; rcases hsign with rfl | rfl <;> rfl
    · -- n != 0: join after `if (n == 1) { ... }`
      tactic =>
        have htnPos : 1 ≤ tn := by
          cases htn : tn with
          | zero => exact absurd (BitVec.eq_of_toNat_eq (by rw [htnNat, htn]; rfl)) hc
          | succ _ => omega
        refine wp_join_group (ts := []) (fun _ mJ => mJ = mem) ?_ ?_
        · -- Join body: allocate in `bn_pool`
          intro J _ mJ hmJ; cases hmJ
          sym =>
            fsteps_nogrp
            · tactic =>
                exact hQ 0#64 hdr bnPool mem (hre hdr bnPool bnOut mem hhL hbpL hboL hsep)
                  (fun _ _ => rfl) ⟨Nat.le_refl _, hbtopLe, rfl⟩ (fun h => absurd rfl h)
            · ftactic =>
                rename_i m1 bnP1 hbnP1 _ hm1
                have hLeRem := hc
                have hb4 : (4#64 * unit).toNat = 4 * unit.toNat := by bv_omega
                have htnLt : tn < 4 * unit.toNat := by omega
                have h7 := bv64_getElem_getD0 hdr (by omega : 56 / 8 < hdr.length) rfl
                have hsub : ((4#64 * unit) - 1#64 - BitVec.ofNat 64 tn).toNat =
                    4 * unit.toNat - 1 - tn := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                        rw [hb4,
                        show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)),
                      hb4, show (1#64 : BitVec 64).toNat = 1 from rfl, htnNat]; omega)),
                    BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                        rw [hb4,
                        show (1#64 : BitVec 64).toNat = 1 from rfl]; omega)),
                    hb4, show (1#64 : BitVec 64).toNat = 1 from rfl, htnNat]
                have hfit : (hdr.getD 7 0#64).toNat + 1 + tn ≤ 4 * unit.toNat := by
                  rw [← h7]
                  simp only [show (1 : BitVec 64).toNat = 1 from rfl,
                    show (4 : BitVec 64).toNat = 4 from rfl] at hLeRem
                  change ¬ (2 ^ 64 - tn % 2 ^ 64 + (2 ^ 64 - 1 + 4 * unit.toNat)) % 2 ^ 64 <
                    (hdr[56 / 8]'(by omega)).toNat at hLeRem
                  omega
                let btop := hdr.getD 7 0#64
                have hbtopEq : hdr[56 / 8]'(by omega) = btop := h7
                have hbtopBnd : btop.toNat + 1 + tn ≤ 4 * unit.toNat := hfit
                have hbnP1Eq : bnP1 = bnPool.set btop.toNat
                    ((BitVec.ofNat 64 tn <<< 1) ||| (sign &&& 1#64)) := by
                  rw [hbnP1]; congr 1
                  · rw [hbtopEq]; dsimp only [intPtrBnPool]; bv_omega
                have hsp1 := array64_split (intPtrBnPool work unit) bnP1 (btop.toNat + 1)
                  (by rw [hbnP1Eq]; simp [hbpL]; omega)
                  (by rw [hbnP1Eq]; simp [hbpL]; omega)
                have hptr1 : work + 16384#64 + 9#64 * unit * 8#64 + (hdr[56 / 8]'(by omega) +
                    1#64) * 8#64 =
                    intPtrBnPool work unit + BitVec.ofNat 64 (8 * (btop.toNat + 1)) := by
                  rw [hbtopEq]; dsimp only [intPtrBnPool]; bv_omega
                have hcopyM : (array64 (work + 16384#64 + 9#64 * unit * 8#64 +
                      (hdr[56 / 8]'(by omega) + 1#64) * 8#64)
                      (bnP1.drop (btop.toNat + 1)) ⋆ array64 (intPtrBnOut work unit) bnOut ⋆
                      (array64 (intPtrBnPool work unit) (bnP1.take (btop.toNat + 1)) ⋆
                        array64 work hdr ⋆ Rrest)) m1 := by
                  rw [hptr1]; rw [hsp1] at hm1; framecalc using hm1
              fcall hCopy using hcopyM
              rename_i m2
              ftactic =>
                let bnPool' := bnP1.take (btop.toNat + 1) ++
                  (bnOut.take tn ++ (bnP1.drop (btop.toNat + 1)).drop tn)
                have hbp'Eq : array64 (intPtrBnPool work unit) bnPool' =
                    (array64 (intPtrBnPool work unit) (bnP1.take (btop.toNat + 1)) ⋆
                     array64 (work + 16384#64 + 9#64 * unit * 8#64 + (hdr[56 / 8]'(by omega) +
                         1#64) * 8#64)
                      (bnOut.take tn ++ (bnP1.drop (btop.toNat + 1)).drop tn)) := by
                  have hsp' := array64_split (intPtrBnPool work unit) bnPool' (btop.toNat + 1)
                    (by simp [bnPool', hbnP1Eq, hbpL, hboL]; omega)
                    (by simp [bnPool', hbnP1Eq, hbpL, hboL]; omega)
                  have htkL : (bnP1.take (btop.toNat + 1)).length = btop.toNat + 1 := by
                    rw [List.length_take, hbnP1Eq, List.length_set, hbpL]; omega
                  rw [hptr1, hsp']
                  have h1 : bnPool'.take (btop.toNat + 1) = bnP1.take (btop.toNat + 1) :=
                    List.take_left' htkL
                  have h2 : bnPool'.drop (btop.toNat + 1) =
                      bnOut.take tn ++ (bnP1.drop (btop.toNat + 1)).drop tn :=
                    List.drop_left' htkL
                  rw [h1, h2]
                have hm2 : (array64 work hdr ⋆ array64 (intPtrBnPool work unit) bnPool' ⋆
                    array64 (intPtrBnOut work unit) bnOut ⋆ Rrest) m2 := by
                  rw [hbp'Eq]; rw [htnNat] at hm; framecalc using hm
                clear hm hcopyM hm1 hsep
              fsteps_nogrp
              tactic =>
                rename_i m3 hdr' hhdr' _ hm3
                have hpost := bn_pack_alloc_post hbpL hboL hnl hu58 hsign htnNat
                  (by rw [htnNat]; exact htnPos) hbtop1 (by rw [htnNat]; exact hfit)
                dsimp only at hpost
                have hbp'Match : bnPool' =
                    (bnPool.set btop.toNat ((BitVec.ofNat 64 tn <<< 1) ||| (sign &&& 1#64))).take
                      (btop.toNat + 1) ++
                    (bnOut.take (BitVec.ofNat 64 tn).toNat ++
                      ((bnPool.set btop.toNat ((BitVec.ofNat 64 tn <<< 1) ||| (sign &&& 1#64))).drop
                        (btop.toNat + 1)).drop (BitVec.ofNat 64 tn).toNat) := by
                  simp only [bnPool', hbnP1Eq, htnNat]
                rw [← hbp'Match] at hpost
                have hh'L : hdr'.length = 2048 := by rw [hhdr']; simp [hhL]
                have hh'7 : (hdr'.getD 7 0#64).toNat = btop.toNat + 1 + tn := by
                  rw [hhdr', bv64_getD_set_self _ _ _ (by omega), hbtopEq]
                  rw [bv64_add_toNat _ _ (by
                    rw [bv64_add_toNat btop 1#64 (by
                        rw [show (1#64 : BitVec 64).toNat =
                        1 from rfl]; omega),
                      show (1#64 : BitVec 64).toNat = 1 from rfl, htnNat]; omega),
                    bv64_add_toNat btop 1#64 (by
                        rw [show (1#64 : BitVec 64).toNat = 1 from rfl];
                        omega),
                    show (1#64 : BitVec 64).toNat = 1 from rfl, htnNat]
                have hm3' : (array64 work hdr' ⋆ array64 (intPtrBnPool work unit) bnPool' ⋆
                    array64 (intPtrBnOut work unit) bnOut ⋆ Rrest) m3 := by framecalc using hm3
                rw [hbtopEq]
                refine hQ (btop <<< 1) hdr' bnPool' m3 (hre hdr' bnPool' bnOut m3 hh'L hpost.1 hboL
                    hm3')
                  (fun j hj => by rw [hhdr', bv64_getD_set_ne _ _ _ _ (by omega)])
                  ⟨by rw [hh'7]; change btop.toNat ≤ btop.toNat + 1 + tn; omega,
                   by rw [hh'7]; omega, hpost.2.1⟩
                  fun _ => ⟨by rw [hh'7, ← htnNat]; exact hpost.2.2.2.1, hpost.2.2.2.2⟩
        · -- `if (n == 1) { ... }` body
          intro J hJ
          sym =>
            fsteps_nogrp
            · tactic =>
                have htn1 : tn = 1 := by
                  have := congrArg BitVec.toNat hc; rw [htnNat] at this; exact this
                have hlv1 : limbsVal (bnOut.take nlimbs.toNat) = (bnOut[0]'(by omega)).toNat := by
                  rw [← hlvEq, htn1, show (1 : Nat) = 0 + 1 from rfl,
                      limbsVal_take_succ (by omega)]; simp
                refine wp_join_group (ts := []) (fun _ mS => mS = mem) ?_ ?_
                · intro _ _ mS hmS; cases hmS; exact hJ () mem rfl
                · intro _ hS
                  sym =>
                    fsteps_nogrp
                    · -- sign == 0, v < 2^62
                      tactic =>
                        rename_i hsign0
                        have h0idx : (work + 16384#64 + 15#64 * unit * 8#64 + 0#64 -
                            (work + 16384#64 + 15#64 * unit * 8#64)).toNat / 8 = 0 := by bv_omega
                        have hv0 : bnOut[(work + 16384#64 + 15#64 * unit * 8#64 + 0#64 -
                            (work + 16384#64 + 15#64 * unit * 8#64)).toNat / 8]'(by
                                rw [h0idx];
                                omega) =
                            bnOut[0]'(by omega) := by congr 1
                        have h0idxN : (2 ^ 64 - (work.toNat + 16384 + 15 % 2 ^ 64 *
                            unit.toNat % 2 ^ 64 * (8 % 2 ^ 64)) % 2 ^ 64 +
                            (work.toNat + 16384 + 15 % 2 ^ 64 * unit.toNat % 2 ^ 64 * (8 % 2 ^ 64) +
                                0)) % 2 ^ 64 / 8 = 0 := by omega
                        have hvLt : (bnOut[0]'(by omega)).toNat < 2 ^ 62 := by
                          simpa only [h0idxN,
                            show (4611686018427387904 : BitVec 64).toNat = 2 ^ 62 from rfl] using hc
                        refine hQ _ hdr bnPool mem (hre hdr bnPool bnOut mem hhL hbpL hboL hsep)
                          (fun _ _ => rfl) ⟨Nat.le_refl _, hbtopLe, rfl⟩ fun _ => ?_
                        have hsmall := coefVal_small_tag bnPool (hdr.getD 7 0#64).toNat
                          ((bnOut[0]'(by omega)).toNat : Int) (by omega) (by omega)
                        rw [bv64_ofInt_eq_u64_of_nonneg _ hvLt] at hsmall
                        rw [hv0]
                        refine ⟨hsmall.1, ?_⟩
                        rw [hsign0, hlv1]
                        split
                        · rename_i he; exact absurd he (by decide)
                        · exact hsmall.2
                    · tactic => rfl
                    · -- sign != 0 (so sign == 1), v <= 2^62
                      tactic =>
                        rename_i hsignNe0
                        have hsign1 : sign = 1#64 := by
                          rcases hsign with h0 | h1; exact absurd h0 hsignNe0; exact h1
                        have h0idx : (work + 16384#64 + 15#64 * unit * 8#64 + 0#64 -
                            (work + 16384#64 + 15#64 * unit * 8#64)).toNat / 8 = 0 := by bv_omega
                        have hv0 : bnOut[(work + 16384#64 + 15#64 * unit * 8#64 + 0#64 -
                            (work + 16384#64 + 15#64 * unit * 8#64)).toNat / 8]'(by
                                rw [h0idx];
                                omega) =
                            bnOut[0]'(by omega) := by congr 1
                        have h0idxN : (2 ^ 64 - (work.toNat + 16384 + 15 % 2 ^ 64 *
                            unit.toNat % 2 ^ 64 * (8 % 2 ^ 64)) % 2 ^ 64 +
                            (work.toNat + 16384 + 15 % 2 ^ 64 * unit.toNat % 2 ^ 64 * (8 % 2 ^ 64) +
                                0)) % 2 ^ 64 / 8 = 0 := by omega
                        have hvLe : (bnOut[0]'(by omega)).toNat ≤ 2 ^ 62 := by
                          simpa only [h0idxN,
                            show (4611686018427387904 : BitVec 64).toNat = 2 ^ 62 from rfl] using hc
                        refine hQ _ hdr bnPool mem (hre hdr bnPool bnOut mem hhL hbpL hboL hsep)
                          (fun _ _ => rfl) ⟨Nat.le_refl _, hbtopLe, rfl⟩ fun _ => ?_
                        have hsmall := coefVal_small_tag bnPool (hdr.getD 7 0#64).toNat
                          (-((bnOut[0]'(by omega)).toNat : Int)) (by omega) (by omega)
                        rw [bv64_ofInt_neg_eq_zero_sub _ hvLe] at hsmall
                        rw [hv0]
                        refine ⟨hsmall.1, ?_⟩
                        rw [hsign1]; simp only [↓reduceIte, hlv1]
                        exact hsmall.2
                    · tactic => rfl
            · tactic => rfl

/-- `crp_bn_unpack` satisfies `intBnUnpackSpec`. -/
public theorem crp_bn_unpack_wp (Γ : Env) (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, intBnUnpackSpec xs m Q X → Func.wp Γ crp_bn_unpack_body xs m Q X := by
  rintro ⟨bnPoolPtr, c, dst, cap, signOut, ⟨⟩⟩ mem Q X
    ⟨bnPool, dstXs, btop, sOld, R, hm, hbp59, hdst59, hcapLe, hcv, hQ⟩
  unfold Func.wp crp_bn_unpack_body
  sym =>
    fsteps_nogrp
    · -- Small tagged `i63`, sv == 0
      tactic =>
        rename_i hodd m1 _
        have hc1 : (c &&& 1#64) = 1#64 := by
          rcases bv64_and1_eq_zero_or_one c with h0 | h1; exact absurd h0 hodd; exact h1
        have hsv0 : (c.sshiftRight 1).toInt = 0 := by
          have : c.sshiftRight 1 = 0#64 := hc; rw [this]; rfl
        refine hQ 0#64 dstXs 0#64 m1 rfl (by framecalc) fun _ =>
          ⟨by simp, Or.inl rfl, ?_⟩
        simp only [show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte,
          show (0#64 : BitVec 64).toNat = 0 from rfl, limbsVal_take_zero]
        unfold coefVal; simp only [hc1, ↓reduceIte, hsv0]; rfl
    · -- Small tagged `i63`, sv != 0, cap < 1
      tactic =>
        exact hQ 0xFFFFFFFFFFFFFFFF#64 dstXs sOld mem rfl hm (fun h => absurd rfl h)
    · -- Small tagged `i63`, sv > 0
      tactic =>
        rename_i hodd hsvNe0 hcapGe1 _ _ m2 dst1 hdst1 _ _
        have hc1 : (c &&& 1#64) = 1#64 := by
          rcases bv64_and1_eq_zero_or_one c with h0 | h1; exact absurd h0 hodd; exact h1
        have hpos : 0 < (c.sshiftRight 1).toInt := by
          have := BitVec.slt_iff_toInt_lt.mp hc; simpa using this
        have hrg := bv64_toInt_small_range c
        have hlt64 := (c.sshiftRight 1).isLt
        have htoNat : ((c.sshiftRight 1).toNat : Int) = (c.sshiftRight 1).toInt := by
          have hmsb : (c.sshiftRight 1).msb = false := by
            rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not]
            have h1 := BitVec.toInt_eq_msb_cond (c.sshiftRight 1)
            cases hm0 : (c.sshiftRight 1).msb
            · rw [BitVec.msb_eq_decide] at hm0; simp at hm0; omega
            · rw [hm0] at h1; simp only [↓reduceIte] at h1; omega
          rw [BitVec.toInt_eq_msb_cond, hmsb]; simp
        have hcap1 : 1 ≤ cap.toNat := by
          change ¬ cap.toNat < (1#64 : BitVec 64).toNat at hcapGe1
          rw [show (1#64 : BitVec 64).toNat = 1 from rfl] at hcapGe1; omega
        refine hQ 1#64 dst1 0#64 m2 (by rw [hdst1]; simp) (by framecalc) fun _ =>
          ⟨by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega, Or.inl rfl, ?_⟩
        simp only [show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte,
          show (1#64 : BitVec 64).toNat = 1 from rfl, hdst1, show (0 : Nat) / 8 = 0 from rfl]
        rw [show (1 : Nat) = 0 + 1 from rfl, limbsVal_take_succ (by rw [List.length_set]; omega),
          limbsVal_take_zero, List.getElem_set_self (by rw [List.length_set]; omega)]
        unfold coefVal; simp only [hc1, ↓reduceIte, Nat.mul_zero, Nat.pow_zero, Nat.one_mul,
          Nat.zero_add]; exact htoNat
    · -- Small tagged `i63`, sv < 0
      tactic =>
        rename_i hodd hsvNe0 hcapGe1 _ _ m2 dst1 hdst1 _ _
        have hc1 : (c &&& 1#64) = 1#64 := by
          rcases bv64_and1_eq_zero_or_one c with h0 | h1; exact absurd h0 hodd; exact h1
        have hneg : (c.sshiftRight 1).toInt < 0 := by
          have hle : ¬ 0 < (c.sshiftRight 1).toInt := by
            intro hp
            have ht : (0#64 : BitVec 64).slt (c.sshiftRight 1) = true :=
              BitVec.slt_iff_toInt_lt.mpr (by simpa using hp)
            have hf : (0#64 : BitVec 64).slt (c.sshiftRight 1) = false := hc
            rw [ht] at hf; exact Bool.noConfusion hf
          have hne : (c.sshiftRight 1).toInt ≠ 0 := fun hz =>
            hsvNe0 (BitVec.eq_of_toInt_eq (by rw [hz]; rfl))
          omega
        have hrg := bv64_toInt_small_range c
        have hlt64 := (c.sshiftRight 1).isLt
        have hnegNat : ((0#64 - c.sshiftRight 1).toNat : Int) = -(c.sshiftRight 1).toInt := by
          have hmsb : (c.sshiftRight 1).msb = true := by
            cases hm0 : (c.sshiftRight 1).msb
            · have h1 := BitVec.toInt_eq_msb_cond (c.sshiftRight 1)
              rw [hm0] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; omega
            · rfl
          have htoInt : (c.sshiftRight 1).toInt = ((c.sshiftRight 1).toNat : Int) - 2 ^ 64 := by
            rw [BitVec.toInt_eq_msb_cond, hmsb]; simp
          rw [BitVec.toNat_sub, show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
        have hcap1 : 1 ≤ cap.toNat := by
          change ¬ cap.toNat < (1#64 : BitVec 64).toNat at hcapGe1
          rw [show (1#64 : BitVec 64).toNat = 1 from rfl] at hcapGe1; omega
        refine hQ 1#64 dst1 1#64 m2 (by rw [hdst1]; simp) (by framecalc) fun _ =>
          ⟨by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega, Or.inr rfl, ?_⟩
        simp only [↓reduceIte, show (1#64 : BitVec 64).toNat = 1 from rfl, hdst1,
          show (0 : Nat) / 8 = 0 from rfl]
        rw [show (1 : Nat) = 0 + 1 from rfl, limbsVal_take_succ (by rw [List.length_set]; omega),
          limbsVal_take_zero, List.getElem_set_self (by rw [List.length_set]; omega)]
        unfold coefVal; simp only [hc1, ↓reduceIte, Nat.mul_zero, Nat.pow_zero, Nat.one_mul,
          Nat.zero_add]
        change -((0#64 - c.sshiftRight 1).toNat : Int) = (c.sshiftRight 1).toInt
        rw [hnegNat]; omega
    · -- BigNum handle `(c &&& 1) = 0`
      ftactic =>
        have hcEven : (c &&& 1#64) = 0#64 := hc
        rcases hcv with hsm | ⟨_, hcNe0, hoff, hbl, hn1, hend, _⟩
        · rw [hcEven] at hsm; exact absurd hsm (by decide)
        have hoffIdx : ((c >>> (1 : Nat)) * 8#64).toNat / 8 = (c >>> (1 : Nat)).toNat :=
          bv64_mul8_div8 _ (by omega)
        have hoffLt : ((c >>> (1 : Nat)) * 8#64).toNat / 8 < bnPool.length := by
          rw [hoffIdx]; omega
      fsteps_nogrp
      · tactic =>
          exact hQ 0xFFFFFFFFFFFFFFFF#64 dstXs sOld mem rfl hm (fun h => absurd rfl h)
      · ftactic =>
          rename_i m1 hm1
          have hleCap := hc
          have hhdrEq : bnPool[((c >>> (1 : Nat)) * 8#64).toNat / 8]'hoffLt =
              bnPool.getD (c >>> (1 : Nat)).toNat 0#64 :=
            bv64_getElem_getD0 bnPool hoffLt hoffIdx
          let off := (c >>> (1 : Nat)).toNat
          let hdrW := bnPool.getD off 0#64
          let nW := hdrW >>> (1 : Nat)
          have hnwEq : (bnPool[((c >>> (1 : Nat)) * 8#64).toNat / 8]'hoffLt) >>> (1 : Nat) = nW :=
              by
            rw [hhdrEq]
          have hnLeCap : nW.toNat ≤ cap.toNat := by
            have hidxE : (c >>> (1 : Nat)).toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 =
                (c >>> (1 : Nat) * 8#64).toNat / 8 := by
              rw [BitVec.toNat_mul]; rfl
            have hle' : ¬ cap.toNat < ((bnPool[(c >>> (1 : Nat) * 8#64).toNat / 8]'hoffLt) >>>
                (1 : Nat)).toNat := by
              simpa only [hidxE] using hleCap
            dsimp only [nW, hdrW, off]; rw [← hhdrEq]; omega
          have hoffEnd : off + 1 + nW.toNat ≤ bnPool.length := by
            change (c >>> 1).toNat + 1 + ((bnPool.getD (c >>> 1).toNat 0#64) >>> 1).toNat ≤
                bnPool.length
            omega
          have hsp := array64_split bnPoolPtr bnPool (off + 1) (by omega) (by omega)
          have hptr : bnPoolPtr + (c >>> (1 : Nat) + 1#64) * 8#64 =
              bnPoolPtr + BitVec.ofNat 64 (8 * (off + 1)) := by
            congr 1; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul,
              bv64_add_toNat _ 1#64 (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega),
              show (1#64 : BitVec 64).toNat = 1 from rfl,
              show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          have hcpM : (array64 dst dstXs ⋆
              array64 (bnPoolPtr + (c >>> (1 : Nat) + 1#64) * 8#64) (bnPool.drop (off + 1)) ⋆
              (array64 bnPoolPtr (bnPool.take (off + 1)) ⋆
                cell64 signOut (bnPool[((c >>> (1 : Nat)) * 8#64).toNat / 8]'hoffLt &&& 1#64) ⋆
                    R)) m1 := by
            rw [hptr]; rw [hsp] at hm1; framecalc using hm1
        fcall hCopy using hcpM
        rename_i m2
        fsteps_nogrp
        tactic =>
          let dstXs' := (bnPool.drop (off + 1)).take nW.toNat ++ dstXs.drop nW.toNat
          have hdst'L : dstXs'.length = dstXs.length := by
            simp only [dstXs', List.length_append, List.length_take, List.length_drop]; omega
          have htake : dstXs'.take nW.toNat = (bnPool.drop (off + 1)).take nW.toNat := by
            dsimp only [dstXs']
            rw [List.take_left' (by rw [List.length_take, List.length_drop]; omega)]
          have hm2' : (array64 bnPoolPtr bnPool ⋆ array64 dst dstXs' ⋆
              cell64 signOut (hdrW &&& 1#64) ⋆ R) m2 := by
            rw [hsp]; rw [hptr, hhdrEq] at hm; framecalc using hm
          rw [hnwEq]
          refine hQ nW dstXs' (hdrW &&& 1#64) m2 hdst'L hm2' fun _ =>
            ⟨hnLeCap, bv64_and1_eq_zero_or_one hdrW, ?_⟩
          rw [htake]; unfold coefVal
          simp only [hcEven, show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte]; rfl

/-! ## 5. `crp_int_neg_wp`, `crp_int_add_wp`, `crp_int_mul_wp` -/

/-- `crp_int_neg` satisfies `intNegSpec`. -/
public theorem crp_int_neg_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hPack : Γ.Has "crp_bn_pack" intBnPackSpec) :
    ∀ xs m Q X, intNegSpec xs m Q X → Func.wp Γ crp_int_neg_body xs m Q X := by
  rintro ⟨work, unit, a, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB, bnOut, R,
      hm, hbtop1, hbtopLe, hva, hQ⟩
  obtain ⟨hhL, hbpL, hboL, hu64, hu58, Rrest, hsep, hre⟩ := intWorkMem_split_bnPack hm
  clear hm
  unfold Func.wp crp_int_neg_body
  sym =>
    fsteps_nogrp
    · -- Small tagged `i63`, `sa > -2^62`: pure inline negation
      tactic =>
        rename_i hodd
        have ha1 : (a &&& 1#64) = 1#64 := by
          rcases bv64_and1_eq_zero_or_one a with h0 | h1; exact absurd h0 hodd; exact h1
        have hgt : -(2 ^ 62 : Int) < (a.sshiftRight 1).toInt := by
          have := BitVec.slt_iff_toInt_lt.mp hc
          simpa [show (-4611686018427387904#64 : BitVec 64).toInt =
              -(2 ^ 62 : Int) from rfl] using this
        have hrg := bv64_toInt_small_range a
        refine hQ _ hdr bnPool bnOut mem (hre hdr bnPool bnOut mem hhL hbpL hboL hsep)
          (fun _ _ => rfl) (Nat.le_refl _) hbtopLe rfl fun _ => ?_
        have hsmall := coefVal_small_tag bnPool (hdr.getD 7 0#64).toNat
          (-(a.sshiftRight 1).toInt) (by omega) (by omega)
        rw [bv64_neg_toInt_eq _ hgt hrg.2] at hsmall
        refine ⟨hsmall.1, ?_⟩
        unfold coefVal; simp only [ha1, ↓reduceIte]; exact hsmall.2
    · -- Small tagged `i63`, `sa == -2^62`: pack `+2^62`
      ftactic =>
        rename_i hodd m1 bo1 hbo1 _ hm1
        have hle := hc
        have ha1 : (a &&& 1#64) = 1#64 := by
          rcases bv64_and1_eq_zero_or_one a with h0 | h1; exact absurd h0 hodd; exact h1
        have hrg := bv64_toInt_small_range a
        have hsaEq : (a.sshiftRight 1).toInt = -(2 ^ 62 : Int) := by
          have hnot : ¬ -(2 ^ 62 : Int) < (a.sshiftRight 1).toInt := by
            intro hp
            have ht : (-4611686018427387904#64 : BitVec 64).slt (a.sshiftRight 1) = true :=
              BitVec.slt_iff_toInt_lt.mpr (by
                simpa [show (-4611686018427387904#64 : BitVec 64).toInt =
                    -(2 ^ 62 : Int) from rfl] using hp)
            have hf : (-4611686018427387904#64 : BitVec 64).slt (a.sshiftRight 1) = false := hle
            rw [ht] at hf; exact Bool.noConfusion hf
          omega
        have hbo1Eq : bo1 = bnOut.set 0 4611686018427387904#64 := by
          rw [hbo1]; congr 1; bv_omega
        have hbo1L : bo1.length = unit.toNat := by rw [hbo1Eq]; simp [hboL]
        have hwm1 := hre hdr bnPool bo1 m1 hhL hbpL hbo1L (by framecalc using hm1)
        clear hsep hm1
      fcall hPack using hwm1
      rename_i r hdr' bnPool' m2 hhdrEq hpackP hbp1 hbp2 hbpPref
      fsteps_nogrp
      tactic =>
        refine hQ r hdr' bnPool' bo1 m2 hm hhdrEq hbp1 hbp2 hbpPref fun hr => ?_
        obtain ⟨hcv', hval'⟩ := hpackP hr
        refine ⟨hcv', ?_⟩
        rw [hval', hbo1Eq, show (1 : Val i64).toNat = 1 from rfl]
        split
        · rename_i h; exact absurd h (by decide)
        · rw [show (1 : Nat) = 0 + 1 from rfl, limbsVal_take_succ (by rw [List.length_set]; omega),
            limbsVal_take_zero, List.getElem_set_self (by rw [List.length_set]; omega)]
          unfold coefVal; simp only [ha1, ↓reduceIte, hsaEq]; decide
    · -- BigNum `(a &&& 1) = 0`
      ftactic =>
        have haEven : (a &&& 1#64) = 0#64 := hc
        rcases hva with hsm | ⟨_, haNe0, hoff, hbl, hn1, hend, _⟩
        · rw [haEven] at hsm; exact absurd hsm (by decide)
        have hoffIdx : ((a >>> (1 : Nat)) * 8#64).toNat / 8 = (a >>> (1 : Nat)).toNat :=
          bv64_mul8_div8 _ (by omega)
        have hoffLt : ((a >>> (1 : Nat)) * 8#64).toNat / 8 < bnPool.length := by
          rw [hoffIdx]; omega
      fsteps_nogrp
      · tactic =>
          exact hQ 0#64 hdr bnPool bnOut mem (hre hdr bnPool bnOut mem hhL hbpL hboL hsep)
            (fun _ _ => rfl) (Nat.le_refl _) hbtopLe rfl (fun h => absurd rfl h)
      · ftactic =>
          have hleU := hc
          let off := (a >>> (1 : Nat)).toNat
          let hdrW := bnPool.getD off 0#64
          let nW := hdrW >>> (1 : Nat)
          have haIdx : (work + 16384#64 + 9#64 * unit * 8#64 + (a >>> (1 : Nat)) * 8#64 -
              intPtrBnPool work unit).toNat / 8 = off := by
            dsimp only [intPtrBnPool, off]; bv_omega
          have haIdxLt : (work + 16384#64 + 9#64 * unit * 8#64 + (a >>> (1 : Nat)) * 8#64 -
              intPtrBnPool work unit).toNat / 8 < bnPool.length := by rw [haIdx]; omega
          have hhdrEq : bnPool[(work + 16384#64 + 9#64 * unit * 8#64 + (a >>> (1 : Nat)) * 8#64 -
              intPtrBnPool work unit).toNat / 8]'haIdxLt = hdrW :=
            bv64_getElem_getD0 bnPool haIdxLt haIdx
          have haIdxN : (2 ^ 64 - (work.toNat + 16384 + 9 % 2 ^ 64 * unit.toNat % 2 ^ 64 *
              (8 % 2 ^ 64)) % 2 ^ 64 +
              (work.toNat + 16384 + 9 % 2 ^ 64 * unit.toNat % 2 ^ 64 * (8 % 2 ^ 64) +
                (a >>> (1 : Nat)).toNat * (8 % 2 ^ 64))) % 2 ^ 64 / 8 = off := by
            change _ = (a >>> (1 : Nat)).toNat; omega
          have hnLeU : nW.toNat ≤ unit.toNat := by
            have hle1 : ¬ unit.toNat < ((bnPool[off]'(by omega)) >>> (1 : Nat)).toNat := by
              simpa only [haIdxN] using hleU
            have hget : bnPool[off]'(by omega) = hdrW := bv64_getElem_getD0 bnPool (by omega) rfl
            rw [hget] at hle1; exact Nat.le_of_not_lt hle1
          have hoffEnd : off + 1 + nW.toNat ≤ bnPool.length := by
            change (a >>> 1).toNat + 1 + ((bnPool.getD (a >>> 1).toNat 0#64) >>> 1).toNat ≤
                bnPool.length
            omega
          have hsp := array64_split (intPtrBnPool work unit) bnPool (off + 1) (by omega) (by omega)
          have hptr : work + 16384#64 + 9#64 * unit * 8#64 + (a >>> (1 : Nat) + 1#64) * 8#64 =
              intPtrBnPool work unit + BitVec.ofNat 64 (8 * (off + 1)) := by
            dsimp only [intPtrBnPool]; congr 1; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul,
              bv64_add_toNat _ 1#64 (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega),
              show (1#64 : BitVec 64).toNat = 1 from rfl,
              show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          have hcpM : (array64 (intPtrBnOut work unit) bnOut ⋆
              array64 (work + 16384#64 + 9#64 * unit * 8#64 + (a >>> (1 : Nat) + 1#64) * 8#64)
                (bnPool.drop (off + 1)) ⋆
              (array64 (intPtrBnPool work unit) (bnPool.take (off + 1)) ⋆
                array64 work hdr ⋆ Rrest)) mem := by
            rw [hptr]; rw [hsp] at hsep; framecalc using hsep
        fcall hCopy using hcpM
        rename_i m1
        ftactic =>
          let bnOut1 := (bnPool.drop (off + 1)).take nW.toNat ++ bnOut.drop nW.toNat
          have hbo1L : bnOut1.length = unit.toNat := by
            simp only [bnOut1, List.length_append, List.length_take, List.length_drop, hbpL, hboL]
            omega
          have htake : bnOut1.take nW.toNat = (bnPool.drop (off + 1)).take nW.toNat := by
            dsimp only [bnOut1]
            rw [List.take_left' (by rw [List.length_take, List.length_drop, hbpL]; omega)]
          have hm1 : (array64 work hdr ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
              array64 (intPtrBnOut work unit) bnOut1 ⋆ Rrest) m1 := by
            rw [hsp]; rw [hptr, hhdrEq] at hm; framecalc using hm
          have hwm1 := hre hdr bnPool bnOut1 m1 hhL hbpL hbo1L hm1
          have hsignXor : ((hdrW &&& 1#64) ^^^ 1#64) = 0#64 ∨ ((hdrW &&& 1#64) ^^^ 1#64) = 1#64 :=
              by
            rcases bv64_and1_eq_zero_or_one hdrW with h0 | h1
            · right; rw [h0]; decide
            · left; rw [h1]; decide
          clear hm hcpM hm1 hsep
        fcall hPack using hwm1
        rename_i r hdr' bnPool' m2 hhdr'Eq hpackP hbp1 hbp2 hbpPref
        fsteps_nogrp
        tactic =>
          refine hQ r hdr' bnPool' bnOut1 m2 hm hhdr'Eq hbp1 hbp2 hbpPref fun hr => ?_
          obtain ⟨hcv', hval'⟩ := hpackP hr
          refine ⟨hcv', ?_⟩
          rw [hval', hhdrEq, htake]
          unfold coefVal
          simp only [haEven, show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte]
          rcases bv64_and1_eq_zero_or_one hdrW with h0 | h1
          · change (if (hdrW &&& 1#64) ^^^ 1#64 = 1#64 then _ else _) =
              -(if hdrW &&& 1#64 = 1#64 then _ else _)
            rw [h0, show (0#64 ^^^ 1#64 : BitVec 64) = 1#64 from rfl]
            simp only [↓reduceIte, show (0#64 : BitVec 64) ≠ 1#64 from by decide]; rfl
          · change (if (hdrW &&& 1#64) ^^^ 1#64 = 1#64 then _ else _) =
              -(if hdrW &&& 1#64 = 1#64 then _ else _)
            rw [h1, show (1#64 ^^^ 1#64 : BitVec 64) = 0#64 from rfl]
            simp only [↓reduceIte, show (0#64 : BitVec 64) ≠ 1#64 from by decide, Int.neg_neg]; rfl

/-- `crp_int_add` satisfies `intAddSpec`. -/
public theorem crp_int_add_wp (Γ : Env)
    (hUnpack : Γ.Has "crp_bn_unpack" intBnUnpackSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hPack : Γ.Has "crp_bn_pack" intBnPackSpec) :
    ∀ xs m Q X, intAddSpec xs m Q X → Func.wp Γ crp_int_add_body xs m Q X := by
  rintro ⟨work, unit, a, b, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB, bnOut, R,
      hm, hbtop1, hbtopLe, hva, hvb, hQ⟩
  unfold Func.wp crp_int_add_body
  refine wp_join_group (ts := []) (fun _ mJ => mJ = mem) ?_ ?_
  · -- Slow BigNum path (after fast-path `if`)
    intro _ _ mJ hmJ; cases hmJ
    obtain ⟨hhL, hbpL, hbaL, hbbL, hboL, hu64, hu58, Rrest, hsep, hre⟩ :=
      intWorkMem_split_bnOps hm
    clear hm
    obtain ⟨Rhdr, hhdrEq, hhdrRe⟩ := hdr_split_cell89 (work := work) hhL
    have hsepU0 : (array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA ⋆
        cell64 (work + 64#64) (hdr.getD 8 0#64) ⋆
        (cell64 (work + 72#64) (hdr.getD 9 0#64) ⋆ Rhdr ⋆
          array64 (intPtrBnB work unit) bnB ⋆ array64 (intPtrBnOut work unit) bnOut ⋆ Rrest)) mem :=
              by
      rw [hhdrEq] at hsep; framecalc using hsep
    clear hsep
    sym =>
      fsteps_nogrp
      fcall hUnpack using hsepU0
      rename_i na bnA1 sa m1 hbnA1L hunpA
      fsteps_nogrp
      · tactic =>
          have hm1 : (array64 work ((hdr.set 8 sa).set 9 (hdr.getD 9 0#64)) ⋆
              array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA1 ⋆
              array64 (intPtrBnB work unit) bnB ⋆ array64 (intPtrBnOut work unit) bnOut ⋆
              Rrest) m1 := by
            rw [← hhdrRe sa (hdr.getD 9 0#64)]; framecalc using hm
          refine hQ 0#64 _ bnPool bnA1 bnB bnOut m1
            (hre _ bnPool bnA1 bnB bnOut m1 (by simp [hhL]) hbpL (by omega) hbbL hboL hm1)
            (fun j _ h8 h9 _ _ => by
                rw [bv64_getD_set_ne _ _ _ _ (by omega),
                bv64_getD_set_ne _ _ _ _ (by omega)])
            (by rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)];
                exact Nat.le_refl _)
            (by rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)];
                exact hbtopLe)
            rfl (fun h => absurd rfl h)
      · ftactic =>
          obtain ⟨hnaLe, hsa01, hvalA⟩ := hunpA hc
          have hsepU1 : (array64 (intPtrBnPool work unit) bnPool ⋆
              array64 (intPtrBnB work unit) bnB ⋆
              cell64 (work + 72#64) (hdr.getD 9 0#64) ⋆
              (cell64 (work + 64#64) sa ⋆ Rhdr ⋆ array64 (intPtrBnA work unit) bnA1 ⋆
                array64 (intPtrBnOut work unit) bnOut ⋆ Rrest)) m1 := by framecalc using hm
          clear hm hsepU0
        fcall hUnpack using hsepU1
        rename_i nb bnB1 sb m2 hbnB1L hunpB
        fsteps_nogrp
        · tactic =>
            have hm2 : (array64 work ((hdr.set 8 sa).set 9 sb) ⋆
                array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA1 ⋆
                array64 (intPtrBnB work unit) bnB1 ⋆ array64 (intPtrBnOut work unit) bnOut ⋆
                Rrest) m2 := by
              rw [← hhdrRe sa sb]; framecalc using hm
            refine hQ 0#64 _ bnPool bnA1 bnB1 bnOut m2
              (hre _ bnPool bnA1 bnB1 bnOut m2 (by simp [hhL]) hbpL (by omega) (by omega) hboL hm2)
              (fun j _ h8 h9 _ _ => by
                  rw [bv64_getD_set_ne _ _ _ _ (by omega),
                  bv64_getD_set_ne _ _ _ _ (by omega)])
              (by rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)];
                  exact Nat.le_refl _)
              (by rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)];
                  exact hbtopLe)
              rfl (fun h => absurd rfl h)
        · -- Same sign: `sa == sb`
          tactic =>
            rename_i hnbNe
            have hsame : sa = sb := hc
            obtain ⟨hnbLe, hsb01, hvalB⟩ := hunpB hnbNe
            let hdr1 := (hdr.set 8 sa).set 9 sb
            have hh1L : hdr1.length = 2048 := by simp [hdr1, hhL]
            have hh17 : hdr1.getD 7 0#64 = hdr.getD 7 0#64 := by
              dsimp only [hdr1]; rw [bv64_getD_set_ne _ _ _ _ (by omega),
                  bv64_getD_set_ne _ _ _ _ (by omega)]
            have hh1Oth : ∀ j, j ≠ 8 → j ≠ 9 → hdr1.getD j 0#64 = hdr.getD j 0#64 := fun j h8 h9 =>
                by
              dsimp only [hdr1]; rw [bv64_getD_set_ne _ _ _ _ (by omega),
                  bv64_getD_set_ne _ _ _ _ (by omega)]
            have hm2 : (array64 work hdr1 ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
                array64 (intPtrBnA work unit) bnA1 ⋆ array64 (intPtrBnB work unit) bnB1 ⋆
                array64 (intPtrBnOut work unit) bnOut ⋆ Rrest) m2 := by
              dsimp only [hdr1]; rw [← hhdrRe sa sb]; framecalc using hm
            clear hm hsepU1
            refine wp_join_group (ts := [i64]) (fun p mM => mM = m2 ∧
                p.1.toNat = max na.toNat nb.toNat) ?_ ?_
            · intro _ ⟨mx, ⟨⟩⟩ mM ⟨hmM, hmxEq⟩; cases hmM
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hQ 0#64 hdr1 bnPool bnA1 bnB1 bnOut m2
                      (hre hdr1 bnPool bnA1 bnB1 bnOut m2 hh1L hbpL (by omega) (by omega) hboL hm2)
                      (fun j _ h8 h9 _ _ => hh1Oth j h8 h9)
                      (by rw [hh17]; exact Nat.le_refl _) (by
                          rw [hh17];
                          exact hbtopLe) rfl (fun h => absurd rfl h)
                · ftactic =>
                    have hmxFit : max na.toNat nb.toNat + 1 ≤ unit.toNat := by
                      have hle := hc
                      have h1 : (mx + 1#64).toNat = max na.toNat nb.toNat + 1 := by
                        rw [bv64_add_toNat mx 1#64 (by
                            rw [hmxEq,
                            show (1#64 : BitVec 64).toNat = 1 from rfl]; omega),
                          hmxEq, show (1#64 : BitVec 64).toNat = 1 from rfl]
                      change ¬ unit.toNat < (mx + 1#64).toNat at hle; omega
                    have haddM : (array64 (intPtrBnA work unit) bnA1 ⋆
                        array64 (intPtrBnB work unit) bnB1 ⋆
                        array64 (intPtrBnOut work unit) bnOut ⋆
                        (array64 work hdr1 ⋆ array64 (intPtrBnPool work unit) bnPool ⋆ Rrest)) m2 :=
                            by
                      framecalc using hm2
                  fcall hAdd using haddM
                  rename_i bnOut1 m3 hbo1L htnLe hlvAdd
                  ftactic =>
                    have hwm3 := hre hdr1 bnPool bnA1 bnB1 bnOut1 m3 hh1L hbpL (by omega) (by omega)
                      (by omega) (by framecalc using hm)
                    have htnNat : (BitVec.ofNat 64 (limbLenNat (limbsVal (bnA1.take na.toNat) +
                        limbsVal (bnB1.take nb.toNat)))).toNat ≤ unit.toNat := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                    clear hm haddM hm2
                  fcall hPack using hwm3
                  rename_i r hdr' bnPool' m4 hhdr'Eq hpackP hbp1 hbp2 hbpPref
                  fsteps_nogrp
                  tactic =>
                    refine hQ r hdr' bnPool' bnA1 bnB1 bnOut1 m4 hm
                      (fun j h7 h8 h9 _ _ => (hhdr'Eq j h7).trans (hh1Oth j h8 h9))
                      (by rw [← hh17]; exact hbp1) hbp2
                      (by rw [← hh17]; exact hbpPref) fun hr => ?_
                    obtain ⟨hcv', hval'⟩ := hpackP hr
                    refine ⟨hcv', ?_⟩
                    rw [hval', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlvAdd,
                      ← hvalA, ← hvalB, ← hsame]
                    rcases hsa01 with h0 | h1
                    · rw [h0]; simp only [show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte,
                        Int.natCast_add]
                    · rw [h1]; simp only [↓reduceIte, Int.natCast_add, Int.neg_add]
            · intro _ _
              sym =>
                fsteps_nogrp
                · tactic => exact ⟨rfl, by omega⟩
                · tactic => exact ⟨rfl, by omega⟩
        · -- Opposite signs: `sa ≠ sb`
          ftactic =>
            rename_i hnbNe
            have hdiff : sa ≠ sb := hc
            obtain ⟨hnbLe, hsb01, hvalB⟩ := hunpB hnbNe
            let hdr1 := (hdr.set 8 sa).set 9 sb
            have hh1L : hdr1.length = 2048 := by simp [hdr1, hhL]
            have hh17 : hdr1.getD 7 0#64 = hdr.getD 7 0#64 := by
              dsimp only [hdr1]; rw [bv64_getD_set_ne _ _ _ _ (by omega),
                  bv64_getD_set_ne _ _ _ _ (by omega)]
            have hh1Oth : ∀ j, j ≠ 8 → j ≠ 9 → hdr1.getD j 0#64 = hdr.getD j 0#64 := fun j h8 h9 =>
                by
              dsimp only [hdr1]; rw [bv64_getD_set_ne _ _ _ _ (by omega),
                  bv64_getD_set_ne _ _ _ _ (by omega)]
            have hm2 : (array64 work hdr1 ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
                array64 (intPtrBnA work unit) bnA1 ⋆ array64 (intPtrBnB work unit) bnB1 ⋆
                array64 (intPtrBnOut work unit) bnOut ⋆ Rrest) m2 := by
              dsimp only [hdr1]; rw [← hhdrRe sa sb]; framecalc using hm
            clear hm hsepU1
            have hcmpM : (array64 (intPtrBnA work unit) bnA1 ⋆
                array64 (intPtrBnB work unit) bnB1 ⋆
                (array64 work hdr1 ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
                  array64 (intPtrBnOut work unit) bnOut ⋆ Rrest)) m2 := by framecalc using hm2
          fcall hCmp using hcmpM
          ftactic => clear hcmpM
          fsteps_nogrp
          · -- cmp == 0: magnitudes equal, opposite signs -> return 1 (`0`)
            tactic =>
              have heqMag := (cmpResult64_spec (limbsVal (bnA1.take na.toNat))
                (limbsVal (bnB1.take nb.toNat))).1 hc
              refine hQ 1#64 hdr1 bnPool bnA1 bnB1 bnOut m2
                (hre hdr1 bnPool bnA1 bnB1 bnOut m2 hh1L hbpL (by omega) (by omega) hboL hm2)
                (fun j _ h8 h9 _ _ => hh1Oth j h8 h9)
                (by rw [hh17]; exact Nat.le_refl _) (by rw [hh17]; exact hbtopLe) rfl
                fun _ => ⟨Or.inl rfl, ?_⟩
              rw [coefVal_one, ← hvalA, ← hvalB, heqMag]
              rcases hsa01 with h0 | h1 <;> rcases hsb01 with h2 | h3
              · exact absurd (h0.trans h2.symm) hdiff
              · rw [h0, h3]; simp; omega
              · rw [h1, h2]; simp; omega
              · exact absurd (h1.trans h3.symm) hdiff
          · -- cmp > 0: `magB < magA` -> `bn_sub(a, b)` with sign `sa`
            ftactic =>
              have hgtMag : limbsVal (bnB1.take nb.toNat) < limbsVal (bnA1.take na.toNat) :=
                (cmpResult64_spec (limbsVal (bnA1.take na.toNat))
                  (limbsVal (bnB1.take nb.toNat))).2.1
                  (by have := BitVec.slt_iff_toInt_lt.mp hc; simpa using this)
              have hsubM : (array64 (intPtrBnA work unit) bnA1 ⋆
                  array64 (intPtrBnB work unit) bnB1 ⋆
                  array64 (intPtrBnOut work unit) bnOut ⋆
                  (array64 work hdr1 ⋆ array64 (intPtrBnPool work unit) bnPool ⋆ Rrest)) m2 := by
                framecalc using hm2
            fcall hSub using hsubM
            rename_i bnOut1 m3 hbo1L htnLe hlvSub
            ftactic =>
              have hwm3 := hre hdr1 bnPool bnA1 bnB1 bnOut1 m3 hh1L hbpL (by omega) (by omega)
                (by omega) (by framecalc using hm)
              have htnNat : (BitVec.ofNat 64 (limbLenNat (limbsVal (bnA1.take na.toNat) -
                  limbsVal (bnB1.take nb.toNat)))).toNat ≤ unit.toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              clear hm hsubM hm2
            fcall hPack using hwm3
            rename_i r hdr' bnPool' m4 hhdr'Eq hpackP hbp1 hbp2 hbpPref
            fsteps_nogrp
            tactic =>
              refine hQ r hdr' bnPool' bnA1 bnB1 bnOut1 m4 hm
                (fun j h7 h8 h9 _ _ => (hhdr'Eq j h7).trans (hh1Oth j h8 h9))
                (by rw [← hh17]; exact hbp1) hbp2
                (by rw [← hh17]; exact hbpPref) fun hr => ?_
              obtain ⟨hcv', hval'⟩ := hpackP hr
              refine ⟨hcv', ?_⟩
              rw [hval', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlvSub,
                ← hvalA, ← hvalB]
              rcases hsa01 with h0 | h1 <;> rcases hsb01 with h2 | h3
              · exact absurd (h0.trans h2.symm) hdiff
              · rw [h0, h3]; simp only [show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte];
                    omega
              · rw [h1, h2]; simp only [show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte];
                    omega
              · exact absurd (h1.trans h3.symm) hdiff
          · -- cmp < 0: `magA < magB` -> `bn_sub(b, a)` with sign `sb`
            ftactic =>
              rename_i hcmpNe0
              have hltMag : limbsVal (bnA1.take na.toNat) < limbsVal (bnB1.take nb.toNat) := by
                refine (cmpResult64_spec (limbsVal (bnA1.take na.toNat))
                  (limbsVal (bnB1.take nb.toNat))).2.2 hcmpNe0 fun hpos => ?_
                have ht : (0#64 : BitVec 64).slt (cmpResult64 (limbsVal (bnA1.take na.toNat))
                    (limbsVal (bnB1.take nb.toNat))) = true :=
                  BitVec.slt_iff_toInt_lt.mpr (by simpa using hpos)
                have hf : (0#64 : BitVec 64).slt (cmpResult64 (limbsVal (bnA1.take na.toNat))
                    (limbsVal (bnB1.take nb.toNat))) = false := hc
                rw [ht] at hf; exact Bool.noConfusion hf
              have hsubM : (array64 (intPtrBnB work unit) bnB1 ⋆
                  array64 (intPtrBnA work unit) bnA1 ⋆
                  array64 (intPtrBnOut work unit) bnOut ⋆
                  (array64 work hdr1 ⋆ array64 (intPtrBnPool work unit) bnPool ⋆ Rrest)) m2 := by
                framecalc using hm2
            fcall hSub using hsubM
            rename_i bnOut1 m3 hbo1L htnLe hlvSub
            ftactic =>
              have hwm3 := hre hdr1 bnPool bnA1 bnB1 bnOut1 m3 hh1L hbpL (by omega) (by omega)
                (by omega) (by framecalc using hm)
              have htnNat : (BitVec.ofNat 64 (limbLenNat (limbsVal (bnB1.take nb.toNat) -
                  limbsVal (bnA1.take na.toNat)))).toNat ≤ unit.toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              clear hm hsubM hm2
            fcall hPack using hwm3
            rename_i r hdr' bnPool' m4 hhdr'Eq hpackP hbp1 hbp2 hbpPref
            fsteps_nogrp
            tactic =>
              refine hQ r hdr' bnPool' bnA1 bnB1 bnOut1 m4 hm
                (fun j h7 h8 h9 _ _ => (hhdr'Eq j h7).trans (hh1Oth j h8 h9))
                (by rw [← hh17]; exact hbp1) hbp2
                (by rw [← hh17]; exact hbpPref) fun hr => ?_
              obtain ⟨hcv', hval'⟩ := hpackP hr
              refine ⟨hcv', ?_⟩
              rw [hval', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlvSub,
                ← hvalA, ← hvalB]
              rcases hsa01 with h0 | h1 <;> rcases hsb01 with h2 | h3
              · exact absurd (h0.trans h2.symm) hdiff
              · rw [h0, h3]; simp only [show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte];
                    omega
              · rw [h1, h2]; simp only [show (0#64 : BitVec 64) ≠ 1#64 from by decide, ↓reduceIte];
                    omega
              · exact absurd (h1.trans h3.symm) hdiff
  · -- Fast path `if ((a & 1) != 0 && (b & 1) != 0) { ... }`
    intro _ hJ
    sym =>
      fsteps_nogrp
      · tactic =>
          rename_i haOdd hbOdd hgeLo
          have ha1 : (a &&& 1#64) = 1#64 := by
            rcases bv64_and1_eq_zero_or_one a with h0 | h1; exact absurd h0 haOdd; exact h1
          have hb1 : (b &&& 1#64) = 1#64 := by
            rcases bv64_and1_eq_zero_or_one b with h0 | h1; exact absurd h0 hbOdd; exact h1
          have hrga := bv64_toInt_small_range a
          have hrgb := bv64_toInt_small_range b
          have hsum := bv64_add_toInt_eq (a.sshiftRight 1) (b.sshiftRight 1)
            hrga.1 hrga.2 hrgb.1 hrgb.2
          have hlo : -(2 ^ 62 : Int) ≤ (a.sshiftRight 1 + b.sshiftRight 1).toInt := by
            have := BitVec.sle_iff_toInt_le.mp hgeLo
            simpa [show (-4611686018427387904#64 : BitVec 64).toInt =
                -(2 ^ 62 : Int) from rfl] using this
          have hhi : (a.sshiftRight 1 + b.sshiftRight 1).toInt < (2 ^ 62 : Int) := by
            have := BitVec.slt_iff_toInt_lt.mp hc
            simpa [show (4611686018427387904#64 : BitVec 64).toInt =
                (2 ^ 62 : Int) from rfl] using this
          refine hQ _ hdr bnPool bnA bnB bnOut mem hm (fun _ _ _ _ _ _ => rfl)
            (Nat.le_refl _) hbtopLe rfl fun _ => ?_
          have hsmall := coefVal_small_tag bnPool (hdr.getD 7 0#64).toNat
            (a.sshiftRight 1 + b.sshiftRight 1).toInt hlo hhi
          rw [bv64_ofInt_toInt] at hsmall
          refine ⟨hsmall.1, ?_⟩
          unfold coefVal; simp only [ha1, hb1, ↓reduceIte, ← hsum]; exact hsmall.2
      · tactic => rfl
      · tactic => rfl
      · tactic => rfl
      · tactic => rfl

/-- `crp_int_mul` satisfies `intMulSpec`. -/
public theorem crp_int_mul_wp (Γ : Env)
    (hUnpack : Γ.Has "crp_bn_unpack" intBnUnpackSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hPack : Γ.Has "crp_bn_pack" intBnPackSpec) :
    ∀ xs m Q X, intMulSpec xs m Q X → Func.wp Γ crp_int_mul_body xs m Q X := by
  rintro ⟨work, unit, a, b, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tm, tc, tmpM, tmpC, ix, ix2, bnPool, bnA, bnB, bnOut, R,
      hm, hbtop1, hbtopLe, hva, hvb, hQ⟩
  unfold Func.wp crp_int_mul_body
  sym =>
    fsteps_nogrp
    · -- `a == 1`: return 1
      tactic =>
        have ha1 : a = 1#64 := hc
        refine hQ 1#64 hdr bnPool bnA bnB bnOut mem hm (fun _ _ _ _ _ _ => rfl)
          (Nat.le_refl _) hbtopLe rfl fun _ => ⟨Or.inl rfl, ?_⟩
        rw [ha1, coefVal_one]; simp
    · -- `b == 1`: return 1
      tactic =>
        have hb1 : b = 1#64 := hc
        refine hQ 1#64 hdr bnPool bnA bnB bnOut mem hm (fun _ _ _ _ _ _ => rfl)
          (Nat.le_refl _) hbtopLe rfl fun _ => ⟨Or.inl rfl, ?_⟩
        rw [hb1, coefVal_one]; simp
    · -- After `if (a == 1 || b == 1)`: join for small `i32` fast path
      tactic =>
        refine wp_join_group (ts := []) (fun _ mJ => mJ = mem) ?_ ?_
        · -- Slow BigNum path
          intro _ _ mJ hmJ; cases hmJ
          obtain ⟨hhL, hbpL, hbaL, hbbL, hboL, hu64, hu58, Rrest, hsep, hre⟩ :=
            intWorkMem_split_bnOps hm
          clear hm
          obtain ⟨Rhdr, hhdrEq, hhdrRe⟩ := hdr_split_cell89 (work := work) hhL
          have hsepU0 : (array64 (intPtrBnPool work unit) bnPool ⋆
              array64 (intPtrBnA work unit) bnA ⋆ cell64 (work + 64#64) (hdr.getD 8 0#64) ⋆
              (cell64 (work + 72#64) (hdr.getD 9 0#64) ⋆ Rhdr ⋆
                array64 (intPtrBnB work unit) bnB ⋆ array64 (intPtrBnOut work unit) bnOut ⋆
                Rrest)) mem := by
            rw [hhdrEq] at hsep; framecalc using hsep
          clear hsep
          sym =>
            fsteps_nogrp
            fcall hUnpack using hsepU0
            rename_i na bnA1 sa m1 hbnA1L hunpA
            fsteps_nogrp
            · tactic =>
                have hm1 : (array64 work ((hdr.set 8 sa).set 9 (hdr.getD 9 0#64)) ⋆
                    array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA1 ⋆
                    array64 (intPtrBnB work unit) bnB ⋆ array64 (intPtrBnOut work unit) bnOut ⋆
                    Rrest) m1 := by
                  rw [← hhdrRe sa (hdr.getD 9 0#64)]; framecalc using hm
                refine hQ 0#64 _ bnPool bnA1 bnB bnOut m1
                  (hre _ bnPool bnA1 bnB bnOut m1 (by simp [hhL]) hbpL (by omega) hbbL hboL hm1)
                  (fun j _ h8 h9 _ _ => by
                      rw [bv64_getD_set_ne _ _ _ _ (by omega),
                      bv64_getD_set_ne _ _ _ _ (by omega)])
                  (by rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)];
                      exact Nat.le_refl _)
                  (by rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_ne _ _ _ _ (by omega)];
                      exact hbtopLe)
                  rfl (fun h => absurd rfl h)
            · ftactic =>
                obtain ⟨hnaLe, hsa01, hvalA⟩ := hunpA hc
                have hsepU1 : (array64 (intPtrBnPool work unit) bnPool ⋆
                    array64 (intPtrBnB work unit) bnB ⋆ cell64 (work + 72#64) (hdr.getD 9 0#64) ⋆
                    (cell64 (work + 64#64) sa ⋆ Rhdr ⋆ array64 (intPtrBnA work unit) bnA1 ⋆
                      array64 (intPtrBnOut work unit) bnOut ⋆ Rrest)) m1 := by framecalc using hm
                clear hm hsepU0
              fcall hUnpack using hsepU1
              rename_i nb bnB1 sb m2 hbnB1L hunpB
              fsteps_nogrp
              · tactic =>
                  have hm2 : (array64 work ((hdr.set 8 sa).set 9 sb) ⋆
                      array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA1 ⋆
                      array64 (intPtrBnB work unit) bnB1 ⋆ array64 (intPtrBnOut work unit) bnOut ⋆
                      Rrest) m2 := by
                    rw [← hhdrRe sa sb]; framecalc using hm
                  refine hQ 0#64 _ bnPool bnA1 bnB1 bnOut m2
                    (hre _ bnPool bnA1 bnB1 bnOut m2 (by simp [hhL]) hbpL (by omega)
                        (by omega) hboL hm2)
                    (fun j _ h8 h9 _ _ => by
                        rw [bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_ne _ _ _ _ (by omega)])
                    (by rw [bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_ne _ _ _ _ (by omega)]; exact Nat.le_refl _)
                    (by rw [bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_ne _ _ _ _ (by omega)]; exact hbtopLe)
                    rfl (fun h => absurd rfl h)
              · tactic =>
                  have hm2 : (array64 work ((hdr.set 8 sa).set 9 sb) ⋆
                      array64 (intPtrBnPool work unit) bnPool ⋆ array64 (intPtrBnA work unit) bnA1 ⋆
                      array64 (intPtrBnB work unit) bnB1 ⋆ array64 (intPtrBnOut work unit) bnOut ⋆
                      Rrest) m2 := by
                    rw [← hhdrRe sa sb]; framecalc using hm
                  refine hQ 0#64 _ bnPool bnA1 bnB1 bnOut m2
                    (hre _ bnPool bnA1 bnB1 bnOut m2 (by simp [hhL]) hbpL (by omega)
                        (by omega) hboL hm2)
                    (fun j _ h8 h9 _ _ => by
                        rw [bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_ne _ _ _ _ (by omega)])
                    (by rw [bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_ne _ _ _ _ (by omega)]; exact Nat.le_refl _)
                    (by rw [bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_ne _ _ _ _ (by omega)]; exact hbtopLe)
                    rfl (fun h => absurd rfl h)
              · ftactic =>
                  rename_i hnbNe _
                  obtain ⟨hnbLe, hsb01, hvalB⟩ := hunpB hnbNe
                  let hdr1 := (hdr.set 8 sa).set 9 sb
                  have hh1L : hdr1.length = 2048 := by simp [hdr1, hhL]
                  have hh17 : hdr1.getD 7 0#64 = hdr.getD 7 0#64 := by
                    dsimp only [hdr1]; rw [bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_ne _ _ _ _ (by omega)]
                  have hh1Oth : ∀ j, j ≠ 8 → j ≠ 9 → hdr1.getD j 0#64 = hdr.getD j 0#64 :=
                      fun j h8 h9 => by
                    dsimp only [hdr1]; rw [bv64_getD_set_ne _ _ _ _ (by omega),
                        bv64_getD_set_ne _ _ _ _ (by omega)]
                  have hm2 : (array64 work hdr1 ⋆ array64 (intPtrBnPool work unit) bnPool ⋆
                      array64 (intPtrBnA work unit) bnA1 ⋆ array64 (intPtrBnB work unit) bnB1 ⋆
                      array64 (intPtrBnOut work unit) bnOut ⋆ Rrest) m2 := by
                    dsimp only [hdr1]; rw [← hhdrRe sa sb]; framecalc using hm
                  clear hm hsepU1
                  have hnabLe : na.toNat + nb.toNat ≤ unit.toNat := by
                    have hsub : (unit - na).toNat = unit.toNat - na.toNat :=
                      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hnaLe)
                    have hle : ¬ (unit - na).toNat < nb.toNat := by
                      simpa only [BitVec.toNat_sub] using hc
                    omega
                  have hmulM : (array64 (intPtrBnA work unit) bnA1 ⋆
                      array64 (intPtrBnB work unit) bnB1 ⋆
                      array64 (intPtrBnOut work unit) bnOut ⋆
                      (array64 work hdr1 ⋆ array64 (intPtrBnPool work unit) bnPool ⋆ Rrest)) m2 :=
                          by
                    framecalc using hm2
                fcall hMul using hmulM
                rename_i bnOut1 m3 hbo1L htnLe hlvMul
                fsteps_nogrp
                ftactic =>
                  have hwm3 := hre hdr1 bnPool bnA1 bnB1 bnOut1 m3 hh1L hbpL (by omega) (by omega)
                    (by omega) (by framecalc using hm)
                  have hh18 : hdr1[64 / 8]'(by omega) = sa := by
                    rw [bv64_getElem_getD0 hdr1 (by omega) rfl]; dsimp only [hdr1]
                    rw [bv64_getD_set_ne _ _ _ _ (by omega), bv64_getD_set_self _ _ _ (by omega)]
                  have hh19 : hdr1[72 / 8]'(by omega) = sb := by
                    rw [bv64_getElem_getD0 hdr1 (by omega) rfl]; dsimp only [hdr1]
                    rw [bv64_getD_set_self _ _ _ (by simp [hhL])]
                  have hxor01 : (hdr1[64 / 8]'(by omega) ^^^ hdr1[72 / 8]'(by omega)) = 0#64 ∨
                      (hdr1[64 / 8]'(by omega) ^^^ hdr1[72 / 8]'(by omega)) = 1#64 := by
                    rw [hh18, hh19]
                    rcases hsa01 with h0 | h1 <;> rcases hsb01 with h2 | h3
                    · left; rw [h0, h2]; decide
                    · right; rw [h0, h3]; decide
                    · right; rw [h1, h2]; decide
                    · left; rw [h1, h3]; decide
                  have htnNat : (BitVec.ofNat 64 (limbLenNat (limbsVal (bnA1.take na.toNat) *
                      limbsVal (bnB1.take nb.toNat)))).toNat ≤ unit.toNat := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                  clear hm hmulM hm2
                fcall hPack using hwm3
                rename_i r hdr' bnPool' m4 hhdr'Eq hpackP hbp1 hbp2 hbpPref
                fsteps_nogrp
                tactic =>
                  refine hQ r hdr' bnPool' bnA1 bnB1 bnOut1 m4 hm
                    (fun j h7 h8 h9 _ _ => (hhdr'Eq j h7).trans (hh1Oth j h8 h9))
                    (by rw [← hh17]; exact hbp1) hbp2
                    (by rw [← hh17]; exact hbpPref) fun hr => ?_
                  obtain ⟨hcv', hval'⟩ := hpackP hr
                  refine ⟨hcv', ?_⟩
                  rw [hval', hh18, hh19, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                    hlvMul, ← hvalA, ← hvalB]
                  rcases hsa01 with h0 | h1 <;> rcases hsb01 with h2 | h3
                  · rw [h0, h2]; simp [Int.natCast_mul]
                  · rw [h0, h3, show (0#64 ^^^ 1#64 : BitVec 64) = 1#64 from rfl]
                    simp [Int.natCast_mul, Int.mul_neg]
                  · rw [h1, h2, show (1#64 ^^^ 0#64 : BitVec 64) = 1#64 from rfl]
                    simp [Int.natCast_mul, Int.neg_mul]
                  · rw [h1, h3, show (1#64 ^^^ 1#64 : BitVec 64) = 0#64 from rfl]
                    simp [Int.natCast_mul, Int.neg_mul, Int.mul_neg]
        · -- Fast `i32 × i32` path
          intro _ hJ
          sym =>
            fsteps_nogrp
            · tactic =>
                rename_i haOdd hbOdd haLo haHi hbLo
                have ha1 : (a &&& 1#64) = 1#64 := by
                  rcases bv64_and1_eq_zero_or_one a with h0 | h1; exact absurd h0 haOdd; exact h1
                have hb1 : (b &&& 1#64) = 1#64 := by
                  rcases bv64_and1_eq_zero_or_one b with h0 | h1; exact absurd h0 hbOdd; exact h1
                have haGt : -(2 ^ 31 : Int) < (a.sshiftRight 1).toInt := by
                  have := BitVec.slt_iff_toInt_lt.mp haLo
                  simpa [show (-2147483648#64 : BitVec 64).toInt =
                      -(2 ^ 31 : Int) from rfl] using this
                have haLt : (a.sshiftRight 1).toInt < (2 ^ 31 : Int) := by
                  have := BitVec.slt_iff_toInt_lt.mp haHi
                  simpa [show (2147483648#64 : BitVec 64).toInt =
                      (2 ^ 31 : Int) from rfl] using this
                have hbGt : -(2 ^ 31 : Int) < (b.sshiftRight 1).toInt := by
                  have := BitVec.slt_iff_toInt_lt.mp hbLo
                  simpa [show (-2147483648#64 : BitVec 64).toInt =
                      -(2 ^ 31 : Int) from rfl] using this
                have hbLt : (b.sshiftRight 1).toInt < (2 ^ 31 : Int) := by
                  have := BitVec.slt_iff_toInt_lt.mp hc
                  simpa [show (2147483648#64 : BitVec 64).toInt =
                      (2 ^ 31 : Int) from rfl] using this
                obtain ⟨hmulEq, hlo, hhi⟩ := bv64_mul_toInt_eq (a.sshiftRight 1) (b.sshiftRight 1)
                  haGt haLt hbGt hbLt
                refine hQ _ hdr bnPool bnA bnB bnOut mem hm (fun _ _ _ _ _ _ => rfl)
                  (Nat.le_refl _) hbtopLe rfl fun _ => ?_
                have hsmall := coefVal_small_tag bnPool (hdr.getD 7 0#64).toNat
                  ((a.sshiftRight 1 * b.sshiftRight 1).toInt) (by rw [hmulEq]; exact hlo)
                  (by rw [hmulEq]; exact hhi)
                rw [bv64_ofInt_toInt] at hsmall
                refine ⟨hsmall.1, ?_⟩
                unfold coefVal; simp only [ha1, hb1, ↓reduceIte, ← hmulEq]; exact hsmall.2
            · tactic => rfl
            · tactic => rfl
            · tactic => rfl
            · tactic => rfl
            · tactic => rfl
            · tactic => rfl

end LeanQbe.T.Examples.GrindCheckers.CommRing
