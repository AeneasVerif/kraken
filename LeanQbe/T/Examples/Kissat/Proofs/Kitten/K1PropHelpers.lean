/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_propagate
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc Helpers for `kitten_propagate` (`Proofs.Kitten.K1PropHelpers`)

Contains `K1PropMem`, `k1PropHdrState`, `K1PropStateInv`, pure binary/non-binary conflict &
unit-assign preservations, `k1_prop_commit`, `k1_prop_commit_dt`, `k1_prop_tail_commit`,
`k1_prop_assign`, `k1_prop_assign_or_call`, and `k1_prop_scan`
(`0` `Proof.*` imports, `0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. `K1PropMem` View & Separation Pullers -/

@[expose, reducible] public noncomputable def k1PropHdrState (prop0 hdrTe : BitVec 32)
    (ks : KittenState) : KittenState :=
  { ks with prop := prop0, trl_end := hdrTe }

@[expose, reducible] public def K1PropMem (E : KittenSub) (kPtr : BitVec 64)
    (ksHdr ks : KittenState) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ksHdr) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
            (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                  (kittenInterleave ks.wnext ks.wblit) ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                            (kittenPropRest E kPtr ks ⋆ R)))))))))))))

public theorem k1p_pull1 {A0 A1 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ R)) = (A1 ⋆ (A0 ⋆ R)) := by
  rw [← sep_assoc, sep_comm A0 A1, sep_assoc]

public theorem k1p_pull2 {A0 A1 A2 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ R))) = (A2 ⋆ (A0 ⋆ (A1 ⋆ R))) := by
  rw [k1p_pull1 (A0 := A1), k1p_pull1]

public theorem k1p_pull3 {A0 A1 A2 A3 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R)))) = (A3 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ R)))) := by
  rw [k1p_pull2 (A0 := A1), k1p_pull1]

private theorem k1p_pull4 {A0 A1 A2 A3 A4 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R))))) = (A4 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R))))) := by
  rw [k1p_pull2 (A0 := A2), k1p_pull2]

public theorem k1p_pull5 {A0 A1 A2 A3 A4 A5 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R)))))) =
      (A5 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R)))))) := by
  rw [k1p_pull3 (A0 := A2), k1p_pull2]

public theorem k1p_pull6 {A0 A1 A2 A3 A4 A5 A6 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R))))))) =
      (A6 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R))))))) := by
  rw [k1p_pull3 (A0 := A3), k1p_pull3]

public theorem k1p_pull7 {A0 A1 A2 A3 A4 A5 A6 A7 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R)))))))) =
      (A7 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R)))))))) := by
  rw [k1p_pull4 (A0 := A3), k1p_pull3]

public theorem k1p_pull8 {A0 A1 A2 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A8 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R))))))))) := by
  rw [k1p_pull4 (A0 := A4), k1p_pull4]

public theorem k1p_pull10 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ R))))))))))) =
      (A10 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ R))))))))))) := by
  rw [k1p_pull5 (A0 := A5), k1p_pull5]

public theorem k1p_pull12 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆
      (A10 ⋆ (A11 ⋆ (A12 ⋆ R))))))))))))) =
      (A12 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆
        (A9 ⋆ (A10 ⋆ (A11 ⋆ R))))))))))))) := by
  rw [k1p_pull6 (A0 := A6), k1p_pull6]

public theorem k1p_pull_wh_wl_wt {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ R))))))))))) =
      (A6 ⋆ (A7 ⋆ (A10 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A8 ⋆ (A9 ⋆ R))))))))))) := by
  rw [k1p_pull10, k1p_pull8, k1p_pull8]

public theorem kittenMem_eq_prop_fr (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) :
    (kittenMem E kPtr ks ⋆ R) = K1PropMem E kPtr ks ks R := by
  rw [kittenMem_eq_prop, sep_assoc]
  unfold K1PropMem; simp only [sep_assoc]

/-! ## 2. `K1PropStateInv`, Watch Cursor Assign Cast & Pure Clauses/Conflict Lemmas -/

public structure K1PropStateInv (E : KittenSub) (P : (Nat → Bool) → Prop)
    (ks0 : KittenState) (prop te : BitVec 32) (ks : KittenState) : Prop where
  inv : KittenInv E.cap P ks
  mv_eq : ks.max_v = E.mv32
  sync : KittenTrailSynced ks
  pres : KittenPropPreserved ks0 ks
  tail : kittenTailEq E.cap ks0 ks
  prop_le : prop.toNat ≤ ks.trl_end.toNat
  prop0_le : ks0.prop.toNat ≤ ks0.trl_end.toNat
  te_eq : ks.trl_end = te
  te_ge : ks0.trl_end.toNat ≤ ks.trl_end.toNat
  old_trl : ∀ i < ks0.trl_end.toNat,
    ks.trl[i]? = ks0.trl[i]? ∧
    ks.lvlArr[(ks0.trl[i]?.getD 0#32).toNat / 2]? =
      ks0.lvlArr[(ks0.trl[i]?.getD 0#32).toNat / 2]? ∧
    ks.rsn[(ks0.trl[i]?.getD 0#32).toNat / 2]? =
      ks0.rsn[(ks0.trl[i]?.getD 0#32).toNat / 2]?
  new_trl : ∀ i, ks0.trl_end.toNat ≤ i → i < ks.trl_end.toNat →
    ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 = ks0.lvl ∧
    ks.rsn[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 ≠ 0xFFFFFFFF#32

public theorem K1PropStateInv.init {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32) (hsync : KittenTrailSynced ks) :
    K1PropStateInv E P ks ks.prop ks.trl_end ks :=
  ⟨hinv, hmv, hsync, kittenPropPreserved_refl ks, kittenTailEq_refl E.cap ks,
   hinv.assign.prop_le, hinv.assign.prop_le, rfl, Nat.le_refl _,
   fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

public theorem K1PropStateInv.reloc {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 ks ks' : KittenState} {prop te : BitVec 32}
    (h : K1PropStateInv E P ks0 prop te ks)
    (hinv' : KittenInv E.cap P ks')
    (hmv' : ks'.max_v = E.mv32)
    (hsync' : KittenTrailSynced ks')
    (hpres' : KittenPropPreserved ks ks')
    (htl' : kittenTailEq E.cap ks ks')
    (h_te : ks'.trl_end = ks.trl_end)
    (h_trl : ks'.trl = ks.trl)
    (h_lvl : ks'.lvlArr = ks.lvlArr)
    (h_rsn : ks'.rsn = ks.rsn) :
    K1PropStateInv E P ks0 prop te ks' :=
  ⟨hinv', hmv', hsync', kittenPropPreserved_trans h.pres hpres',
   kittenTailEq_trans h.tail htl', h_te ▸ h.prop_le, h.prop0_le,
   h_te.trans h.te_eq,
   h_te ▸ h.te_ge, fun i hi => by rw [h_trl, h_lvl, h_rsn]; exact h.old_trl i hi,
   fun i h1 h2 => by rw [h_trl, h_lvl, h_rsn]; exact h.new_trl i h1 (h_te ▸ h2)⟩

public theorem K1PropStateInv.assign {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 ks : KittenState} {prop te lit rsn : BitVec 32}
    (h : K1PropStateInv E P ks0 prop te ks)
    (hE : E.Valid)
    (hlit : lit.toNat < 2 * ks.nv.toNat)
    (hun : ks.vals[lit.toNat]? = some 0#8)
    (hlvl0 : ks.lvl = 0#32 → kittenSemEntails P [lit.toNat])
    (hdec : 0 < ks.lvl.toNat → rsn = 0xFFFFFFFF#32 →
      ∀ i < ks.trl_end.toNat, ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 ≠ ks.lvl)
    (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    (hrsn_ok : rsn.toNat < ks.nc.toNat ∧ lit.toNat ∈ kittenClauseLits ks rsn.toNat ∧
      ∀ x ∈ kittenClauseLits ks rsn.toNat, x ≠ lit.toNat →
        ∃ j < ks.trl_end.toNat, (ks.trl[j]?.getD 0#32).toNat = x ^^^ 1) :
    let ks' := kittenAssignStep ks lit rsn
    K1PropStateInv E P ks0 prop ks'.trl_end ks' := by
  intro ks'
  have hsh := kittenInv_shapes_at hE h.inv h.mv_eq
  have hnv := (kittenInv_clauses_at hE h.inv h.mv_eq).nv_le
  obtain ⟨hinv', hsync'⟩ := kittenAssignStep_preserves_inv hE.1 h.inv h.sync hlit hun hlvl0 hdec
    (Or.inr hrsn_ok)
  have hte_lt := kitten_trl_end_lt_of_unassigned hsh hnv h.inv.assign hlit (by simp [hun])
  have hun_pos : 0 < ks.unass.toNat := by have := h.inv.assign.unass_eq; omega
  have he_te : ks'.trl_end.toNat = ks.trl_end.toNat + 1 := by
    dsimp only [ks', kittenAssignStep]; bv_omega
  have hpres' : KittenPropPreserved ks ks' :=
    ⟨rfl, Nat.le_refl _, rfl, rfl, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have htl' := kittenTailEq_of_assignStep (L := E.cap) lit rsn hlit
  have hv_eq : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := (k1_bv32_div2_lt hlit).1
  have hnot_trl : ∀ i < ks.trl_end.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 :=
    fun i hi heq => by
      have := (h.inv.assign.vals_nz_iff_trl lit.toNat hlit).mpr ⟨i, hi, heq⟩
      simp [hun] at this
  have hprop_le := h.prop_le
  have hte_ge := h.te_ge
  refine ⟨hinv', h.mv_eq, hsync',
    kittenPropPreserved_trans h.pres hpres',
    kittenTailEq_trans h.tail htl', by omega, h.prop0_le, rfl, by omega,
    fun i hi => ?_, fun i h1 h2 => ?_⟩
  · have hi_ks : i < ks.trl_end.toNat := Nat.lt_of_lt_of_le hi hte_ge
    have hne := hnot_trl i hi_ks
    have h0 := h.old_trl i hi
    have htrl0 : (ks0.trl[i]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 := by
      change ((ks0.trl[i]?.getD 0#32).toNat) / 2 ≠ lit.toNat / 2
      rw [h0.1] at hne; exact hne
    dsimp only [ks', kittenAssignStep]
    rw [List.getElem?_set_ne (by omega), hv_eq, List.getElem?_set_ne htrl0.symm,
      List.getElem?_set_ne htrl0.symm]
    exact h0
  · rw [he_te] at h2
    by_cases hie : i = ks.trl_end.toNat
    · subst hie
      have hlen : ks.trl_end.toNat < ks.trl.length := by rw [hsh.trl_len]; omega
      have hlen_l : lit.toNat / 2 < ks.lvlArr.length := by rw [hsh.lvlArr_len]; omega
      have hlen_r : lit.toNat / 2 < ks.rsn.length := by rw [hsh.rsn_len]; omega
      dsimp only [ks', kittenAssignStep]
      rw [List.getElem?_set_self hlen, Option.getD_some, hv_eq,
        List.getElem?_set_self hlen_l, Option.getD_some,
        List.getElem?_set_self hlen_r, Option.getD_some]
      exact ⟨h.pres.lvl, hrsn_ne⟩
    · have hi_lt : i < ks.trl_end.toNat := by omega
      have hne := hnot_trl i hi_lt
      have htr_i : ks'.trl[i]? = ks.trl[i]? := List.getElem?_set_ne (by omega)
      dsimp only [ks', kittenAssignStep] at htr_i ⊢
      rw [htr_i, hv_eq, List.getElem?_set_ne hne.symm, List.getElem?_set_ne hne.symm]
      exact h.new_trl i h1 hi_lt

public theorem K1PropStateInv.of_assign_post {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 ks ks' : KittenState} {prop te lit rsn : BitVec 32}
    (h : K1PropStateInv E P ks0 prop te ks)
    (hE : E.Valid) (hlit : lit.toNat < 2 * ks.nv.toNat) (hun : ks.vals[lit.toNat]? = some 0#8)
    (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    (hpost : KittenAssignPost E P { ks with prop := ks0.prop } ks' lit rsn) :
    K1PropStateInv E P ks0 prop ks'.trl_end ks' := by
  have hsh := kittenInv_shapes_at hE h.inv h.mv_eq
  have hnv := (kittenInv_clauses_at hE h.inv h.mv_eq).nv_le
  have hte_lt := kitten_trl_end_lt_of_unassigned hsh hnv h.inv.assign hlit (by simp [hun])
  have he_te : ks'.trl_end.toNat = ks.trl_end.toNat + 1 := by
    rw [hpost.te_eq]; change (ks.trl_end + 1#32).toNat = ks.trl_end.toNat + 1; bv_omega
  have hv_eq : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := (k1_bv32_div2_lt hlit).1
  have hnot_trl : ∀ i < ks.trl_end.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 :=
    fun i hi heq => by
      have := (h.inv.assign.vals_nz_iff_trl lit.toNat hlit).mpr ⟨i, hi, heq⟩
      simp [hun] at this
  have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by rw [hsh.trl_len]; omega
  have hprop_le := h.prop_le
  have hte_ge := h.te_ge
  have hpres_cast : KittenPropPreserved ks ks' :=
    ⟨hpost.prop_pres.nv, hpost.prop_pres.nc_ge, hpost.prop_pres.lvl, hpost.prop_pres.incons,
     hpost.prop_pres.alen_ge, hpost.prop_pres.lvl_pos_unchanged, hpost.prop_pres.acap,
     hpost.prop_pres.nassump, hpost.prop_pres.status, hpost.prop_pres.openCnt,
     hpost.prop_pres.max_v, hpost.prop_pres.max_orig, hpost.prop_pres.max_cl,
     hpost.prop_pres.neq, hpost.prop_pres.assump⟩
  have htl_cast : kittenTailEq E.cap ks ks' := hpost.tail
  refine ⟨hpost.inv, hpres_cast.max_v.trans h.mv_eq, hpost.sync,
    kittenPropPreserved_trans h.pres hpres_cast, kittenTailEq_trans h.tail htl_cast,
    by omega, h.prop0_le, rfl, by omega, fun i hi => ?_, fun i h1 h2 => ?_⟩
  · have hi_ks : i < ks.trl_end.toNat := Nat.lt_of_lt_of_le hi hte_ge
    have h0 := h.old_trl i hi
    have hne := hnot_trl i hi_ks
    have hv_lt : (ks0.trl[i]?.getD 0#32).toNat / 2 < ks.nv.toNat := by
      have hm := h.inv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hi_ks htrl_len)
      rw [h0.1] at hm; omega
    have htrl0 : (ks0.trl[i]?.getD 0#32).toNat / 2 ≠ (lit >>> 1).toNat := by
      rw [hv_eq]; change ((ks0.trl[i]?.getD 0#32).toNat) / 2 ≠ lit.toNat / 2
      rw [h0.1] at hne; exact hne
    exact ⟨(hpost.trl_old i hi_ks).trans h0.1,
      (hpost.lvl_old _ hv_lt htrl0).trans h0.2.1,
      (hpost.rsn_old _ hv_lt htrl0).trans h0.2.2⟩
  · rw [he_te] at h2
    by_cases hie : i = ks.trl_end.toNat
    · subst hie
      have htn : ks'.trl[ks.trl_end.toNat]? = some lit := hpost.trl_new
      rw [htn, Option.getD_some, ← hv_eq, hpost.lvl_new, Option.getD_some]
      exact ⟨h.pres.lvl, hpost.rsn_new_ne hrsn_ne⟩
    · have hi_lt : i < ks.trl_end.toNat := by omega
      have hti := hpost.trl_old i hi_lt
      have hne := hnot_trl i hi_lt
      have hv_lt : (ks.trl[i]?.getD 0#32).toNat / 2 < ks.nv.toNat := by
        have hm := h.inv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hi_lt htrl_len); omega
      have hne' : (ks.trl[i]?.getD 0#32).toNat / 2 ≠ (lit >>> 1).toNat := by rw [hv_eq]; exact hne
      rw [hti, hpost.lvl_old _ hv_lt hne', hpost.rsn_old _ hv_lt hne']
      exact h.new_trl i h1 hi_lt

private theorem k1_prop_hdr_commit {ksW : KittenState}
    (prop0 hdrTe prop te tk' : BitVec 32)
    (hte : ksW.trl_end = te) :
    (((kittenHdrWords (k1PropHdrState prop0 hdrTe ksW)).set (12 / 4) prop).set
      (16 / 4) te).set (44 / 4) tk' =
      kittenHdrWords { ksW with prop := prop, ticks := tk' } := by
  cases ksW; simp_all [kittenHdrWords]

private theorem k1_prop_hdr_sync_assign {ksW : KittenState}
    (prop0 hdrTe te : BitVec 32)
    (hte : ksW.trl_end = te) :
    (kittenHdrWords (k1PropHdrState prop0 hdrTe ksW)).set (16 / 4) te =
      kittenHdrWords { ksW with prop := prop0 } := by
  cases ksW; simp_all [kittenHdrWords]

private theorem k1_prop_hdr_unass_set {ksW : KittenState}
    (prop0 hdrTe un' : BitVec 32) :
    (kittenHdrWords (k1PropHdrState prop0 hdrTe ksW)).set (20 / 4) un' =
      kittenHdrWords (k1PropHdrState prop0 hdrTe { ksW with unass := un' }) := by
  cases ksW; rfl

public theorem k1_prop_post_of {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 ksW : KittenState} {prop te tk' confl : BitVec 32}
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop te ksW)
    (hno : confl = 0xFFFFFFFF#32 → prop = te)
    (hco : confl ≠ 0xFFFFFFFF#32 →
      confl.toNat < ksW.nc.toNat ∧
      ∀ l ∈ kittenClauseLits ksW confl.toNat, ksW.vals[l]? = some 2#8) :
    KittenPropagatePost E P ks0 { ksW with prop := prop, ticks := tk' } confl := by
  let ks' : KittenState := { ksW with prop := prop, ticks := tk' }
  have hpres' : KittenPropPreserved ks0 ks' :=
    ⟨hsi.pres.nv, hsi.pres.nc_ge, hsi.pres.lvl, hsi.pres.incons, hsi.pres.alen_ge,
     hsi.pres.lvl_pos_unchanged, hsi.pres.acap, hsi.pres.nassump, hsi.pres.status,
     hsi.pres.openCnt, hsi.pres.max_v, hsi.pres.max_orig, hsi.pres.max_cl, hsi.pres.neq,
     hsi.pres.assump⟩
  have hshW := kittenInv_shapes_at hE hsi.inv hsi.mv_eq
  have hclW := kittenInv_clauses_at hE hsi.inv hsi.mv_eq
  have hinv' : KittenInv E.cap P ks' :=
    kittenInv_of_sub hE { hshW with } (kittenClausesOk_cast hclW) hsi.inv.watches
      { hsi.inv.assign with prop_le := hsi.prop_le } hsi.inv.reasons
  have hsync' : KittenTrailSynced ks' := kittenTrailSynced_cast hsi.sync
  have htl' : kittenTailEq E.cap ks0 ks' :=
    kittenTailEq_trans hsi.tail
      ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  refine ⟨hinv', hsync', hpres', htl', hsi.te_ge, hsi.old_trl, hsi.new_trl, ?_, ?_⟩
  · intro hc; change prop = ksW.trl_end; rw [hsi.te_eq]; exact hno hc
  · intro hc; exact hco hc

private theorem k1_prop_cursor_of_assign {ks : KittenState} {l : Nat}
    {chains : List (List Nat)} {wslot : Nat → Nat} {done todo : List Nat}
    {prev w lit rsn : BitVec 32}
    (hwc : K1WChainCursor ks l chains wslot done todo prev w) :
    K1WChainCursor (kittenAssignStep ks lit rsn) l chains wslot done todo prev w :=
  ⟨hwc.len_eq, hwc.nodup, hwc.wslot_sum, hwc.chain_l, hwc.chains_wc, hwc.chains_bnd,
   hwc.tail_wc, hwc.prev_rel⟩

private theorem k1_prop_cursor_of_assign_post {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks ks' : KittenState} {l : Nat} {chains : List (List Nat)} {wslot : Nat → Nat}
    {done todo : List Nat} {prev w lit rsn prop0 : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hwc : K1WChainCursor ks l chains wslot done todo prev w)
    (hpost : KittenAssignPost E P { ks with prop := prop0 } ks' lit rsn) :
    ∃ wslot' : Nat → Nat, K1WChainCursor ks' l chains wslot' done todo prev w := by
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh' := kittenInv_shapes_at hE hpost.inv (hpost.prop_pres.max_v.trans hmv)
  let wslot' : Nat → Nat := fun u => if u / 2 < ks.nc.toNat then wslot u else u % 2
  refine ⟨wslot', hpost.nv_eq.symm ▸ hwc.len_eq, hwc.nodup, ?_, hwc.chain_l, ?_, ?_,
    hpost.wnext_eq.symm ▸ hwc.tail_wc, ?_⟩
  · intro cid hcid
    dsimp only [wslot']
    have h20 : (2 * cid) / 2 = cid := by omega
    have h21 : (2 * cid + 1) / 2 = cid := by omega
    rw [h20, h21]
    split
    · rename_i hc; exact hwc.wslot_sum cid hc
    · omega
  · intro x hx
    rw [hpost.nv_eq] at hx
    rw [hpost.wnext_eq, hpost.whead_eq, hpost.wtail_eq]
    exact hwc.chains_wc x hx
  · intro x hx u hu
    rw [hpost.nv_eq] at hx
    obtain ⟨hu_nc, hu_sz, hu_ar, hu_bv_nv, hu_bv_mem, hu_bin, hu_bin_eq⟩ := hwc.chains_bnd x hx u hu
    have hcid : u / 2 < ks.nc.toNat := by omega
    have hws_u : wslot' u = wslot u := by
      dsimp only [wslot']; exact ite_eq_left_of_eq_true _ _ (eq_true hcid)
    have hoff_eq : kittenClauseOff ks' (u / 2) = kittenClauseOff ks (u / 2) := by
      unfold kittenClauseOff; rw [hpost.clOff_old (u / 2) hcid]
    have hsz_eq : kittenClauseSize ks' (u / 2) = kittenClauseSize ks (u / 2) := by
      unfold kittenClauseSize; rw [hpost.clSz_old (u / 2) hcid]
    have hwf := hcl.cl_wf (u / 2) hcid
    have hlits_eq : kittenClauseLits ks' (u / 2) = kittenClauseLits ks (u / 2) := by
      unfold kittenClauseLits; rw [hoff_eq, hsz_eq]; congr 1
      apply List.ext_getElem (by
        simp [List.length_take, List.length_drop, hsh'.arena_len, hsh.arena_len])
      intro k hk1 _
      have hk_sz : k < kittenClauseSize ks (u / 2) := by simp [List.length_take] at hk1; omega
      have hka : kittenClauseOff ks (u / 2) + k < ks.alen.toNat := by omega
      have ha_eq := hpost.arena_old (kittenClauseOff ks (u / 2) + k) hka
      have hlen1 : kittenClauseOff ks (u / 2) + k < ks'.arena.length := by
        rw [hsh'.arena_len]; have := hcl.alen_le; omega
      have hlen0 : kittenClauseOff ks (u / 2) + k < ks.arena.length := by
        rw [hsh.arena_len]; have := hcl.alen_le; omega
      simp only [List.getElem_take, List.getElem_drop]
      rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen0] at ha_eq
      exact Option.some.inj ha_eq
    have hws_lt : wslot u < 2 := by
      have hsum := hwc.wslot_sum (u / 2) hcid
      rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
      · have : 2 * (u / 2) = u := by omega
        rw [this] at hsum; omega
      · have : 2 * (u / 2) + 1 = u := by omega
        rw [this] at hsum; omega
    have hws_xor_lt : wslot u ^^^ 1 < 2 := by
      rcases (show wslot u = 0 ∨ wslot u = 1 by omega) with h | h <;> simp [h]
    have hnc_ge : ks.nc.toNat ≤ ks'.nc.toNat := hpost.nc_ge
    have hwf1 := hwf.1
    have ha_old_ws : ks'.arena[kittenClauseOff ks (u / 2) + wslot u]? =
        ks.arena[kittenClauseOff ks (u / 2) + wslot u]? :=
      hpost.arena_old (kittenClauseOff ks (u / 2) + wslot u) (by change _ < ks.alen.toNat; omega)
    have ha_old_xor : ks'.arena[kittenClauseOff ks (u / 2) + (wslot u ^^^ 1)]? =
        ks.arena[kittenClauseOff ks (u / 2) + (wslot u ^^^ 1)]? :=
      hpost.arena_old (kittenClauseOff ks (u / 2) + (wslot u ^^^ 1))
        (by change _ < ks.alen.toNat; omega)
    refine ⟨by omega, by rw [hsz_eq]; exact hu_sz, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hws_u, hoff_eq, ha_old_ws]; exact hu_ar
    · rw [hpost.wblit_eq, hpost.nv_eq]; exact hu_bv_nv
    · rw [hpost.wblit_eq, hlits_eq]; exact hu_bv_mem
    · rw [hpost.wblit_eq, hsz_eq]; exact hu_bin
    · intro hsz2; rw [hsz_eq] at hsz2
      rw [hpost.wblit_eq, hws_u, hoff_eq, ha_old_xor]
      exact hu_bin_eq hsz2
  · rcases hwc.prev_rel with ⟨h1, h2, h3⟩ | ⟨p', u', h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, h2, by rw [hpost.whead_eq]; exact h3⟩
    · exact Or.inr ⟨p', u', h1, h2, by rw [hpost.wnext_eq]; exact h3,
        by rw [hpost.wnext_eq]; exact h4⟩

private theorem k1_prop_bin_lits {E : KittenSub} {P : (Nat → Bool) → Prop} {ksW : KittenState}
    {nl : BitVec 32} {w0 ws : Nat}
    (hE : E.Valid) (hinvW : KittenInv E.cap P ksW) (hmvW : ksW.max_v = E.mv32)
    (hw0_nc : w0 < 2 * ksW.nc.toNat) (hws_lt : ws < 2)
    (hsz2 : kittenClauseSize ksW (w0 / 2) = 2)
    (har_slot : (ksW.arena[kittenClauseOff ksW (w0 / 2) + ws]?.getD 0#32).toNat = nl.toNat)
    (hbin_eq : kittenClauseSize ksW (w0 / 2) = 2 →
      (ksW.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat =
        (ksW.arena[kittenClauseOff ksW (w0 / 2) + (ws ^^^ 1)]?.getD 0#32).toNat)
    (l : Nat) (hl : l ∈ kittenClauseLits ksW (w0 / 2)) :
    l = nl.toNat ∨ l = (ksW.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat := by
  have hshW := kittenInv_shapes_at hE hinvW hmvW
  have hclW := kittenInv_clauses_at hE hinvW hmvW
  have hbd : kittenClauseOff ksW (w0 / 2) + kittenClauseSize ksW (w0 / 2) ≤ ksW.arena.length := by
    have := (hclW.cl_wf (w0 / 2) (by omega)).1; have := hclW.alen_le
    rw [hshW.arena_len]; omega
  obtain ⟨k, hk_lt, hlk⟩ := (kitten_mem_clauseLits_iff hbd).mp hl
  rw [hsz2] at hk_lt
  have hslot_cases : k = ws ∨ k = ws ^^^ 1 := by
    rcases (show ws = 0 ∨ ws = 1 by omega) with rfl | rfl <;> simp <;> omega
  rcases hslot_cases with rfl | rfl
  · left; exact hlk.symm.trans har_slot
  · right; exact hlk.symm.trans (hbin_eq hsz2).symm

public theorem k1_prop_bin_confl {E : KittenSub} {P : (Nat → Bool) → Prop} {ksW : KittenState}
    {nl : BitVec 32} {w0 ws : Nat}
    (hE : E.Valid) (hinvW : KittenInv E.cap P ksW) (hmvW : ksW.max_v = E.mv32)
    (hw0_nc : w0 < 2 * ksW.nc.toNat) (hws_lt : ws < 2)
    (hsz2 : kittenClauseSize ksW (w0 / 2) = 2)
    (har_slot : (ksW.arena[kittenClauseOff ksW (w0 / 2) + ws]?.getD 0#32).toNat = nl.toNat)
    (hbin_eq : kittenClauseSize ksW (w0 / 2) = 2 →
      (ksW.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat =
        (ksW.arena[kittenClauseOff ksW (w0 / 2) + (ws ^^^ 1)]?.getD 0#32).toNat)
    (hnl_f : ksW.vals[nl.toNat]? = some 2#8)
    (hbv_f : ksW.vals[(ksW.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat]? = some 2#8) :
    ∀ l ∈ kittenClauseLits ksW (w0 / 2), ksW.vals[l]? = some 2#8 := by
  intro l hl
  rcases k1_prop_bin_lits hE hinvW hmvW hw0_nc hws_lt hsz2 har_slot hbin_eq l hl with rfl | rfl
  · exact hnl_f
  · exact hbv_f

public theorem k1_prop_bin_assign_hyps {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ksW : KittenState} {nl : BitVec 32} {w0 ws : Nat}
    (hE : E.Valid) (hinvW : KittenInv E.cap P ksW) (hmvW : ksW.max_v = E.mv32)
    (hsyncW : KittenTrailSynced ksW)
    (hw0_nc : w0 < 2 * ksW.nc.toNat) (hws_lt : ws < 2)
    (hsz2 : kittenClauseSize ksW (w0 / 2) = 2)
    (har_slot : (ksW.arena[kittenClauseOff ksW (w0 / 2) + ws]?.getD 0#32).toNat = nl.toNat)
    (hbin_eq : kittenClauseSize ksW (w0 / 2) = 2 →
      (ksW.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat =
        (ksW.arena[kittenClauseOff ksW (w0 / 2) + (ws ^^^ 1)]?.getD 0#32).toNat)
    (_hbv_nv : (ksW.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat < 2 * ksW.nv.toNat)
    (hbv_mem : (ksW.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat ∈ kittenClauseLits ksW (w0 / 2))
    (hnl_nv : nl.toNat < 2 * ksW.nv.toNat)
    (hnl_f : ksW.vals[nl.toNat]? = some 2#8)
    (_hbv_0 : ksW.vals[(ksW.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat]? = some 0#8) :
    let bv := ksW.wblit[w0]?.getD 0#32 &&& 0x7FFFFFFF#32
    (ksW.lvl = 0#32 → kittenSemEntails P [bv.toNat]) ∧
    (w0 / 2 < ksW.nc.toNat ∧ bv.toNat ∈ kittenClauseLits ksW (w0 / 2) ∧
      (∀ x ∈ kittenClauseLits ksW (w0 / 2), x = bv.toNat ∨ ksW.vals[x]? = some 2#8) ∧
      ∀ x ∈ kittenClauseLits ksW (w0 / 2), x ≠ bv.toNat →
        ∃ j < ksW.trl_end.toNat, (ksW.trl[j]?.getD 0#32).toNat = x ^^^ 1) := by
  intro bv
  have hcid : w0 / 2 < ksW.nc.toNat := by omega
  have hclW := kittenInv_clauses_at hE hinvW hmvW
  have hcl_ent : kittenSemEntails P (kittenClauseLits ksW (w0 / 2)) := (hclW.cl_wf _ hcid).2.2.1
  obtain ⟨jnl, hjnl_lt, hjnl_eq⟩ := kitten_falsified_to_trail hinvW.assign hsyncW hnl_nv hnl_f
  refine ⟨fun hl0 => ?_, hcid, hbv_mem, fun x hx => ?_, fun x hx hne => ?_⟩
  · refine kittenSemEntails_unit_of_falsified hcl_ent fun x hx hne => ?_
    rcases k1_prop_bin_lits hE hinvW hmvW hw0_nc hws_lt hsz2 har_slot hbin_eq x hx with rfl | hxbv
    · have hj_lvl0 : ksW.lvlArr[(ksW.trl[jnl]?.getD 0#32).toNat / 2]?.getD 0#32 = 0#32 := by
        have hle := hinvW.assign.trl_lvl_le ((ksW.trl[jnl]?.getD 0#32).toNat / 2)
          (by rw [hjnl_eq]; rcases k1_nat_xor1_cases nl.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
        rw [hl0] at hle; exact BitVec.eq_of_toNat_eq (by simp at hle ⊢; omega)
      have hok := hinvW.assign.lvl0_ok jnl hjnl_lt hj_lvl0
      rw [hjnl_eq] at hok; exact hok.2.2
    · exact absurd hxbv hne
  · rcases k1_prop_bin_lits hE hinvW hmvW hw0_nc hws_lt hsz2 har_slot hbin_eq x hx with rfl | hxbv
    · exact Or.inr hnl_f
    · exact Or.inl hxbv
  · rcases k1_prop_bin_lits hE hinvW hmvW hw0_nc hws_lt hsz2 har_slot hbin_eq x hx with rfl | hxbv
    · exact ⟨jnl, hjnl_lt, hjnl_eq⟩
    · exact absurd hxbv hne

private theorem k1_prop_nonbin_lits {E : KittenSub} {P : (Nat → Bool) → Prop} {ksW : KittenState}
    {nl : BitVec 32} {w0 ws : Nat}
    (hE : E.Valid) (hinvW : KittenInv E.cap P ksW) (hmvW : ksW.max_v = E.mv32)
    (hw0_nc : w0 < 2 * ksW.nc.toNat) (hws_lt : ws < 2)
    (_hsz_ge : 2 ≤ kittenClauseSize ksW (w0 / 2))
    (har_slot : (ksW.arena[kittenClauseOff ksW (w0 / 2) + ws]?.getD 0#32).toNat = nl.toNat)
    (l : Nat) (hl : l ∈ kittenClauseLits ksW (w0 / 2)) :
    l = nl.toNat ∨
    l = (ksW.arena[kittenClauseOff ksW (w0 / 2) + (ws ^^^ 1)]?.getD 0#32).toNat ∨
    ∃ r, 2 ≤ r ∧ r < kittenClauseSize ksW (w0 / 2) ∧
      (ksW.arena[kittenClauseOff ksW (w0 / 2) + r]?.getD 0#32).toNat = l := by
  have hshW := kittenInv_shapes_at hE hinvW hmvW
  have hclW := kittenInv_clauses_at hE hinvW hmvW
  have hbd : kittenClauseOff ksW (w0 / 2) + kittenClauseSize ksW (w0 / 2) ≤ ksW.arena.length := by
    have := (hclW.cl_wf (w0 / 2) (by omega)).1; have := hclW.alen_le
    rw [hshW.arena_len]; omega
  obtain ⟨k, hk_lt, hlk⟩ := (kitten_mem_clauseLits_iff hbd).mp hl
  by_cases hk2 : k < 2
  · have hcases : k = ws ∨ k = ws ^^^ 1 := by
      rcases (show ws = 0 ∨ ws = 1 by omega) with rfl | rfl <;> simp <;> omega
    rcases hcases with rfl | rfl
    · left; exact hlk.symm.trans har_slot
    · right; left; exact hlk.symm
  · right; right; exact ⟨k, by omega, hk_lt, hlk⟩

public theorem k1_prop_nonbin_confl {E : KittenSub} {P : (Nat → Bool) → Prop} {ksW : KittenState}
    {nl : BitVec 32} {w0 ws : Nat}
    (hE : E.Valid) (hinvW : KittenInv E.cap P ksW) (hmvW : ksW.max_v = E.mv32)
    (hw0_nc : w0 < 2 * ksW.nc.toNat) (hws_lt : ws < 2)
    (hsz_ge : 2 ≤ kittenClauseSize ksW (w0 / 2))
    (har_slot : (ksW.arena[kittenClauseOff ksW (w0 / 2) + ws]?.getD 0#32).toNat = nl.toNat)
    (hnl_f : ksW.vals[nl.toNat]? = some 2#8)
    (hot_f : ksW.vals[(ksW.arena[kittenClauseOff ksW (w0 / 2) +
      (ws ^^^ 1)]?.getD 0#32).toNat]? = some 2#8)
    (hr_f : ∀ r, 2 ≤ r → r < kittenClauseSize ksW (w0 / 2) →
      ksW.vals[(ksW.arena[kittenClauseOff ksW (w0 / 2) + r]?.getD 0#32).toNat]? = some 2#8) :
    ∀ l ∈ kittenClauseLits ksW (w0 / 2), ksW.vals[l]? = some 2#8 := by
  intro l hl
  rcases k1_prop_nonbin_lits hE hinvW hmvW hw0_nc hws_lt hsz_ge har_slot l hl with
    rfl | rfl | ⟨r, hr2, hr_lt, rfl⟩
  · exact hnl_f
  · exact hot_f
  · exact hr_f r hr2 hr_lt

public theorem k1_prop_nonbin_assign_hyps {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ksW : KittenState} {nl : BitVec 32} {w0 ws : Nat}
    (hE : E.Valid) (hinvW : KittenInv E.cap P ksW) (hmvW : ksW.max_v = E.mv32)
    (hsyncW : KittenTrailSynced ksW)
    (hw0_nc : w0 < 2 * ksW.nc.toNat) (hws_lt : ws < 2)
    (hsz_ge : 2 ≤ kittenClauseSize ksW (w0 / 2))
    (har_slot : (ksW.arena[kittenClauseOff ksW (w0 / 2) + ws]?.getD 0#32).toNat = nl.toNat)
    (hot_mem : (ksW.arena[kittenClauseOff ksW (w0 / 2) +
      (ws ^^^ 1)]?.getD 0#32).toNat ∈ kittenClauseLits ksW (w0 / 2))
    (hnl_nv : nl.toNat < 2 * ksW.nv.toNat)
    (hnl_f : ksW.vals[nl.toNat]? = some 2#8)
    (_hot_0 : ksW.vals[(ksW.arena[kittenClauseOff ksW (w0 / 2) +
      (ws ^^^ 1)]?.getD 0#32).toNat]? = some 0#8)
    (hr_nv : ∀ r, 2 ≤ r → r < kittenClauseSize ksW (w0 / 2) →
      (ksW.arena[kittenClauseOff ksW (w0 / 2) + r]?.getD 0#32).toNat < 2 * ksW.nv.toNat)
    (hr_f : ∀ r, 2 ≤ r → r < kittenClauseSize ksW (w0 / 2) →
      ksW.vals[(ksW.arena[kittenClauseOff ksW (w0 / 2) + r]?.getD 0#32).toNat]? = some 2#8) :
    let other := ksW.arena[kittenClauseOff ksW (w0 / 2) + (ws ^^^ 1)]?.getD 0#32
    (ksW.lvl = 0#32 → kittenSemEntails P [other.toNat]) ∧
    (w0 / 2 < ksW.nc.toNat ∧ other.toNat ∈ kittenClauseLits ksW (w0 / 2) ∧
      (∀ x ∈ kittenClauseLits ksW (w0 / 2), x = other.toNat ∨ ksW.vals[x]? = some 2#8) ∧
      ∀ x ∈ kittenClauseLits ksW (w0 / 2), x ≠ other.toNat →
        ∃ j < ksW.trl_end.toNat, (ksW.trl[j]?.getD 0#32).toNat = x ^^^ 1) := by
  intro other
  have hcid : w0 / 2 < ksW.nc.toNat := by omega
  have hclW := kittenInv_clauses_at hE hinvW hmvW
  have hcl_ent : kittenSemEntails P (kittenClauseLits ksW (w0 / 2)) := (hclW.cl_wf _ hcid).2.2.1
  have hfal_trail : ∀ {y}, y < 2 * ksW.nv.toNat → ksW.vals[y]? = some 2#8 →
      ∃ j < ksW.trl_end.toNat, (ksW.trl[j]?.getD 0#32).toNat = y ^^^ 1 :=
    fun hy hf => kitten_falsified_to_trail hinvW.assign hsyncW hy hf
  have hfal_ent : ksW.lvl = 0#32 → ∀ {y}, y < 2 * ksW.nv.toNat → ksW.vals[y]? = some 2#8 →
      kittenSemEntails P [y ^^^ 1] := by
    intro hl0 y hy hf
    obtain ⟨j, hj_lt, hj_eq⟩ := hfal_trail hy hf
    have hj_lvl0 : ksW.lvlArr[(ksW.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32 = 0#32 := by
      have hle := hinvW.assign.trl_lvl_le ((ksW.trl[j]?.getD 0#32).toNat / 2)
        (by rw [hj_eq]; rcases k1_nat_xor1_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      rw [hl0] at hle; exact BitVec.eq_of_toNat_eq (by simp at hle ⊢; omega)
    have hok := hinvW.assign.lvl0_ok j hj_lt hj_lvl0
    rw [hj_eq] at hok; exact hok.2.2
  refine ⟨fun hl0 => ?_, hcid, hot_mem, fun x hx => ?_, fun x hx hne => ?_⟩
  · refine kittenSemEntails_unit_of_falsified hcl_ent fun x hx hne' => ?_
    rcases k1_prop_nonbin_lits hE hinvW hmvW hw0_nc hws_lt hsz_ge har_slot x hx with
      rfl | hxot | ⟨r, hr2, hr_lt, rfl⟩
    · exact hfal_ent hl0 hnl_nv hnl_f
    · exact absurd hxot hne'
    · exact hfal_ent hl0 (hr_nv r hr2 hr_lt) (hr_f r hr2 hr_lt)
  · rcases k1_prop_nonbin_lits hE hinvW hmvW hw0_nc hws_lt hsz_ge har_slot x hx with
      rfl | hxot | ⟨r, hr2, hr_lt, rfl⟩
    · exact Or.inr hnl_f
    · exact Or.inl hxot
    · exact Or.inr (hr_f r hr2 hr_lt)
  · rcases k1_prop_nonbin_lits hE hinvW hmvW hw0_nc hws_lt hsz_ge har_slot x hx with
      rfl | hxot | ⟨r, hr2, hr_lt, rfl⟩
    · exact hfal_trail hnl_nv hnl_f
    · exact absurd hxot hne
    · exact hfal_trail (hr_nv r hr2 hr_lt) (hr_f r hr2 hr_lt)

/-! ## 3. Commit & Tail-Walk Exit Block Helpers -/

@[expose] public noncomputable def k1PropPreDrainCommitExpr (kPtr : BitVec 64)
    (prop : BitVec 32) (dt : BitVec 64) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 3, ()) } fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
    fun p =>
  Expr.store (Arg.var (t := i32) prop) (Arg.var p.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 11, ()) } fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
      fun p =>
    Expr.load i32 (Arg.var p.fst) fun ld =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.sub i64,
        args := (Arg.imm 4294967295, Arg.var p.fst, ()) } fun p_1 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 11, ()) } fun p_2 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_2.fst, Arg.imm 4, ()) }
      fun p_3 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p_3.fst, ()) }
      fun p_4 =>
    Expr.group (sig := [[i32]])
      (fun _Js => Blocks.cons (fun p =>
        Expr.store (Arg.var (t := i32) p.fst) (Arg.var p_4.fst)
          (Expr.ret (Arg.imm 4294967295, ()))) Blocks.nil)
      fun Js =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
          args := (Arg.var dt, Arg.var p_1.fst, ()) } fun p_5 =>
      Expr.jnz (Arg.var p_5.fst)
        (Expr.jump Js.fst (Arg.imm 4294967295, ()))
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var p.fst, Arg.var dt, ()) } fun p =>
        Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p.fst, ()) }
          fun p =>
        Expr.jump Js.fst (Arg.var p.fst, ())))

public theorem k1_prop_predrain_commit {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 : KittenState} {prop : BitVec 32} {dt : BitVec 64}
    {Rtail : Mem 64 → Prop} {m : Mem 64}
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop ks0.trl_end ks0)
    (hno : prop = ks0.trl_end)
    (hm : (array (t := i32) kPtr (kittenHdrWords ks0) ⋆ Rtail) m)
    (hdone : ∀ tk' m',
      KittenPropagatePost E P ks0 { ks0 with prop := prop, ticks := tk' } 0xFFFFFFFF#32 →
      (array (t := i32) kPtr
        (kittenHdrWords { ks0 with prop := prop, ticks := tk' }) ⋆ Rtail) m' →
      Q (0xFFFFFFFF#32, ()) m') :
    wp Γ Q X (k1PropPreDrainCommitExpr kPtr prop dt) m := by
  have hsh0 := kittenInv_shapes_at hE hsi.inv hsi.mv_eq
  have hkh : (kittenHdrWords ks0).length = 32 := kittenHdrWords_length hsh0.hdrTail_len
  dsimp only [k1PropPreDrainCommitExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 pk1 pk1_h _ hm1
      refine wp_join_group (ts := [i32]) (fun _ m' => m' = m1) ?_ ?_
      · rintro Jtk ⟨arg, ⟨⟩⟩ m' rfl
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pk2 pk2_h _ hm2
            have hpk2 : pk2 = ((kittenHdrWords ks0).set (12 / 4) prop).set (44 / 4) arg := by
              rw [pk2_h, pk1_h]
            have hhdr : ((kittenHdrWords ks0).set (12 / 4) prop).set (44 / 4) arg =
                kittenHdrWords { ks0 with prop := prop, ticks := arg } := by
              cases ks0; rfl
            rw [hpk2, hhdr] at hm2
            exact hdone arg _
              (k1_prop_post_of hE hsi (fun _ => hno) (fun h => absurd rfl h)) hm2
      · intro Jtk hJtk
        sym => fsteps_nogrp <;> (ftactic => rfl)

@[expose] public noncomputable def k1PropCommitExpr (kPtr : BitVec 64)
    (prop te : BitVec 32) (dt : BitVec 64) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 3, ()) } fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
    fun p =>
  Expr.store (Arg.var (t := i32) prop) (Arg.var p.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 4, ()) } fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
      fun p =>
    Expr.store (Arg.var (t := i32) te) (Arg.var p.fst)
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 11, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
        fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
        fun p =>
      Expr.load i32 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.sub i64,
          args := (Arg.imm 4294967295, Arg.var p.fst, ()) } fun p_1 =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 11, ()) } fun p_2 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_2.fst, Arg.imm 4, ()) }
        fun p_3 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p_3.fst, ()) }
        fun p_4 =>
      Expr.group (sig := [[i32]])
        (fun _Js => Blocks.cons (fun p =>
          Expr.store (Arg.var (t := i32) p.fst) (Arg.var p_4.fst)
            (Expr.ret (Arg.imm 4294967295, ()))) Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
            args := (Arg.var dt, Arg.var p_1.fst, ()) } fun p_5 =>
        Expr.jnz (Arg.var p_5.fst)
          (Expr.jump Js.fst (Arg.imm 4294967295, ()))
          (Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var p.fst, Arg.var dt, ()) } fun p =>
          Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p.fst, ()) }
            fun p =>
          Expr.jump Js.fst (Arg.var p.fst, ()))))

set_option framecalc.foldPk false in
public theorem k1_prop_commit {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 ksW : KittenState} {hdrTe prop te : BitVec 32} {dt : BitVec 64}
    {Rtail : Mem 64 → Prop} {m : Mem 64}
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop te ksW)
    (hno : prop = te)
    (hm : (array (t := i32) kPtr
      (kittenHdrWords (k1PropHdrState ks0.prop hdrTe ksW)) ⋆ Rtail) m)
    (hdone : ∀ tk' m',
      KittenPropagatePost E P ks0 { ksW with prop := prop, ticks := tk' } 0xFFFFFFFF#32 →
      (array (t := i32) kPtr
        (kittenHdrWords { ksW with prop := prop, ticks := tk' }) ⋆ Rtail) m' →
      Q (0xFFFFFFFF#32, ()) m') :
    wp Γ Q X (k1PropCommitExpr kPtr prop te dt) m := by
  have hshW := kittenInv_shapes_at hE hsi.inv hsi.mv_eq
  have hkh : (kittenHdrWords (k1PropHdrState ks0.prop hdrTe ksW)).length = 32 :=
    kittenHdrWords_length hshW.hdrTail_len
  dsimp only [k1PropCommitExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 pk1 pk1_h _ hm1 m2 pk2 pk2_h _ hm2
      refine wp_join_group (ts := [i32]) (fun _ m' => m' = m2) ?_ ?_
      · rintro Jtk ⟨arg, ⟨⟩⟩ m' rfl
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pk3 pk3_h _ hm3
            have hpk3 : pk3 = pk2.set (44 / 4) arg := by rw [pk3_h]
            rw [hpk3, pk2_h, pk1_h,
              k1_prop_hdr_commit ks0.prop hdrTe prop te arg hsi.te_eq] at hm3
            exact hdone arg _
              (k1_prop_post_of hE hsi (fun _ => hno) (fun h => absurd rfl h)) hm3
      · intro Jtk hJtk
        sym => fsteps_nogrp <;> (ftactic => rfl)

@[expose, reducible] public noncomputable def k1PropCommitDtExpr (kPtr : BitVec 64)
    (prop te : BitVec 32) (tk vis : BitVec 64) (retVal : BitVec 32) :
    Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 3, ()) } fun p =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
    fun p =>
  Expr.store (Arg.var (t := i32) prop) (Arg.var p.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 4, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
      fun p =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
      fun p =>
    Expr.store (Arg.var (t := i32) te) (Arg.var p.fst)
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 11, ()) } fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
        fun p =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
        fun p =>
      Expr.load i32 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
      Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 4, ()) } fun p_d =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.lshr i64,
          args := (Arg.var vis, Arg.var p_d.fst, ()) } fun p_d0 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tk, Arg.var p_d0.fst, ()) }
        fun p_d1 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_d1.fst, Arg.imm 1, ()) }
        fun p_dt =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.sub i64,
          args := (Arg.imm 4294967295, Arg.var p.fst, ()) } fun p_1 =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 11, ()) } fun p_2 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_2.fst, Arg.imm 4, ()) }
        fun p_3 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var kPtr, Arg.var p_3.fst, ()) } fun p_4 =>
      Expr.group (sig := [[i32]])
        (fun _Js => Blocks.cons (fun p =>
          Expr.store (Arg.var (t := i32) p.fst) (Arg.var p_4.fst)
            (Expr.ret (Arg.var retVal, ()))) Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
            args := (Arg.var p_dt.fst, Arg.var p_1.fst, ()) } fun p_5 =>
        Expr.jnz (Arg.var p_5.fst)
          (Expr.jump Js.fst (Arg.imm 4294967295, ()))
          (Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var p.fst, Arg.var p_dt.fst, ()) } fun p =>
          Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p.fst, ()) }
            fun p =>
          Expr.jump Js.fst (Arg.var p.fst, ()))))

set_option framecalc.foldPk false in
private theorem k1_prop_commit_dt {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 ksW : KittenState} {hdrTe prop te retVal : BitVec 32} {tk vis : BitVec 64}
    {Rtail : Mem 64 → Prop} {m : Mem 64}
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop te ksW)
    (hno : retVal = 0xFFFFFFFF#32 → prop = te)
    (hco : retVal ≠ 0xFFFFFFFF#32 →
      retVal.toNat < ksW.nc.toNat ∧
      ∀ l ∈ kittenClauseLits ksW retVal.toNat, ksW.vals[l]? = some 2#8)
    (hm : (array (t := i32) kPtr
      (kittenHdrWords (k1PropHdrState ks0.prop hdrTe ksW)) ⋆ Rtail) m)
    (hdone : ∀ tk' m',
      KittenPropagatePost E P ks0 { ksW with prop := prop, ticks := tk' } retVal →
      (array (t := i32) kPtr
        (kittenHdrWords { ksW with prop := prop, ticks := tk' }) ⋆ Rtail) m' →
      Q (retVal, ()) m') :
    wp Γ Q X (k1PropCommitDtExpr kPtr prop te tk vis retVal) m := by
  have hshW := kittenInv_shapes_at hE hsi.inv hsi.mv_eq
  have hkh : (kittenHdrWords (k1PropHdrState ks0.prop hdrTe ksW)).length = 32 :=
    kittenHdrWords_length hshW.hdrTail_len
  dsimp only [k1PropCommitDtExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 pk1 pk1_h _ hm1 m2 pk2 pk2_h _ hm2
      refine wp_join_group (ts := [i32]) (fun _ m' => m' = m2) ?_ ?_
      · rintro Jtk ⟨arg, ⟨⟩⟩ m' rfl
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pk3 pk3_h _ hm3
            have hpk3 : pk3 = pk2.set (44 / 4) arg := by rw [pk3_h]
            rw [hpk3, pk2_h, pk1_h,
              k1_prop_hdr_commit ks0.prop hdrTe prop te arg hsi.te_eq] at hm3
            exact hdone arg _ (k1_prop_post_of hE hsi hno hco) hm3
      · intro Jtk hJtk
        sym => fsteps_nogrp <;> (ftactic => rfl)

@[expose, reducible] public noncomputable def k1PropTailCommitExpr
    (E : KittenSub) (kPtr : BitVec 64)
    (prop te : BitVec 32) (tk vis : BitVec 64) (nxt retVal : BitVec 32) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i32]])
    (fun Js => Blocks.cons (fun p =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
          args := (Arg.var p.snd.fst, Arg.imm 4294967295, ()) } fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_v =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.shl i32,
            args := (Arg.var p.snd.fst, Arg.imm 1, ()) } fun p_2 =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_2.fst, ()) }
          fun p_3 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_3.fst, Arg.imm 4, ()) } fun p_4 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), Arg.var p_4.fst, ()) }
          fun p_5 =>
        Expr.load i32 (Arg.var p_5.fst) fun ld =>
        Expr.jump Js.fst (Arg.var p_v.fst, Arg.var ld, ()))
        (k1PropCommitDtExpr kPtr prop te tk p.fst retVal)) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var vis, Arg.var nxt, ())

public theorem k1_prop_tail_commit {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 ksW : KittenState} {hdrTe prop te nxt retVal : BitVec 32}
    {tk vis : BitVec 64} {todo' : List Nat} {Rfr : Mem 64 → Prop} {m : Mem 64}
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop te ksW)
    (htail : KittenWChain ksW.wnext nxt todo')
    (hno : retVal = 0xFFFFFFFF#32 → prop = te)
    (hco : retVal ≠ 0xFFFFFFFF#32 →
      retVal.toNat < ksW.nc.toNat ∧
      ∀ l ∈ kittenClauseLits ksW retVal.toNat, ksW.vals[l]? = some 2#8)
    (hm : K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe ksW) ksW Rfr m)
    (hQ : ∀ (confl : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenPropagatePost E P ks0 ks' confl → (kittenMem E kPtr ks' ⋆ Rfr) m' → Q (confl, ()) m') :
    wp Γ Q X (k1PropTailCommitExpr E kPtr prop te tk vis nxt retVal) m := by
  have hmc := kittenSub_maxCl_bounds hE
  have hshW := kittenInv_shapes_at hE hsi.inv hsi.mv_eq
  have hwl_eq : ksW.wnext.length = ksW.wblit.length := hshW.wnext_len.trans hshW.wblit_len.symm
  dsimp only [k1PropTailCommitExpr]
  refine wp_while_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × List Nat)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.length)
    (fun s m' => m' = m ∧ KittenWChain ksW.wnext s.2.1 s.2.2) ?_ ?_
  · intro L hL
    exact wp_jump_state (proj := fun s : BitVec 64 × BitVec 32 × List Nat => (s.1, s.2.1, ()))
      (vis, nxt, todo') rfl (hL _ m ⟨rfl, htail⟩)
  · rintro L ⟨vis0, rw0, rem⟩ m1 ⟨rfl, hwc⟩ ih
    rw [Blocks.get_here]; dsimp only at hwc ⊢
    sym =>
      fstep; fstep
      · ftactic =>
          have hrw_ne : rw0 ≠ 0xFFFFFFFF#32 := by assumption
          obtain ⟨u, rem', hu_len, rfl, rfl, hwc'⟩ := k1_wchain_getElem_of_eq hwc hrw_ne
          have hshl : (BitVec.ofNat 32 u <<< (1 : Nat)).toNat = 2 * u := by
            rw [hshW.wnext_len] at hu_len; grind
          have hwl_lt : (BitVec.ofNat 32 u <<< (1 : Nat)).toNat <
              (kittenInterleave ksW.wnext ksW.wblit).length := by
            rw [kittenInterleave_length hwl_eq, hshl]; omega
          rw [k1p_pull7] at hm
          sym =>
            fsteps_nogrp
            ftactic =>
              have hld : (kittenInterleave ksW.wnext ksW.wblit)[
                  (BitVec.ofNat 32 u <<< (1 : Nat)).toNat]'hwl_lt =
                  ksW.wnext[u]'hu_len := by
                simp only [hshl]; exact kittenInterleave_getElem_even hwl_eq hu_len
              change L (vis0 + 1#64, (kittenInterleave ksW.wnext ksW.wblit)[
                (BitVec.ofNat 32 u <<< (1 : Nat)).toNat]'hwl_lt, ()) m1
              rw [hld]
              exact ih (vis0 + 1#64, ksW.wnext[u]'hu_len, rem') m1 (Nat.lt_succ_self _) ⟨rfl, hwc'⟩
      · ftactic =>
          exact k1_prop_commit_dt hE hsi hno hco hm fun tk' m' hpost hm' =>
            hQ retVal { ksW with prop := prop, ticks := tk' } m' hpost
              (by rw [kittenMem_eq_prop_fr]; exact hm')

/-! ## 4. Inline Unit Assignment & Level-0 `kitten_assign` Helpers -/

@[expose] public noncomputable def k1PropAssignFlagsExpr
    (Js : Cont [i32]) (E : KittenSub) (kPtr : BitVec 64)
    (lit mv_u v te1 : BitVec 32) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var mv_u, ()) } fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oTrl)), Arg.var p.fst, ()) } fun p =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v, ()) } fun p_1 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_1.fst, Arg.imm 4, ()) }
    fun p_2 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var p_2.fst, ()) }
    fun p_3 =>
  Expr.load i32 (Arg.var p_3.fst) fun ld =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v, ()) } fun p_4 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_4.fst, Arg.imm 4, ()) }
    fun p_5 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var p_5.fst, ()) }
    fun p =>
  Expr.group (sig := [[i32]])
    (fun _Js_2 => Blocks.cons (fun p_6 =>
      Expr.store (Arg.var (t := i32) p_6.fst) (Arg.var p.fst)
        (Expr.jump Js (Arg.var te1, ()))) Blocks.nil)
    fun Js_2 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var lit, Arg.imm 1, ()) }
        fun p =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
          args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_
          { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var ld, Arg.imm 1, ()) }
          fun p => Expr.jump Js_2.fst (Arg.var p.fst, ()))
        (Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm 1, ()) } fun p =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var ld, Arg.var p.fst, ()) }
          fun p => Expr.jump Js_2.fst (Arg.var p.fst, ()))

@[expose] public noncomputable def k1PropAssignRsnTailExpr
    (Js : Cont [i32]) (E : KittenSub) (kPtr : BitVec 64)
    (mv_u v te cid lit : BitVec 32) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.add i32, args := (Arg.imm 32, Arg.var mv_u, ()) }
    fun p_14 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var p_14.fst, Arg.var v, ()) }
    fun p_15 =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_15.fst, ()) }
    fun p_16 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_16.fst, Arg.imm 4, ()) }
    fun p_17 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p_17.fst, ()) }
    fun p_18 =>
  Expr.store (Arg.var (t := i32) cid) (Arg.var p_18.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var te, ()) }
      fun p_20 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64,
        args := (Arg.var p_20.fst, Arg.imm 4, ()) } fun p_21 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oTrl)), Arg.var p_21.fst, ()) }
      fun p_22 =>
    Expr.store (Arg.var (t := i32) lit) (Arg.var p_22.fst)
      (Expr.let_
        { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var te, Arg.imm 1, ()) }
        fun p_te =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 5, ()) }
        fun p_23 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_23.fst, Arg.imm 4, ()) } fun p_24 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var kPtr, Arg.var p_24.fst, ()) } fun p_25 =>
      Expr.load i32 (Arg.var p_25.fst) fun ld =>
      Expr.group (sig := [[]])
        (fun _Js_1 => Blocks.cons (fun _p_26 =>
          k1PropAssignFlagsExpr Js E kPtr lit mv_u v p_te.fst) Blocks.nil)
        fun Js_1 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
              args := (Arg.var ld, Arg.imm 0, ()) } fun p_c =>
          Expr.jnz (Arg.var p_c.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 5, ()) }
              fun p_u0 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_u0.fst, Arg.imm 4, ()) } fun p_u1 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var kPtr, Arg.var p_u1.fst, ()) } fun p_u2 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.sub i32,
                args := (Arg.var ld, Arg.imm 1, ()) } fun p_u3 =>
            Expr.store (Arg.var (t := i32) p_u3.fst) (Arg.var p_u2.fst)
              (Expr.jump Js_1.fst ()))
            (Expr.jump Js_1.fst ())))

@[expose] public noncomputable def k1PropAssignExpr
    (Js : Cont [i32]) (E : KittenSub) (kPtr : BitVec 64)
    (klvl te cid lit : BitVec 32) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 21, ()) } fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
    fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld_1 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var lit, Arg.imm 1, ()) }
    fun p =>
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var lit, ()) } fun p_1 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p_1.fst, ()) } fun p_2 =>
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) } fun p_3 =>
  Expr.store (Arg.var p_3.fst) (Arg.var p_2.fst)
    (Expr.let_ { sig := [i32, i32], code := OpCode.xor i32, args := (Arg.var lit, Arg.imm 1, ()) }
      fun p_4 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_4.fst, ()) }
      fun p_5 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p_5.fst, ()) }
      fun p_6 =>
    Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2, ()) } fun p_7 =>
    Expr.store (Arg.var p_7.fst) (Arg.var p_6.fst)
      (Expr.let_
        { sig := [i32, i32], code := OpCode.add i32, args := (Arg.imm 32, Arg.var p.fst, ()) }
        fun p_8 =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_8.fst, ()) }
        fun p_9 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_9.fst, Arg.imm 4, ()) }
        fun p_10 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p_10.fst, ()) }
        fun p_11 =>
      Expr.store (Arg.var (t := i32) klvl) (Arg.var p_11.fst)
        (k1PropAssignRsnTailExpr Js E kPtr ld_1 p.fst te cid lit)))

private theorem k1_prop_assign_flag {Γ : Env} {Q : Post [i32]} {X : XPost}
    {lit ld : BitVec 32} {m : Mem 64} (Js_2 : Cont [i32])
    (hJs2 : Js_2 (if (lit &&& 1#32) ≠ 0#32 then ld ||| 1#32 else ld &&& ~~~1#32, ()) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var lit, Arg.imm 1, ()) }
         fun p =>
       Expr.let_
         { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
           args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.let_
           { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var ld, Arg.imm 1, ()) }
            fun p => Expr.jump Js_2 (Arg.var p.fst, ()))
         (Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm 1, ()) } fun p =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var ld, Arg.var p.fst, ()) }
            fun p => Expr.jump Js_2 (Arg.var p.fst, ()))) m := by
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hcnd : (lit &&& 1#32) ≠ 0#32 := by assumption
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcnd)] at hJs2; exact hJs2
    · ftactic =>
        have h0 : (lit &&& 1#32) = 0#32 := by assumption
        have hcnd : ¬ ((lit &&& 1#32) ≠ 0#32) := fun h => h h0
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcnd)] at hJs2; exact hJs2

private theorem k1_prop_assign_flags {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {lit v te1 : BitVec 32}
    {fls : List (BitVec 32)} {Rtail : Mem 64 → Prop} {m : Mem 64}
    (Js : Cont [i32]) (hE : E.Valid) (hv_fl : v.toNat < fls.length)
    (hm : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) fls ⋆ Rtail) m)
    (hJs : ∀ m',
      let fl := fls[v.toNat]'hv_fl
      let fl' : BitVec 32 := if (lit &&& 1#32) ≠ 0#32 then fl ||| 1#32 else fl &&& ~~~1#32
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) (fls.set v.toNat fl') ⋆ Rtail) m' →
      Js (te1, ()) m') :
    wp Γ Q X (k1PropAssignFlagsExpr Js E kPtr lit E.mv32 v te1) m := by
  let fl := fls[v.toNat]'hv_fl
  let fl' : BitVec 32 := if (lit &&& 1#32) ≠ 0#32 then fl ||| 1#32 else fl &&& ~~~1#32
  dsimp only [k1PropAssignFlagsExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [k1_ptr_flags_of_trl kPtr hE]
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (ts := [i32]) (fun arg m2 => m2 = m ∧ arg.1 = fl') ?_ ?_
          · rintro _ ⟨fv, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i _ p5 p5_h _ hm6
                rw [p5_h] at hm6
                exact hm6
          · intro _Js2 hJs2
            exact k1_prop_assign_flag _Js2 (hJs2 _ _ ⟨rfl, rfl⟩)

set_option framecalc.foldPk false in
private theorem k1_prop_assign_rsn_tail {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {v te cid lit un0 : BitVec 32}
    {hdr0 lvls rsns trls fls : List (BitVec 32)} {Rtail : Mem 64 → Prop} {m : Mem 64}
    (Js : Cont [i32]) (hE : E.Valid)
    (hkh : hdr0.length = 32)
    (hun_hdr : ∀ h, hdr0[20 / 4]'h = un0)
    (hv_eff : v.toNat < E.effV)
    (hv_rs : v.toNat < rsns.length)
    (hte_tr : te.toNat < trls.length)
    (hv_fl : v.toNat < fls.length)
    (hm : (array (t := i32) kPtr hdr0 ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvls ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) rsns ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) trls ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) fls ⋆ Rtail))))) m)
    (hJs : ∀ m',
      let hdr1 := if (0 : BitVec 32).toNat < un0.toNat then hdr0.set (20 / 4) (un0 - 1#32) else hdr0
      let fl := fls[v.toNat]'hv_fl
      let fl' : BitVec 32 := if (lit &&& 1#32) ≠ 0#32 then fl ||| 1#32 else fl &&& ~~~1#32
      (array (t := i32) kPtr hdr1 ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvls ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) (rsns.set v.toNat cid) ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) (trls.set te.toNat lit) ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) (fls.set v.toNat fl') ⋆
                Rtail))))) m' →
      Js (te + 1#32, ()) m') :
    wp Γ Q X (k1PropAssignRsnTailExpr Js E kPtr E.mv32 v te cid lit) m := by
  let hdr1 := if (0 : BitVec 32).toNat < un0.toNat then hdr0.set (20 / 4) (un0 - 1#32) else hdr0
  dsimp only [k1PropAssignRsnTailExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [k1_ptr_rsn_elem kPtr hE hv_eff]
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i _ _ pk2 _ _ m4 pk3 pk3_h _ hm4
          rw [pk3_h, pk2] at hm4
          refine wp_join0 (fun m5 =>
            (array (t := i32) kPtr hdr1 ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvls ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) (rsns.set v.toNat cid) ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) (trls.set te.toNat lit) ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) fls ⋆ Rtail))))) m5)
            ?_ ?_
          · intro _Js1 m5 hm5
            rw [Blocks.get_here]
            rw [k1p_pull4] at hm5
            refine k1_prop_assign_flags Js hE hv_fl hm5 fun m6 hm6 => ?_
            rw [← k1p_pull4] at hm6
            exact hJs _ hm6
          · intro _Js1 _hJs1
            rw [hun_hdr _]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i _ _ pku_h _ _ pk2_h _ _ pk3_h _ hm5
                  have hu : (0 : BitVec 32).toNat < un0.toNat := by assumption
                  rw [pku_h, pk2_h, pk3_h] at hm5
                  dsimp only [hdr1]; rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
                  exact hm5
              · ftactic =>
                  have hu : ¬ ((0 : BitVec 32).toNat < un0.toNat) := by assumption
                  dsimp only [hdr1]; rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
                  exact hm4

set_option framecalc.foldPk false in
public theorem k1_prop_assign {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 ks : KittenState} {hdrTe prop te cid lit : BitVec 32}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    (Js : Cont [i32])
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop te ks)
    (hlit : lit.toNat < 2 * ks.nv.toNat) (hun : ks.vals[lit.toNat]? = some 0#8)
    (hlvl0 : ks.lvl = 0#32 → kittenSemEntails P [lit.toNat])
    (hdec : 0 < ks.lvl.toNat → cid = 0xFFFFFFFF#32 →
      ∀ i < ks.trl_end.toNat, ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 ≠ ks.lvl)
    (hcid_ne : cid ≠ 0xFFFFFFFF#32)
    (hcid_ok : cid.toNat < ks.nc.toNat ∧ lit.toNat ∈ kittenClauseLits ks cid.toNat ∧
      ∀ x ∈ kittenClauseLits ks cid.toNat, x ≠ lit.toNat →
        ∃ j < ks.trl_end.toNat, (ks.trl[j]?.getD 0#32).toNat = x ^^^ 1)
    (hm : K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe ks) ks Rfr m)
    (hJs : ∀ m',
      let ks' := kittenAssignStep ks lit cid
      K1PropStateInv E P ks0 prop ks'.trl_end ks' →
      K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe ks') ks' Rfr m' →
      Js (ks'.trl_end, ()) m') :
    wp Γ Q X (k1PropAssignExpr Js E kPtr ks0.lvl te cid lit) m := by
  have hsh := kittenInv_shapes_at hE hsi.inv hsi.mv_eq
  have hcl := kittenInv_clauses_at hE hsi.inv hsi.mv_eq
  have hnv := hcl.nv_le
  have hte_lt := kitten_trl_end_lt_of_unassigned hsh hnv hsi.inv.assign hlit (by simp [hun])
  have hl_v : lit.toNat < ks.vals.length := by rw [hsh.vals_len]; omega
  have hnl_v : (lit ^^^ 1#32).toNat < ks.vals.length := by
    rw [hsh.vals_len]; have := (k1_bv32_xor1_lt hlit).2; omega
  have hv_lt : (lit >>> (1 : Nat)).toNat < ks.nv.toNat := (k1_bv32_div2_lt hlit).2
  have hv_lv : (lit >>> (1 : Nat)).toNat < ks.lvlArr.length := by rw [hsh.lvlArr_len]; omega
  have hv_rs : (lit >>> (1 : Nat)).toNat < ks.rsn.length := by rw [hsh.rsn_len]; omega
  have hv_fl : (lit >>> (1 : Nat)).toNat < ks.flags.length := by rw [hsh.flags_len]; omega
  have hte_tr : te.toNat < ks.trl.length := by rw [hsh.trl_len, ← hsi.te_eq]; omega
  have hkh : (kittenHdrWords (k1PropHdrState ks0.prop hdrTe ks)).length = 32 :=
    kittenHdrWords_length hsh.hdrTail_len
  have hmv_hdr : ∀ h, (kittenHdrWords (k1PropHdrState ks0.prop hdrTe ks))[84 / 4]'h = E.mv32 :=
    fun _ => hsi.mv_eq
  have hun_hdr : ∀ h, (kittenHdrWords (k1PropHdrState ks0.prop hdrTe ks))[20 / 4]'h = ks.unass :=
    fun _ => rfl
  have hkl_eq : ks0.lvl = ks.lvl := hsi.pres.lvl.symm
  let ks' := kittenAssignStep ks lit cid
  have hsi' := hsi.assign hE hlit hun hlvl0 hdec hcid_ne hcid_ok
  have hva_eq : (ks.vals.set lit.toNat 1#8).set (lit ^^^ 1#32).toNat 2#8 = ks'.vals := rfl
  have hlv_eq : ks.lvlArr.set (lit >>> (1 : Nat)).toNat ks0.lvl = ks'.lvlArr := by
    dsimp only [ks', kittenAssignStep]; rw [hkl_eq]
  have hrs_eq : ks.rsn.set (lit >>> (1 : Nat)).toNat cid = ks'.rsn := rfl
  have htr_eq : ks.trl.set te.toNat lit = ks'.trl := by
    dsimp only [ks', kittenAssignStep]; rw [hsi.te_eq]
  have hte_eq' : te + 1#32 = ks'.trl_end := by
    dsimp only [ks', kittenAssignStep]; rw [hsi.te_eq]
  let fl := ks.flags[(lit >>> (1 : Nat)).toNat]?.getD 0#32
  let fl' : BitVec 32 := if (lit &&& 1#32) ≠ 0#32 then fl ||| 1#32 else fl &&& ~~~1#32
  have hfl_get : ks.flags[(lit >>> (1 : Nat)).toNat]'hv_fl = fl := by
    dsimp only [fl]; rw [List.getElem?_eq_getElem hv_fl, Option.getD_some]
  have hfl_eq : ks.flags.set (lit >>> (1 : Nat)).toNat fl' = ks'.flags := rfl
  have hhdr_if :
      (if (0 : BitVec 32).toNat < ks.unass.toNat then
        (kittenHdrWords (k1PropHdrState ks0.prop hdrTe ks)).set (20 / 4) (ks.unass - 1#32)
       else kittenHdrWords (k1PropHdrState ks0.prop hdrTe ks)) =
      kittenHdrWords (k1PropHdrState ks0.prop hdrTe ks') := by
    change (if 0 < ks.unass.toNat then
        (kittenHdrWords (k1PropHdrState ks0.prop hdrTe ks)).set (20 / 4) (ks.unass - 1#32)
       else kittenHdrWords (k1PropHdrState ks0.prop hdrTe ks)) = _
    by_cases hu : 0 < ks.unass.toNat
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hu), k1_prop_hdr_unass_set]
      dsimp only [ks', kittenAssignStep]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
      dsimp only [ks', kittenAssignStep]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
      rfl
  have hrest_eq : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kittenInterleave ks.wnext ks.wblit) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
      (kittenPropRest E kPtr ks ⋆ Rfr)))))))) =
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks'.whead ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kittenInterleave ks'.wnext ks'.wblit) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks'.clOff ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks'.clSz ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks'.wtail ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks'.units ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks'.arena ⋆
      (kittenPropRest E kPtr ks' ⋆ Rfr)))))))) := rfl
  unfold K1PropMem at hm
  generalize hHdr0 : kittenHdrWords (k1PropHdrState ks0.prop hdrTe ks) =
    hdr0 at hm hkh hmv_hdr hun_hdr hhdr_if
  generalize hRest : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) (kittenInterleave ks.wnext ks.wblit) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
    (kittenPropRest E kPtr ks ⋆ Rfr)))))))) = Rrest at hm
  dsimp only [k1PropAssignExpr]
  have hv_eff : (lit >>> (1 : BitVec 32)).toNat < E.effV := by
    change (lit >>> (1 : Nat)).toNat < E.effV; omega
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [hmv_hdr _]
      sym =>
        fsteps_nogrp
        ftactic =>
          dsimp only
          erw [k1_ptr_lvl_elem (v := lit >>> (1 : BitVec 32)) kPtr hE hv_eff]
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i _ _ pk0 _ _ _ _ pk1 _ _ m3 pk2 pk2_h _ hm3
              have hsh1 : (lit >>> 1#32).toNat = (lit >>> (1 : Nat)).toNat := rfl
              rw [pk2_h, hsh1, hlv_eq, pk1, pk0, hva_eq] at hm3
              have hv_eff' : (lit >>> (1 : BitVec 32)).toNat < E.effV := hv_eff
              have hv_rs' : (lit >>> (1 : BitVec 32)).toNat < ks.rsn.length := hv_rs
              have hv_fl' : (lit >>> (1 : BitVec 32)).toNat < ks.flags.length := hv_fl
              refine k1_prop_assign_rsn_tail (v := lit >>> (1 : BitVec 32)) Js hE hkh hun_hdr
                hv_eff' hv_rs' hte_tr hv_fl' hm3 fun m6 hm6 => ?_
              change (array (t := i32) kPtr _ ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks'.lvlArr ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
                  (ks.rsn.set (lit >>> (1 : Nat)).toNat cid) ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
                  (ks.trl.set te.toNat lit) ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags))
                  (ks.flags.set (lit >>> (1 : Nat)).toNat
                    (if (lit &&& 1#32) ≠ 0#32 then
                      (ks.flags[(lit >>> (1 : Nat)).toNat]'hv_fl) ||| 1#32
                     else (ks.flags[(lit >>> (1 : Nat)).toNat]'hv_fl) &&& ~~~1#32)) ⋆ _)))))
                m6 at hm6
              rw [hrs_eq, htr_eq, hfl_get, hfl_eq, hhdr_if,
                ← hRest, hrest_eq] at hm6
              rw [hte_eq']
              exact hJs _ hsi' hm6

@[expose, reducible] public noncomputable def k1PropAssignOrCallExpr
    (Js : Cont [i32]) (E : KittenSub)
    (kPtr : BitVec 64) (te cid lit : BitVec 32) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 2, ()) } fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
    fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
    fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld =>
  Expr.group (sig := [[i32]])
    (fun _Js2 => Blocks.cons (fun p =>
      Expr.jump Js (Arg.var p.fst, ())) Blocks.nil)
    fun Js2 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
        args := (Arg.var ld, Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 4, ()) } fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
         fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p.fst, ()) }
         fun p =>
       Expr.store (Arg.var (t := i32) te) (Arg.var p.fst)
         (Expr.call (as := [i64, i32, i32]) (bs := []) "kitten_assign"
           (Arg.var (t := i64) kPtr, Arg.var (t := i32) lit, Arg.var (t := i32) cid, ())
           fun _ =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 4, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld4 =>
          Expr.jump Js2.fst (Arg.var ld4, ())))
      (k1PropAssignExpr Js2.fst E kPtr ld te cid lit)

public theorem k1_prop_assign_or_call {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 ks : KittenState} {hdrTe prop te cid lit nl : BitVec 32}
    {chains : List (List Nat)} {wslot : Nat → Nat} {done todo : List Nat} {prev w : BitVec 32}
    {Rfr : Mem 64 → Prop} {m : Mem 64}
    (Js : Cont [i32])
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hE : E.Valid) (hsi : K1PropStateInv E P ks0 prop te ks)
    (hnl_lt : nl.toNat < 2 * ks.nv.toNat) (hnl_f : ks.vals[nl.toNat]? = some 2#8)
    (hwc : K1WChainCursor ks nl.toNat chains wslot done todo prev w)
    (hlit : lit.toNat < 2 * ks.nv.toNat) (hun : ks.vals[lit.toNat]? = some 0#8)
    (hlvl0 : ks.lvl = 0#32 → kittenSemEntails P [lit.toNat])
    (hcid_ne : cid ≠ 0xFFFFFFFF#32)
    (hcid_ok : cid.toNat < ks.nc.toNat ∧ lit.toNat ∈ kittenClauseLits ks cid.toNat ∧
      (∀ x ∈ kittenClauseLits ks cid.toNat, x = lit.toNat ∨ ks.vals[x]? = some 2#8) ∧
      ∀ x ∈ kittenClauseLits ks cid.toNat, x ≠ lit.toNat →
        ∃ j < ks.trl_end.toNat, (ks.trl[j]?.getD 0#32).toNat = x ^^^ 1)
    (hm : K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe ks) ks Rfr m)
    (hJs : ∀ (ks' : KittenState) (hdrTe' : BitVec 32) (wslot' : Nat → Nat) (m' : Mem 64),
      K1PropStateInv E P ks0 prop ks'.trl_end ks' →
      te.toNat ≤ ks'.trl_end.toNat →
      ks'.vals[nl.toNat]? = some 2#8 →
      K1WChainCursor ks' nl.toNat chains wslot' done todo prev w →
      K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe' ks') ks' Rfr m' →
      Js (ks'.trl_end, ()) m') :
    wp Γ Q X (k1PropAssignOrCallExpr Js E kPtr te cid lit) m := by
  have hsh := kittenInv_shapes_at hE hsi.inv hsi.mv_eq
  have hcl := kittenInv_clauses_at hE hsi.inv hsi.mv_eq
  have hnv := hcl.nv_le
  have hte_lt := kitten_trl_end_lt_of_unassigned hsh hnv hsi.inv.assign hlit (by simp [hun])
  have hkh : (kittenHdrWords (k1PropHdrState ks0.prop hdrTe ks)).length = 32 :=
    kittenHdrWords_length hsh.hdrTail_len
  have hkl_hdr : (kittenHdrWords (k1PropHdrState ks0.prop hdrTe ks))[8 / 4]'(by rw [hkh]; decide) =
      ks0.lvl := hsi.pres.lvl
  dsimp only [k1PropAssignOrCallExpr]
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [hkl_hdr]
      refine wp_join_group (ts := [i32])
        (fun arg m2 => ∃ (ks' : KittenState) (hdrTe' : BitVec 32) (wslot' : Nat → Nat),
          arg.1 = ks'.trl_end ∧
          K1PropStateInv E P ks0 prop ks'.trl_end ks' ∧
          te.toNat ≤ ks'.trl_end.toNat ∧
          ks'.vals[nl.toNat]? = some 2#8 ∧
          K1WChainCursor ks' nl.toNat chains wslot' done todo prev w ∧
          K1PropMem E kPtr (k1PropHdrState ks0.prop hdrTe' ks') ks' Rfr m2) ?_ ?_
      · rintro _ ⟨te2, ⟨⟩⟩ m2 ⟨ks', hdrTe', wslot', rfl, hsi', hte', hnl', hwc', hm'⟩
        rw [Blocks.get_here]
        exact hJs ks' hdrTe' wslot' m2 hsi' hte' hnl' hwc' hm'
      · intro Js2 hJs2
        sym =>
          fstep; fstep
          · ftactic =>
              have hprop0_le : ks0.prop.toNat ≤ ks.trl_end.toNat :=
                Nat.le_trans hsi.prop0_le hsi.te_ge
              generalize hRhd :
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                  (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                    (kittenInterleave ks.wnext ks.wblit) ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                  (kittenPropRest E kPtr ks ⋆ Rfr))))))))))))) = Rhd at hm
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i m2 pk1 pk1_h _ hm2
                  rw [pk1_h, k1_prop_hdr_sync_assign ks0.prop hdrTe te hsi.te_eq, ← hRhd] at hm2
                  let ksP : KittenState := { ks with prop := ks0.prop }
                  have hm_asgn : (kittenMem E kPtr ksP ⋆ Rfr) m2 := by
                    rw [kittenMem_eq_prop_fr]; exact hm2
                  have hinvP : KittenInv E.cap P ksP :=
                    kittenInv_of_sub hE { hsh with } (kittenClausesOk_cast hcl) hsi.inv.watches
                      { hsi.inv.assign with prop_le := hprop0_le } hsi.inv.reasons
                  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hAssign
                  refine ⟨E, P, ksP, Rfr, hE, hinvP, kittenTrailSynced_cast hsi.sync, hsi.mv_eq,
                    hlit, hte_lt, hun, fun _ h => absurd h hcid_ne, fun _ h => absurd h hcid_ne,
                    Or.inr ⟨hcid_ok.1, hcid_ok.2.2.1, hcid_ok.2.1⟩, hm_asgn,
                    fun ks' m' hpost hm' => ?_⟩
                  have hsh' :=
                    kittenInv_shapes_at hE hpost.inv (hpost.prop_pres.max_v.trans hsi.mv_eq)
                  have hkh' : (kittenHdrWords ks').length = 32 :=
                    kittenHdrWords_length hsh'.hdrTail_len
                  rw [kittenMem_eq_prop_fr] at hm'
                  have hsi' := hsi.of_assign_post hE hlit hun hcid_ne hpost
                  obtain ⟨wslot', hwc'⟩ :=
                    k1_prop_cursor_of_assign_post hE hsi.inv hsi.mv_eq hwc hpost
                  have hnl_len : nl.toNat < ks.vals.length := by rw [hsh.vals_len]; omega
                  have hnl' : ks'.vals[nl.toNat]? = some 2#8 := by
                    rw [hpost.vals_eq]
                    by_cases h1 : (lit ^^^ 1#32).toNat = nl.toNat
                    · rw [h1, List.getElem?_set_self (by rw [List.length_set]; exact hnl_len)]
                    · have hne0 : lit.toNat ≠ nl.toNat := fun h => by
                        rw [h, hnl_f] at hun; cases hun
                      rw [List.getElem?_set_ne h1, List.getElem?_set_ne hne0]; exact hnl_f
                  have hte_le' : te.toNat ≤ ks'.trl_end.toNat := by
                    rw [hpost.te_eq, ← hsi.te_eq]
                    change ks.trl_end.toNat ≤ (ks.trl_end + 1#32).toNat
                    bv_omega
                  have hks'_hdr :
                      kittenHdrWords (k1PropHdrState ks0.prop ks'.trl_end ks') =
                        kittenHdrWords ks' := by
                    have hp' : ks'.prop = ks0.prop := hpost.prop_eq
                    cases ks'; dsimp only [k1PropHdrState] at hp' ⊢; rw [hp']
                  dsimp only [K1PropMem] at hm'
                  generalize hRh' :
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks'.lvlArr ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks'.rsn ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks'.trl ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks'.flags ⋆
                      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks'.vals ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks'.whead ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                        (kittenInterleave ks'.wnext ks'.wblit) ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks'.clOff ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks'.clSz ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks'.wtail ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks'.units ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks'.arena ⋆
                      (kittenPropRest E kPtr ks' ⋆ Rfr))))))))))))) = Rh' at hm'
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [← hRh'] at hm'
                      have hm_final : K1PropMem E kPtr
                          (k1PropHdrState ks0.prop ks'.trl_end ks') ks' Rfr m' := by
                        dsimp only [K1PropMem]; rw [hks'_hdr]; exact hm'
                      exact ⟨ks', ks'.trl_end, wslot', rfl,
                        hsi', hte_le', hnl', hwc', hm_final⟩
          · ftactic =>
              exact k1_prop_assign Js2 hE hsi hlit hun hlvl0
                (fun _ h => absurd h hcid_ne) hcid_ne ⟨hcid_ok.1, hcid_ok.2.1, hcid_ok.2.2.2⟩ hm
                fun m2 hsi2 hm2 => hJs2 _ m2 ⟨kittenAssignStep ks lit cid, hdrTe, wslot,
                  rfl, hsi2, by
                    have hte2 :
                        (kittenAssignStep ks lit cid).trl_end.toNat = ks.trl_end.toNat + 1 := by
                      dsimp only [kittenAssignStep]; bv_omega
                    rw [hte2, hsi.te_eq]; omega, by
                    have hnl_len : nl.toNat < ks.vals.length := by rw [hsh.vals_len]; omega
                    dsimp only [kittenAssignStep]
                    by_cases h1 : (lit ^^^ 1#32).toNat = nl.toNat
                    · rw [h1, List.getElem?_set_self (by simp [hnl_len])]
                    · have hne0 : lit.toNat ≠ nl.toNat := fun h => by
                        rw [h, hnl_f] at hun; cases hun
                      rw [List.getElem?_set_ne h1, List.getElem?_set_ne hne0]; exact hnl_f,
                  k1_prop_cursor_of_assign hwc, hm2⟩

/-! ## 5. Non-Binary Replacement Scan Loop Helper (`k1_prop_scan`) -/

@[expose, reducible] public noncomputable def k1PropScanExpr
    {ts : List Ty} (B2 : Cont [i32, i32, i32])
    (E : KittenSub) (kPtr cl : BitVec 64) (sz : BitVec 32) :
    Expr Val Cont ts :=
  Expr.group (sig := [[i32]])
    (fun Js_4 => Blocks.cons (fun p_98 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
          args := (Arg.var p_98.fst, Arg.var sz, ()) } fun p_99 =>
      Expr.jnz (Arg.var p_99.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_98.fst, ()) }
          fun p_101 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_101.fst, Arg.imm 4, ()) }
          fun p_102 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var cl, Arg.var p_102.fst, ()) } fun p_103 =>
        Expr.load i32 (Arg.var p_103.fst) fun ld =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p.fst, ()) } fun p =>
        Expr.load i8 (Arg.var p.fst) fun ld_10 =>
        Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2, ()) } fun p =>
        Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_10, ()) }
          fun p_104 =>
        Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p.fst, ()) } fun p =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
            args := (Arg.var p_104.fst, Arg.var p.fst, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.jump B2 (Arg.var p_98.fst, Arg.var p_98.fst, Arg.var ld, ()))
          (Expr.let_
            { sig := [i32, i32], code := OpCode.add i32,
              args := (Arg.var p_98.fst, Arg.imm 1, ()) } fun p =>
          Expr.jump Js_4.fst (Arg.var p.fst, ())))
        (Expr.jump B2 (Arg.var p_98.fst, Arg.imm 4294967295, Arg.imm 0, ()))) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 2, ())

public theorem k1_prop_scan {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr cl : BitVec 64} {ksW : KittenState}
    {w off sz : BitVec 32} {Rfr : Mem 64 → Prop} {m : Mem 64}
    (B2 : Cont [i32, i32, i32])
    (hE : E.Valid) (hinvW : KittenInv E.cap P ksW) (w_mv : ksW.max_v = E.mv32)
    (hw0_nc : w.toNat / 2 < ksW.nc.toNat)
    (hoff : off = ksW.clOff[w.toNat / 2]?.getD 0#32)
    (hsz : sz = (ksW.clSz[w.toNat / 2]?.getD 0#32 &&& 0x3FFF#32))
    (hcl : cl = kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.setWidth 64 off * 4)
    (hsz_ge : 2 ≤ kittenClauseSize ksW (w.toNat / 2))
    (har_ok : ∀ idx < kittenClauseSize ksW (w.toNat / 2),
      kittenClauseOff ksW (w.toNat / 2) + idx < E.acap ∧
      (ksW.arena[kittenClauseOff ksW (w.toNat / 2) + idx]?.getD 0#32).toNat < 2 * ksW.nv.toNat)
    (hm : (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ksW.vals ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksW.arena ⋆ Rfr)) m)
    (hB2 : ∀ b m', (m' = m ∧
      ((b.2.1 = 0xFFFFFFFF#32 ∧ ∀ q, 2 ≤ q → q < sz.toNat →
        ksW.vals[(ksW.arena[off.toNat + q]?.getD 0#32).toNat]? = some 2#8) ∨
       (2 ≤ b.2.1.toNat ∧ b.2.1.toNat < sz.toNat ∧
        b.2.2.1 = ksW.arena[off.toNat + b.2.1.toNat]?.getD 0#32 ∧
        ksW.vals[b.2.2.1.toNat]? ≠ some 2#8))) → B2 b m') :
    wp Γ Q X (k1PropScanExpr B2 E kPtr cl sz) m := by
  have hac_b := kittenSub_acap_bounds hE
  have hshW := kittenInv_shapes_at hE hinvW w_mv
  have hclW := kittenInv_clauses_at hE hinvW w_mv
  have hnvW := hclW.nv_le
  dsimp only [k1PropScanExpr]
  subst hoff hsz hcl
  let sz := ksW.clSz[w.toNat / 2]?.getD 0#32 &&& 0x3FFF#32
  let off := ksW.clOff[w.toNat / 2]?.getD 0#32
  refine wp_while_state (ts := [i32]) (α := BitVec 32)
    (fun r => (r, ())) (fun r => sz.toNat - r.toNat)
    (fun r mb => mb = m ∧ r.toNat ≤ sz.toNat ∧ 2 ≤ r.toNat ∧
      ∀ q, 2 ≤ q → q < r.toNat →
        ksW.vals[(ksW.arena[off.toNat + q]?.getD 0#32).toNat]? = some 2#8) ?_ ?_
  · intro L2 hL2
    exact wp_jump_state (proj := fun r : BitVec 32 => (r, ())) 2#32 rfl
      (hL2 2#32 m ⟨rfl, by dsimp only [sz]; simpa [kittenClauseSize] using hsz_ge,
        by decide, fun _ h1 h2 => by simp at h2; omega⟩)
  · rintro L2 r m1 ⟨hm_eq, hr_le, hr2, hq2⟩ ih
    rw [Blocks.get_here]; dsimp only at hm_eq hr_le hr2 hq2 ⊢
    subst m1
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hr_lt : r.toNat < sz.toNat := by assumption
          obtain ⟨hr_cap, hr_lit⟩ := har_ok r.toNat hr_lt
          have hco : (off + r).toNat = off.toNat + r.toNat := by
            have := hclW.alen_le; unfold dimacsBound at hac_b
            change off.toNat + r.toNat < E.acap at hr_cap; grind
          have hr_ar : (off + r).toNat < ksW.arena.length := by
            rw [hshW.arena_len, hco]; exact hr_cap
          have hcand_mv2 : (ksW.arena[(off + r).toNat]'hr_ar).toNat < ksW.vals.length := by
            rw [hshW.vals_len]
            have har_g : ksW.arena[(off + r).toNat]?.getD 0#32 =
                ksW.arena[(off + r).toNat]'hr_ar := by
              rw [List.getElem?_eq_getElem hr_ar, Option.getD_some]
            have : (ksW.arena[(off + r).toNat]'hr_ar).toNat < 2 * ksW.nv.toNat := by
              rw [← har_g, hco]; exact hr_lit
            omega
          have hr1_wrap : (r + 1#32).toNat = r.toNat + 1 := by
            have := (hclW.cl_wf (w.toNat / 2) hw0_nc).1
            have := hclW.alen_le; unfold dimacsBound at hac_b
            have : sz.toNat < 2 ^ 28 := by change kittenClauseSize ksW (w.toNat / 2) < 2 ^ 28; omega
            grind
          let cand := ksW.arena[(off + r).toNat]'hr_ar
          have hcand_get : ksW.arena[off.toNat + r.toNat]?.getD 0#32 = cand := by
            rw [← hco, List.getElem?_eq_getElem hr_ar, Option.getD_some]
          have hcl_r : kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.setWidth 64 off * 4 +
              BitVec.setWidth 64 r * 4 =
              kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.setWidth 64 (off + r) * 4 := by
            unfold dimacsBound at hac_b; change off.toNat + r.toNat < E.acap at hr_cap; grind
          rw [hcl_r]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hsw_ne2 : BitVec.setWidth 32 (ksW.vals[cand.toNat]'hcand_mv2) ≠
                    BitVec.ofNat 32 2 := by assumption
                have hc8_ne := k1_u8_ne_of_sw32 (by decide) hsw_ne2
                have hc_ne2 : ksW.vals[cand.toNat]? ≠ some 2#8 := fun h => by
                  rw [List.getElem?_eq_getElem hcand_mv2] at h
                  exact hc8_ne (Option.some.inj h)
                exact ⟨rfl, Or.inr ⟨hr2, hr_lt, hcand_get.symm, hc_ne2⟩⟩
            · ftactic => rw [show (r + (1 : BitVec 32)).toNat = r.toNat + 1 from hr1_wrap]; omega
            · ftactic =>
                have hr1' : (r + (1 : BitVec 32)).toNat = r.toNat + 1 := hr1_wrap
                have hco_raw : ((ksW.clOff[w.toNat / 2]?.getD 0#32).toNat + r.toNat) % 2 ^ 32 =
                    (off + r).toNat := (BitVec.toNat_add _ _).symm
                have hcand_eq :
                    ksW.arena[((ksW.clOff[w.toNat / 2]?.getD 0#32).toNat + r.toNat) % 2 ^ 32] =
                      cand := by
                  dsimp only [cand]; simp only [hco_raw]
                have hsw2 : BitVec.setWidth 32 (ksW.vals[cand.toNat]'hcand_mv2) =
                    BitVec.ofNat 32 2 := by
                  simpa [hcand_eq] using hc
                have hc8 := k1_u8_of_sw32 (by decide) hsw2
                refine ⟨rfl, by rw [hr1']; omega, by rw [hr1']; omega,
                  fun q hq1 hq2' => ?_⟩
                rw [hr1'] at hq2'
                by_cases hqr : q = r.toNat
                · subst hqr; rw [hcand_get, List.getElem?_eq_getElem hcand_mv2]
                  exact congrArg some hc8
                · exact hq2 q hq1 (by omega)
      · ftactic =>
          have hr_eq : r.toNat = sz.toNat := by
            have hn : ¬ (r.toNat < sz.toNat) := by assumption
            omega
          exact ⟨rfl, Or.inl ⟨rfl, fun q hq1 hq2' => hq2 q hq1 (hr_eq ▸ hq2')⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
