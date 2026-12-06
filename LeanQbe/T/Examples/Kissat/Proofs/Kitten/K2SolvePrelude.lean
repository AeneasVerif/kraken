/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_record_inconsistent_cid
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_propagate
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Solve
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Analyze
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# V2 Prelude WP Proof for `kitten_solve` (`Proofs.Kitten.K2SolvePrelude`)

Certifies the V2 `kitten_solve` prelude (initial `best_st`, trail unassign loop, dead unit-clear
loop, header reset, `incons` check, `fail_cid = -1`, `tick_lim`, unit-assign loop, and initial
`kitten_propagate` with `kitten_record_inconsistent_cid`) under `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Prelude Memory View & Pointer Helpers -/

private def k2PreRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) : Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
    (kittenInterleave ks.wnext ks.wblit) ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail

@[reducible] private def K2PreMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
            (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                    (Eq (h.At hp) ⋆ (k2PreRest E kPtr ks ⋆ R))))))))))

private theorem kittenMem_eq_pre (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop) :
    (kittenMem E kPtr ks ⋆ (Eq (h.At hp) ⋆ R)) = K2PreMem E kPtr ks h hp R := by
  funext m; apply propext
  unfold kittenMem K2PreMem k2PreRest
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem k2SolveMem_eq_pre (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop) :
    K2SolveMem E kPtr ks h hp R = K2PreMem E kPtr ks h hp R := by
  rw [← kittenMem_eq_solve, kittenMem_eq_pre]

public theorem k2s_ptr_cloff (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64
        ((32#32 + 12#32 * E.mv32) + (E.mv32 >>> 1) + (E.mc32 <<< 2)) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) :=
  k2a_ptr_cloff kPtr hE

public theorem k2s_ptr_clsz (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.ofNat 64 (4 * E.oClOff) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClSz) := by
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  have := kittenSub_mc32_toNat hE; unfold KittenSub.oClSz; grind

public theorem k2s_ptr_wtail (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.ofNat 64 (4 * E.oClSz) + BitVec.setWidth 64 E.mc32 * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oWTail) := by
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  have := kittenSub_mc32_toNat hE; unfold KittenSub.oWTail; grind

public theorem k2s_ptr_units (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.ofNat 64 (4 * E.oWTail) + BitVec.setWidth 64 (E.mv32 <<< 1) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oUnits) := by
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  have := kittenSub_mv32_toNat hE; unfold KittenSub.oUnits KittenSub.oWTail; grind

public theorem k2s_ptr_arena (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.ofNat 64 (4 * E.oWTail) + BitVec.setWidth 64 (3#32 * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oArena) := by
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  have := kittenSub_mv32_toNat hE; unfold KittenSub.oArena KittenSub.oWTail; grind

/-! ## 2. Pure Helpers for Prelude Loops -/

private theorem k2_unit_clause_lits {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {ui : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hui : ui.toNat < (ks.hdrTail[4]?.getD 0#32).toNat) :
    let hsh := kittenInv_shapes_at hE hinv hmv
    let hcl := kittenInv_clauses_at hE hinv hmv
    have hui_u : ui.toNat < ks.units.length := by
      rw [hsh.units_len]; have := hcl.nunits_le; omega
    let uc := ks.units[ui.toNat]'hui_u
    have huc_co : uc.toNat < ks.clOff.length := by
      rw [hsh.clOff_len]
      have h1 := (hcl.units_ok ui.toNat hui).1
      rw [List.getElem?_eq_getElem hui_u, Option.getD_some] at h1
      change uc.toNat < ks.nc.toNat at h1
      have := hcl.nc_le; omega
    let off := ks.clOff[uc.toNat]'huc_co
    have hoff_ar : off.toNat < ks.arena.length := by
      rw [hsh.arena_len]
      have huok := hcl.units_ok ui.toNat hui
      rw [List.getElem?_eq_getElem hui_u, Option.getD_some] at huok
      have hwf := (hcl.cl_wf uc.toNat huok.1).1
      unfold kittenClauseOff at hwf
      rw [List.getElem?_eq_getElem huc_co, Option.getD_some, huok.2] at hwf
      change off.toNat + 1 ≤ ks.alen.toNat at hwf
      have := hcl.alen_le; omega
    let u := ks.arena[off.toNat]'hoff_ar
    uc.toNat < ks.nc.toNat ∧
    kittenClauseLits ks uc.toNat = [u.toNat] ∧
    u.toNat < 2 * ks.nv.toNat ∧
    u.toNat < ks.vals.length := by
  intro hsh hcl hui_u uc huc_co off hoff_ar u
  have huok := hcl.units_ok ui.toNat hui
  rw [List.getElem?_eq_getElem hui_u, Option.getD_some] at huok
  have hwf := hcl.cl_wf uc.toNat huok.1
  have hoff_eq : kittenClauseOff ks uc.toNat = off.toNat := by
    unfold kittenClauseOff; rw [List.getElem?_eq_getElem huc_co, Option.getD_some]
  have htk1 : (ks.arena.drop off.toNat).take 1 = [u] := by
    cases hd : ks.arena.drop off.toNat with
    | nil =>
      have hl := congrArg List.length hd
      simp only [List.length_drop, List.length_nil] at hl; omega
    | cons x xs =>
      simp only [List.take]
      have h0 : (ks.arena.drop off.toNat)[0]'(by rw [hd]; simp) = x := by simp [hd]
      simp only [List.getElem_drop, Nat.add_zero] at h0
      exact congrArg (fun a => [a]) h0.symm
  have hlits : kittenClauseLits ks uc.toNat = [u.toNat] := by
    unfold kittenClauseLits; rw [hoff_eq, huok.2, htk1]; rfl
  have hu_lt : u.toNat < 2 * ks.nv.toNat := hwf.2.1 u.toNat (by rw [hlits]; simp)
  have hu_vl : u.toNat < ks.vals.length := by
    rw [hsh.vals_len]; have := hcl.nv_le; omega
  exact ⟨huok.1, hlits, hu_lt, hu_vl⟩

private structure K2PreL1Inv (E : KittenSub) (ks0 : KittenState) (ti : BitVec 32)
    (vl : List (BitVec 8)) (lv rs : List (BitVec 32)) : Prop where
  hti_le : ti.toNat ≤ ks0.trl_end.toNat
  hvl_len : vl.length = 2 * E.effV
  hlv_len : lv.length = E.effV
  hrs_len : rs.length = E.effV
  hvl_clr : ∀ l < 2 * ks0.nv.toNat,
    (∃ j < ti.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 = l / 2) → vl[l]? = some 0#8
  hvl_keep : ∀ l < 2 * ks0.nv.toNat,
    (∀ j < ti.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 ≠ l / 2) → vl[l]? = ks0.vals[l]?
  hvr_clr : ∀ v < ks0.nv.toNat,
    (∃ j < ti.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 = v) →
    lv[v]? = some 0#32 ∧ rs[v]? = some 0xFFFFFFFF#32
  hvr_keep : ∀ v < ks0.nv.toNat,
    (∀ j < ti.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 ≠ v) →
    lv[v]? = ks0.lvlArr[v]? ∧ rs[v]? = ks0.rsn[v]?
  htail : ∀ w, ks0.nv.toNat ≤ w → w < E.effV →
    lv[w]? = ks0.lvlArr[w]? ∧ rs[w]? = ks0.rsn[w]? ∧
    vl[2 * w]? = ks0.vals[2 * w]? ∧ vl[2 * w + 1]? = ks0.vals[2 * w + 1]?

private theorem k2_pre_l1_step {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 : KittenState}
    {ti : BitVec 32} {vl : List (BitVec 8)} {lv rs : List (BitVec 32)}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (hl1 : K2PreL1Inv E ks0 ti vl lv rs) (hti_lt : ti.toNat < ks0.trl_end.toNat) :
    let hsh0 := kittenInv_shapes_at hE hinv0 hmv0
    let hcl0 := kittenInv_clauses_at hE hinv0 hmv0
    have hti_trl : ti.toNat < ks0.trl.length := by
      rw [hsh0.trl_len]; have := hinv0.assign.trl_end_le; have := hcl0.nv_le; omega
    let lit := ks0.trl[ti.toNat]'hti_trl
    have hlit_lt : lit.toNat < 2 * ks0.nv.toNat := by
      have hmem : lit.toNat ∈ kittenTrailLits ks0 := by
        have hte_l : ks0.trl_end.toNat ≤ ks0.trl.length := by
          rw [hsh0.trl_len]; have := hinv0.assign.trl_end_le; have := hcl0.nv_le; omega
        have h := kitten_mem_trailLits_of_lt hti_lt hte_l
        rwa [List.getElem?_eq_getElem hti_trl, Option.getD_some] at h
      exact hinv0.assign.trl_lt _ hmem
    have hlit_vl : lit.toNat < vl.length := by rw [hl1.hvl_len]; have := hcl0.nv_le; omega
    let v := lit >>> (1 : BitVec 32)
    vl[lit.toNat]'hlit_vl ≠ 0#8 ∧
    v.toNat = lit.toNat / 2 ∧
    v.toNat < ks0.nv.toNat ∧
    (lit ^^^ 1#32).toNat < 2 * ks0.nv.toNat ∧
    (ti + 1#32).toNat = ti.toNat + 1 ∧
    K2PreL1Inv E ks0 (ti + 1#32)
      ((vl.set lit.toNat 0#8).set (lit ^^^ 1#32).toNat 0#8)
      (lv.set v.toNat 0#32)
      (rs.set v.toNat 0xFFFFFFFF#32) := by
  intro hsh0 hcl0 hti_trl lit hlit_lt hlit_vl v
  have hnv_le := hcl0.nv_le
  have hmE := (kittenSub_effV_bounds hE).2.1
  have hte_le := hinv0.assign.trl_end_le
  have hte_l : ks0.trl_end.toNat ≤ ks0.trl.length := by rw [hsh0.trl_len]; omega
  have hnot_prev : ∀ j < ti.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 := by
    intro j hj heq
    have hnd := hinv0.assign.trl_nodup
    unfold kittenTrailLits List.Nodup at hnd
    rw [List.map_map, List.pairwise_iff_getElem] at hnd
    have hlen : ((ks0.trl.take ks0.trl_end.toNat).map ((· / 2) ∘ BitVec.toNat)).length =
        ks0.trl_end.toNat := by simp [List.length_take, Nat.min_eq_left hte_l]
    have hj_l : j < ks0.trl.length := by omega
    have hne := hnd j ti.toNat (by rw [hlen]; omega) (by rw [hlen]; omega) hj
    simp only [List.getElem_map, List.getElem_take, Function.comp_apply] at hne
    rw [List.getElem?_eq_getElem hj_l, Option.getD_some] at heq
    exact hne heq
  have hvl_eq : vl[lit.toNat]? = ks0.vals[lit.toNat]? := hl1.hvl_keep lit.toNat hlit_lt hnot_prev
  have hvl_ne : vl[lit.toNat]'hlit_vl ≠ 0#8 := by
    have hnz : ks0.vals[lit.toNat]?.getD 0#8 ≠ 0#8 :=
      (hinv0.assign.vals_nz_iff_trl lit.toNat hlit_lt).mpr
        ⟨ti.toNat, hti_lt, by rw [List.getElem?_eq_getElem hti_trl, Option.getD_some]⟩
    rw [← hvl_eq, List.getElem?_eq_getElem hlit_vl, Option.getD_some] at hnz
    exact hnz
  have hv_nat : v.toNat = lit.toNat / 2 := by dsimp only [v]; grind
  have hxor_nat : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by simp [BitVec.toNat_xor]
  have hxor_lt : (lit ^^^ 1#32).toNat < 2 * ks0.nv.toNat := by
    rw [hxor_nat]
    rcases k1_nat_xor1_cases lit.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hti1 : (ti + 1#32).toNat = ti.toNat + 1 := by bv_omega
  have hvl_l1 : (vl.set lit.toNat 0#8).length = 2 * E.effV := by simp [hl1.hvl_len]
  have hxor_vl : (lit ^^^ 1#32).toNat < (vl.set lit.toNat 0#8).length := by rw [hvl_l1]; omega
  refine ⟨hvl_ne, hv_nat, by omega, hxor_lt, hti1,
    ⟨by rw [hti1]; omega, by simp [hl1.hvl_len], by simp [hl1.hlv_len], by simp [hl1.hrs_len],
     ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro l hl ⟨j, hj, hjd⟩
    rw [hti1] at hj
    by_cases hjt : j = ti.toNat
    · subst hjt
      rw [List.getElem?_eq_getElem hti_trl, Option.getD_some] at hjd
      have hjd' : lit.toNat / 2 = l / 2 := hjd
      have hl_cases : l = lit.toNat ∨ l = (lit ^^^ 1#32).toNat := by
        rw [hxor_nat]
        rcases k1_nat_xor1_cases lit.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      rcases hl_cases with rfl | rfl
      · have hne : lit.toNat ≠ (lit ^^^ 1#32).toNat := by
          rw [hxor_nat]; rcases k1_nat_xor1_cases lit.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        rw [List.getElem?_set_ne hne.symm, List.getElem?_set_self hlit_vl]
      · rw [List.getElem?_set_self hxor_vl]
    · have hne1 : l ≠ (lit ^^^ 1#32).toNat := fun heq => by
        have : l / 2 = lit.toNat / 2 := by
          rw [heq, hxor_nat]; rcases k1_nat_xor1_cases lit.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        exact hnot_prev j (by omega) (hjd.trans this)
      have hne2 : l ≠ lit.toNat := fun heq =>
        hnot_prev j (by omega) (hjd.trans (by rw [heq]))
      rw [List.getElem?_set_ne hne1.symm, List.getElem?_set_ne hne2.symm]
      exact hl1.hvl_clr l hl ⟨j, by omega, hjd⟩
  · intro l hl hno
    have hnot_t : lit.toNat / 2 ≠ l / 2 := by
      have h := hno ti.toNat (by rw [hti1]; omega)
      rwa [List.getElem?_eq_getElem hti_trl, Option.getD_some] at h
    have hne1 : l ≠ (lit ^^^ 1#32).toNat := fun heq => hnot_t (by
      rw [heq, hxor_nat]; rcases k1_nat_xor1_cases lit.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    have hne2 : l ≠ lit.toNat := fun heq => hnot_t (by rw [heq])
    rw [List.getElem?_set_ne hne1.symm, List.getElem?_set_ne hne2.symm]
    exact hl1.hvl_keep l hl (fun j hj => hno j (by rw [hti1]; omega))
  · intro u hu ⟨j, hj, hjd⟩
    rw [hti1] at hj
    by_cases hjt : j = ti.toNat
    · subst hjt
      rw [List.getElem?_eq_getElem hti_trl, Option.getD_some] at hjd
      have hjd' : lit.toNat / 2 = u := hjd
      have hu_eq : u = v.toNat := by omega
      subst hu_eq
      exact ⟨List.getElem?_set_self (by rw [hl1.hlv_len]; omega),
        List.getElem?_set_self (by rw [hl1.hrs_len]; omega)⟩
    · have hne : u ≠ v.toNat := fun heq =>
        hnot_prev j (by omega) (hjd.trans (by omega))
      rw [List.getElem?_set_ne hne.symm, List.getElem?_set_ne hne.symm]
      exact hl1.hvr_clr u hu ⟨j, by omega, hjd⟩
  · intro u hu hno
    have hnot_t : lit.toNat / 2 ≠ u := by
      have h := hno ti.toNat (by rw [hti1]; omega)
      rwa [List.getElem?_eq_getElem hti_trl, Option.getD_some] at h
    have hne : u ≠ v.toNat := by omega
    rw [List.getElem?_set_ne hne.symm, List.getElem?_set_ne hne.symm]
    exact hl1.hvr_keep u hu (fun j hj => hno j (by rw [hti1]; omega))
  · intro w hw1 hw2
    obtain ⟨h1, h2, h3, h4⟩ := hl1.htail w hw1 hw2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.getElem?_set_ne (by omega)]; exact h1
    · rw [List.getElem?_set_ne (by omega)]; exact h2
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact h3
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact h4

private theorem k2_pre_l1_exit {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 : KittenState}
    {vl : List (BitVec 8)} {lv rs : List (BitVec 32)}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (hl1 : K2PreL1Inv E ks0 ks0.trl_end vl lv rs) :
    ks0.unass + ks0.trl_end = ks0.nv ∧
    (∀ l < 2 * ks0.nv.toNat, vl[l]? = some 0#8) ∧
    (∀ v < ks0.nv.toNat, lv[v]?.getD 0#32 = 0#32) ∧
    (∀ v < ks0.nv.toNat, rs[v]?.getD 0#32 = 0xFFFFFFFF#32) := by
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  have hmE := (kittenSub_effV_bounds hE).2.1
  have hnv_le := hcl0.nv_le
  have hunass_eq : ks0.unass + ks0.trl_end = ks0.nv := by
    apply BitVec.eq_of_toNat_eq
    have := hinv0.assign.unass_eq
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact this
  have hvl_all : ∀ l < 2 * ks0.nv.toNat, vl[l]? = some 0#8 := by
    intro l hl
    by_cases hnz : ks0.vals[l]?.getD 0#8 = 0#8
    · by_cases hex : ∃ j < ks0.trl_end.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 = l / 2
      · exact hl1.hvl_clr l hl hex
      · have hno : ∀ j < ks0.trl_end.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 ≠ l / 2 :=
          fun j hj heq => hex ⟨j, hj, heq⟩
        rw [hl1.hvl_keep l hl hno]
        have hl_s : l < ks0.vals.length := by rw [hsh0.vals_len]; omega
        rw [List.getElem?_eq_getElem hl_s, Option.getD_some] at hnz
        rw [List.getElem?_eq_getElem hl_s, hnz]
    · exact hl1.hvl_clr l hl ((hinv0.assign.vals_nz_iff_trl l hl).mp hnz)
  have hvr_all : ∀ v < ks0.nv.toNat,
      lv[v]?.getD 0#32 = 0#32 ∧ rs[v]?.getD 0#32 = 0xFFFFFFFF#32 := by
    intro v hv
    by_cases hex : ∃ j < ks0.trl_end.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 = v
    · obtain ⟨h1, h2⟩ := hl1.hvr_clr v hv hex
      rw [h1, h2]; exact ⟨rfl, rfl⟩
    · have hno : ∀ j < ks0.trl_end.toNat, (ks0.trl[j]?.getD 0#32).toNat / 2 ≠ v :=
        fun j hj heq => hex ⟨j, hj, heq⟩
      have h0 : ks0.vals[2 * v]?.getD 0#8 = 0#8 :=
        Classical.byContradiction fun hnz => by
          obtain ⟨j, hj, hjd⟩ := (hinv0.assign.vals_nz_iff_trl (2 * v) (by omega)).mp hnz
          exact hno j hj (by omega)
      obtain ⟨h1, h2⟩ := hl1.hvr_keep v hv hno
      rw [h1, h2]; exact hinv0.assign.unass_lvl_zero v hv h0
  exact ⟨hunass_eq, hvl_all, fun v hv => (hvr_all v hv).1, fun v hv => (hvr_all v hv).2⟩

/-! ## 3. Reusable AST Definitions for Prelude Loops -/

@[expose, reducible] public def k2PreLoop1Expr (E : KittenSub) (kPtr : BitVec 64)
    (te best_v0 best_st0 : BitVec 32)
    (afterLoop1 : Tup Val [i32, i32, i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i32, i32]])
    (fun Js_100 => Blocks.cons (fun p_101 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p_101.snd.snd.fst, Arg.var te, ()) } fun p_102 =>
      Expr.jnz (Arg.var p_102.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                     args := (Arg.var p_101.snd.snd.fst, ()) } fun p_103 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_103.fst, Arg.imm 4, ()) } fun p_104 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oTrl)),
                      Arg.var p_104.fst, ()) } fun p_105 =>
        Expr.load i32 (Arg.var p_105.fst) fun ld_106 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                    args := (Arg.var ld_106, Arg.imm 1, ()) } fun p_107 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var p_101.snd.snd.fst, Arg.imm 1, ()) } fun p_108 =>
        Expr.group (sig := [[i32, i32]])
          (fun _ => Blocks.cons (fun p_110 =>
            Expr.jump Js_100.fst (Arg.var p_110.fst, Arg.var p_110.snd.fst,
              Arg.var p_108.fst, ())) Blocks.nil)
          fun Js_111 =>
          Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_106, ()) }
            fun p_112 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                        Arg.var p_112.fst, ()) } fun p_113 =>
          Expr.load i8 (Arg.var p_113.fst) fun ld_114 =>
          Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
            fun p_115 =>
          Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_114, ()) }
            fun p_116 =>
          Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_115.fst, ()) }
            fun p_117 =>
          Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                      args := (Arg.var p_116.fst, Arg.var p_117.fst, ()) } fun p_118 =>
          Expr.jnz (Arg.var p_118.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_106, ()) }
               fun p_119 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                          Arg.var p_119.fst, ()) } fun p_120 =>
            Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
              fun p_121 =>
            Expr.store (t := i8) (Arg.var p_121.fst) (Arg.var p_120.fst)
              (Expr.let_ { sig := [i32, i32], code := OpCode.xor i32,
                           args := (Arg.var ld_106, Arg.imm 1, ()) } fun p_122 =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_122.fst, ()) }
                fun p_123 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                            Arg.var p_123.fst, ()) } fun p_124 =>
              Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                fun p_125 =>
              Expr.store (t := i8) (Arg.var p_125.fst) (Arg.var p_124.fst)
                (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                             args := (Arg.var p_107.fst, ()) } fun p_126 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_126.fst, Arg.imm 4, ()) } fun p_127 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oLvl)),
                              Arg.var p_127.fst, ()) } fun p_128 =>
                Expr.store (t := i32) (Arg.imm 0) (Arg.var p_128.fst)
                  (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                               args := (Arg.var p_107.fst, ()) } fun p_129 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p_129.fst, Arg.imm 4, ()) } fun p_130 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oRsn)),
                                Arg.var p_130.fst, ()) } fun p_131 =>
                  Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_131.fst)
                    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 5, ()) }
                       fun p_132 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p_132.fst, Arg.imm 4, ()) } fun p_133 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var kPtr, Arg.var p_133.fst, ()) } fun p_134 =>
                    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 5, ()) }
                      fun p_135 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p_135.fst, Arg.imm 4, ()) } fun p_136 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var kPtr, Arg.var p_136.fst, ()) } fun p_137 =>
                    Expr.load i32 (Arg.var p_137.fst) fun ld_138 =>
                    Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                args := (Arg.var ld_138, Arg.imm 1, ()) } fun p_139 =>
                    Expr.store (t := i32) (Arg.var p_139.fst) (Arg.var p_134.fst)
                      (Expr.group (sig := [[i32, i32]])
                        (fun _ => Blocks.cons (fun p_141 =>
                          Expr.jump Js_111.fst (Arg.var p_141.fst,
                            Arg.var p_141.snd.fst, ())) Blocks.nil)
                        fun Js_142 =>
                        Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                    args := (Arg.var p_107.fst, ()) } fun p_143 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p_143.fst, Arg.imm 4, ()) } fun p_144 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)),
                                      Arg.var p_144.fst, ()) } fun p_145 =>
                        Expr.load i32 (Arg.var p_145.fst) fun ld_146 =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                                    args := (Arg.var ld_146, Arg.var p_101.snd.fst, ()) }
                          fun p_147 =>
                        Expr.jnz (Arg.var p_147.fst)
                          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                       args := (Arg.var p_107.fst, ()) } fun p_148 =>
                          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                      args := (Arg.var p_148.fst, Arg.imm 4, ()) } fun p_149 =>
                          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)),
                                        Arg.var p_149.fst, ()) } fun p_150 =>
                          Expr.load i32 (Arg.var p_150.fst) fun ld_151 =>
                          Expr.jump Js_142.fst (Arg.var p_107.fst, Arg.var ld_151, ()))
                          (Expr.jump Js_142.fst (Arg.var p_101.fst,
                            Arg.var p_101.snd.fst, ()))))))))
            (Expr.jump Js_111.fst (Arg.var p_101.fst, Arg.var p_101.snd.fst, ())))
        (afterLoop1 p_101)) Blocks.nil)
    fun Js_544 =>
    Expr.jump Js_544.fst (Arg.var best_v0, Arg.var best_st0, Arg.imm 0, ())

@[expose, reducible] public def k2PreLoop2Expr (E : KittenSub) (kPtr : BitVec 64)
    (nunits bv0 bs0 : BitVec 32)
    (afterLoop2 : Tup Val [i32, i32, i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32, i32, i32]])
    (fun Js_156 => Blocks.cons (fun p_157 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
          args := (Arg.var p_157.snd.snd.fst, Arg.var nunits, ()) } fun p_158 =>
      Expr.jnz (Arg.var p_158.fst)
        (Expr.let_
          { sig := [i32], code := OpCode.zext 32 64,
            args := (Arg.var p_157.snd.snd.fst, ()) } fun p_159 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_159.fst, Arg.imm 4, ()) } fun p_160 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oUnits)),
              Arg.var p_160.fst, ()) } fun p_161 =>
        Expr.load i32 (Arg.var p_161.fst) fun ld_162 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.add i32,
            args := (Arg.var p_157.snd.snd.fst, Arg.imm 1, ()) } fun p_163 =>
        Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_162, ()) } fun p_164 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_164.fst, Arg.imm 4, ()) } fun p_165 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)),
              Arg.var p_165.fst, ()) } fun p_166 =>
        Expr.load i32 (Arg.var p_166.fst) fun ld_167 =>
        Expr.let_
          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_167, ()) } fun p_168 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_168.fst, Arg.imm 4, ()) } fun p_169 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
              Arg.var p_169.fst, ()) } fun p_170 =>
        Expr.load i32 (Arg.var p_170.fst) fun ld_171 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.lshr i32,
            args := (Arg.var ld_171, Arg.imm 1, ()) } fun p_172 =>
        Expr.group (sig := [[i32, i32]])
          (fun _ => Blocks.cons (fun p_174 =>
            Expr.jump Js_156.fst (Arg.var p_174.fst, Arg.var p_174.snd.fst,
              Arg.var p_163.fst, ())) Blocks.nil)
          fun Js_175 =>
          Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_171, ()) } fun p_176 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                Arg.var p_176.fst, ()) } fun p_177 =>
          Expr.load i8 (Arg.var p_177.fst) fun ld_178 =>
          Expr.let_
            { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_179 =>
          Expr.let_
            { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_178, ()) } fun p_180 =>
          Expr.let_
            { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_179.fst, ()) } fun p_181 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.sgt i32 Ty.bool rfl,
              args := (Arg.var p_180.fst, Arg.var p_181.fst, ()) } fun p_182 =>
          Expr.jnz (Arg.var p_182.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var ld_171, ()) } fun p_183 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                  Arg.var p_183.fst, ()) } fun p_184 =>
            Expr.let_
              { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_185 =>
            Expr.store (t := i8) (Arg.var p_185.fst) (Arg.var p_184.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.xor i32,
                  args := (Arg.var ld_171, Arg.imm 1, ()) } fun p_186 =>
              Expr.let_
                { sig := [i32], code := OpCode.zext 32 64,
                  args := (Arg.var p_186.fst, ()) } fun p_187 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                    Arg.var p_187.fst, ()) } fun p_188 =>
              Expr.let_
                { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_189 =>
              Expr.store (t := i8) (Arg.var p_189.fst) (Arg.var p_188.fst)
                (Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var p_172.fst, ()) } fun p_190 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_190.fst, Arg.imm 4, ()) } fun p_191 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oLvl)),
                      Arg.var p_191.fst, ()) } fun p_192 =>
                Expr.store (t := i32) (Arg.imm 0) (Arg.var p_192.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p_172.fst, ()) } fun p_193 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_193.fst, Arg.imm 4, ()) } fun p_194 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oRsn)),
                        Arg.var p_194.fst, ()) } fun p_195 =>
                  Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_195.fst)
                    (Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.imm 5, ()) } fun p_196 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_196.fst, Arg.imm 4, ()) } fun p_197 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var kPtr, Arg.var p_197.fst, ()) } fun p_198 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.imm 5, ()) } fun p_199 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_199.fst, Arg.imm 4, ()) } fun p_200 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var kPtr, Arg.var p_200.fst, ()) } fun p_201 =>
                    Expr.load i32 (Arg.var p_201.fst) fun ld_202 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var ld_202, Arg.imm 1, ()) } fun p_203 =>
                    Expr.store (t := i32) (Arg.var p_203.fst) (Arg.var p_198.fst)
                      (Expr.group (sig := [[i32, i32]])
                        (fun _ => Blocks.cons (fun p_205 =>
                          Expr.jump Js_175.fst (Arg.var p_205.fst,
                            Arg.var p_205.snd.fst, ())) Blocks.nil)
                        fun Js_206 =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var p_172.fst, ()) } fun p_207 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_207.fst, Arg.imm 4, ()) } fun p_208 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)),
                              Arg.var p_208.fst, ()) } fun p_209 =>
                        Expr.load i32 (Arg.var p_209.fst) fun ld_210 =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                            args := (Arg.var ld_210, Arg.var p_157.snd.fst, ()) } fun p_211 =>
                        Expr.jnz (Arg.var p_211.fst)
                          (Expr.let_
                            { sig := [i32], code := OpCode.zext 32 64,
                              args := (Arg.var p_172.fst, ()) } fun p_212 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p_212.fst, Arg.imm 4, ()) } fun p_213 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)),
                                Arg.var p_213.fst, ()) } fun p_214 =>
                          Expr.load i32 (Arg.var p_214.fst) fun ld_215 =>
                          Expr.jump Js_206.fst (Arg.var p_172.fst, Arg.var ld_215, ()))
                          (Expr.jump Js_206.fst (Arg.var p_157.fst,
                            Arg.var p_157.snd.fst, ()))))))))
            (Expr.jump Js_175.fst (Arg.var p_157.fst, Arg.var p_157.snd.fst, ())))
        (afterLoop2 p_157)) Blocks.nil)
    fun Js_543 =>
    Expr.jump Js_543.fst (Arg.var bv0, Arg.var bs0, Arg.imm 0, ())

@[expose, reducible] public def k2PreRecInconsExpr (kPtr : BitVec 64) (cid : BitVec 32) :
    Expr Val Cont [i64] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 26, ()) } fun p0 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p0.fst, Arg.imm 4, ()) }
    fun p1 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p1.fst, ()) }
    fun p2 =>
  Expr.call (as := [i64, i32]) (bs := [i32]) "kitten_record_inconsistent_cid"
    (Arg.var kPtr, Arg.var cid, ()) fun p3 =>
  Expr.store (t := i32) (Arg.var p3.fst) (Arg.var p2.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 6, ()) } fun p4 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p4.fst, Arg.imm 4, ()) }
      fun p5 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p5.fst, ()) }
      fun p6 =>
    Expr.store (t := i32) (Arg.imm 1) (Arg.var p6.fst)
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) } fun p7 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p7.fst, Arg.imm 4, ()) }
        fun p8 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p8.fst, ()) }
        fun p9 =>
      Expr.store (t := i32) (Arg.imm 20) (Arg.var p9.fst) (Expr.ret (Arg.imm 20, ()))))

@[expose, reducible] public def k2PreLoop3Expr (E : KittenSub) (kPtr : BitVec 64)
    (nunits : BitVec 32) (afterLoop3 : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]])
    (fun Js_253 => Blocks.cons (fun p_254 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p_254.fst, Arg.var nunits, ()) } fun p_255 =>
      Expr.jnz (Arg.var p_255.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_254.fst, ()) }
          fun p_256 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_256.fst, Arg.imm 4, ()) } fun p_257 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oUnits)),
                      Arg.var p_257.fst, ()) } fun p_258 =>
        Expr.load i32 (Arg.var p_258.fst) fun ld_259 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var p_254.fst, Arg.imm 1, ()) } fun p_260 =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_259, ()) }
          fun p_261 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_261.fst, Arg.imm 4, ()) } fun p_262 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)),
                      Arg.var p_262.fst, ()) } fun p_263 =>
        Expr.load i32 (Arg.var p_263.fst) fun ld_264 =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_264, ()) }
          fun p_265 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_265.fst, Arg.imm 4, ()) } fun p_266 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                      Arg.var p_266.fst, ()) } fun p_267 =>
        Expr.load i32 (Arg.var p_267.fst) fun ld_268 =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_268, ()) }
          fun p_269 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                      Arg.var p_269.fst, ()) } fun p_270 =>
        Expr.load i8 (Arg.var p_270.fst) fun ld_271 =>
        Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) } fun p_272 =>
        Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_271, ()) }
          fun p_273 =>
        Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_272.fst, ()) }
          fun p_274 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                    args := (Arg.var p_273.fst, Arg.var p_274.fst, ()) } fun p_275 =>
        Expr.jnz (Arg.var p_275.fst)
          (Expr.jump Js_253.fst (Arg.var p_260.fst, ()))
          (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2, ()) }
            fun p_276 =>
          Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_271, ()) }
            fun p_277 =>
          Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_276.fst, ()) }
            fun p_278 =>
          Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                      args := (Arg.var p_277.fst, Arg.var p_278.fst, ()) } fun p_279 =>
          Expr.jnz (Arg.var p_279.fst)
            (k2PreRecInconsExpr kPtr ld_259)
            (Expr.call (as := [i64, i32, i32]) (bs := []) "kitten_assign"
              (Arg.var kPtr, Arg.var ld_268, Arg.var ld_259, ()) fun _ =>
            Expr.jump Js_253.fst (Arg.var p_260.fst, ()))))
        afterLoop3) Blocks.nil)
    fun Js_538 => Expr.jump Js_538.fst (Arg.imm 0, ())

/-! ## 4. Prelude Loop 1, Loop 2, & Loop 3 WP Lemmas -/

private theorem k2_pre_loop1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {best_v0 best_st0 : BitVec 32}
    {m0 : Mem 64} {afterLoop1 : Tup Val [i32, i32, i32] → Expr Val Cont [i64]}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (hm0 : K2PreMem E kPtr ks0 h hp Rtail m0)
    (hAfter : ∀ (bv bs : BitVec 32) (vl : List (BitVec 8)) (lv rs : List (BitVec 32))
      (m1 : Mem 64),
      K2PreL1Inv E ks0 ks0.trl_end vl lv rs →
      K2PreMem E kPtr { ks0 with vals := vl, lvlArr := lv, rsn := rs, unass := ks0.nv }
        h hp Rtail m1 →
      wp Γ Q X (afterLoop1 (bv, bs, ks0.trl_end, ())) m1) :
    wp Γ Q X (k2PreLoop1Expr E kPtr ks0.trl_end best_v0 best_st0 afterLoop1) m0 := by
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  let St := BitVec 32 × BitVec 32 × BitVec 32 ×
    List (BitVec 8) × List (BitVec 32) × List (BitVec 32)
  refine wp_while_state (ts := [i32, i32, i32]) (α := St)
    (fun st => (st.1, st.2.1, st.2.2.1, ()))
    (fun st => ks0.trl_end.toNat - st.2.2.1.toNat)
    (fun st m_s => K2PreL1Inv E ks0 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2 ∧
      K2PreMem E kPtr
        { ks0 with
          vals := st.2.2.2.1, lvlArr := st.2.2.2.2.1, rsn := st.2.2.2.2.2,
          unass := ks0.unass + st.2.2.1 } h hp Rtail m_s) ?_ ?_
  · intro J hJ
    refine wp_jump_state (proj := fun st : St => (st.1, st.2.1, st.2.2.1, ()))
      (best_v0, best_st0, 0#32, ks0.vals, ks0.lvlArr, ks0.rsn) rfl
      (hJ _ m0 ⟨⟨Nat.zero_le _, hsh0.vals_len, hsh0.lvlArr_len, hsh0.rsn_len,
        fun _ _ ⟨_, hj, _⟩ => by simp at hj,
        fun _ _ _ => rfl,
        fun _ _ ⟨_, hj, _⟩ => by simp at hj,
        fun _ _ _ => ⟨rfl, rfl⟩,
        fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩, by simpa using hm0⟩)
  · rintro J ⟨bv, bs, ti, vl, lv, rs⟩ m_s ⟨hl1, hm_s⟩ ih
    rw [Blocks.get_here]; dsimp only at hl1 hm_s ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hti_lt : ti.toNat < ks0.trl_end.toNat := by assumption
          have hti_trl : ti.toNat < ks0.trl.length := by
            rw [hsh0.trl_len]; have := hinv0.assign.trl_end_le; have := hcl0.nv_le; omega
          obtain ⟨hvl_ne, hv_nat, hv_lt, hxor_lt, hti1, hl1'⟩ :=
            k2_pre_l1_step hE hinv0 hmv0 hl1 hti_lt
          have hv_qs : (ks0.trl[ti.toNat]'hti_trl >>> (1 : BitVec 32)).toNat <
              ks0.qstampArr.length := by
            rw [hsh0.qstampArr_len]; have := hcl0.nv_le; omega
          have hnv_le := hcl0.nv_le
          have hvl_len := hl1.hvl_len
          have hlv_len := hl1.hlv_len
          have hrs_len := hl1.hrs_len
          have hlit_vl : (ks0.trl[ti.toNat]'hti_trl).toNat < vl.length := by
            rw [hvl_len]; have := hcl0.nv_le; omega
          have hxor_vl : (ks0.trl[ti.toNat]'hti_trl ^^^ 1#32).toNat < vl.length := by
            rw [hvl_len]; omega
          have hv_lv : (ks0.trl[ti.toNat]'hti_trl >>> (1 : BitVec 32)).toNat < lv.length := by
            rw [hlv_len]; omega
          have hv_rs : (ks0.trl[ti.toNat]'hti_trl >>> (1 : BitVec 32)).toNat < rs.length := by
            rw [hrs_len]; omega
          have hkh : (kittenHdrWords
              { ks0 with
                vals := vl, lvlArr := lv, rsn := rs, unass := ks0.unass + ti }).length = 32 :=
            kittenHdrWords_length hsh0.hdrTail_len
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_unroll_group fun J1 hJ1 => ?_
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i p1_h _ _ _ _ p2_h _ _ _ _ p3_h _ _ _ _ p4_h _ _ m_u _ p5_h _ hm_u
                    let ksCur : KittenState :=
                      { ks0 with vals := vl, lvlArr := lv, rsn := rs, unass := ks0.unass + ti }
                    have hhdr_u : (kittenHdrWords ksCur).set (20 / 4)
                          ((kittenHdrWords ksCur)[20 / 4] + 1#32) =
                        kittenHdrWords
                          { ks0 with
                            vals := (vl.set (ks0.trl[ti.toNat]'hti_trl).toNat 0#8).set
                              ((ks0.trl[ti.toNat]'hti_trl ^^^ 1#32).toNat) 0#8,
                            lvlArr := lv.set (ks0.trl[ti.toNat]'hti_trl >>> (1 : BitVec 32)).toNat
                              0#32,
                            rsn := rs.set (ks0.trl[ti.toNat]'hti_trl >>> (1 : BitVec 32)).toNat
                              0xFFFFFFFF#32,
                            unass := ks0.unass + (ti + 1#32) } := by
                      change (kittenHdrWords ksCur).set (20 / 4) (ks0.unass + ti + 1#32) = _
                      rw [k2_solve_hdr_set_unass, BitVec.add_assoc]; rfl
                    rw [p5_h, p4_h, p3_h, p2_h, p1_h] at hm_u
                    change (array (t := i32) kPtr
                        ((kittenHdrWords ksCur).set (20 / 4)
                          ((kittenHdrWords ksCur)[20 / 4] + 1#32)) ⋆ _) m_u at hm_u
                    rw [hhdr_u] at hm_u
                    refine wp_unroll_group fun J2 hJ2 => ?_
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact ih (_, _, ti + 1#32, _, _, _) m_u (by dsimp only; rw [hti1]; omega)
                            ⟨hl1', hm_u⟩
                      · ftactic =>
                          exact ih (bv, bs, ti + 1#32, _, _, _) m_u
                            (by dsimp only; rw [hti1]; omega) ⟨hl1', hm_u⟩
                · ftactic =>
                    exfalso
                    exact hvl_ne (k1_u8_of_sw32 (by decide) (by assumption))
      · ftactic =>
          have hge : ¬ (ti.toNat < ks0.trl_end.toNat) := by assumption
          have hti_eq : ti = ks0.trl_end := BitVec.eq_of_toNat_eq (by have := hl1.hti_le; omega)
          subst hti_eq
          have hun := (k2_pre_l1_exit hE hinv0 hmv0 hl1).1
          rw [hun] at hm_s
          exact hAfter bv bs vl lv rs m_s hl1 hm_s

private theorem k2_pre_loop2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 : KittenState} {kPtr : BitVec 64}
    {vl : List (BitVec 8)} {lv rs : List (BitVec 32)}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {bv0 bs0 : BitVec 32}
    {m0 : Mem 64} {afterLoop2 : Tup Val [i32, i32, i32] → Expr Val Cont [i64]}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (hvl_len : vl.length = 2 * E.effV)
    (hvl0 : ∀ l < 2 * ks0.nv.toNat, vl[l]? = some 0#8)
    (hm0 : K2PreMem E kPtr { ks0 with vals := vl, lvlArr := lv, rsn := rs, unass := ks0.nv }
      h hp Rtail m0)
    (hAfter : ∀ (bv bs ui : BitVec 32) (m1 : Mem 64),
      K2PreMem E kPtr { ks0 with vals := vl, lvlArr := lv, rsn := rs, unass := ks0.nv }
        h hp Rtail m1 →
      wp Γ Q X (afterLoop2 (bv, bs, ui, ())) m1) :
    wp Γ Q X (k2PreLoop2Expr E kPtr (ks0.hdrTail[4]?.getD 0#32) bv0 bs0 afterLoop2) m0 := by
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  let ks1 : KittenState := { ks0 with vals := vl, lvlArr := lv, rsn := rs, unass := ks0.nv }
  let nunits := ks0.hdrTail[4]?.getD 0#32
  refine wp_while_state (ts := [i32, i32, i32]) (α := BitVec 32 × BitVec 32 × BitVec 32)
    (fun st => (st.1, st.2.1, st.2.2, ())) (fun st => nunits.toNat - st.2.2.toNat)
    (fun st m_s => st.2.2.toNat ≤ nunits.toNat ∧ K2PreMem E kPtr ks1 h hp Rtail m_s) ?_ ?_
  · intro J hJ
    exact wp_jump_state (proj := fun st : BitVec 32 × BitVec 32 × BitVec 32 =>
      (st.1, st.2.1, st.2.2, ())) (bv0, bs0, 0#32) rfl (hJ _ m0 ⟨Nat.zero_le _, hm0⟩)
  · rintro J ⟨bv, bs, ui⟩ m_s ⟨hui_le, hm_s⟩ ih
    rw [Blocks.get_here]; dsimp only at hui_le hm_s ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hui_lt : ui.toNat < nunits.toNat := by assumption
          have hnu_le := hcl0.nunits_le
          have hmE := (kittenSub_effV_bounds hE).2.1
          have hui1 : (ui + 1#32).toNat = ui.toNat + 1 := by bv_omega
          have hui_u : ui.toNat < ks0.units.length := by rw [hsh0.units_len]; omega
          obtain ⟨huc_lt, _, hu_lt, _⟩ := k2_unit_clause_lits hE hinv0 hmv0 hui_lt
          let uc := ks0.units[ui.toNat]'hui_u
          have huc_co : uc.toNat < ks0.clOff.length := by
            change uc.toNat < ks0.nc.toNat at huc_lt
            rw [hsh0.clOff_len]; have := hcl0.nc_le; omega
          let off := ks0.clOff[uc.toNat]'huc_co
          have hoff_ar : off.toNat < ks0.arena.length := by
            rw [hsh0.arena_len]
            have huok := hcl0.units_ok ui.toNat hui_lt
            rw [List.getElem?_eq_getElem hui_u, Option.getD_some] at huok
            have hwf := (hcl0.cl_wf _ huok.1).1
            unfold kittenClauseOff at hwf
            rw [List.getElem?_eq_getElem huc_co, Option.getD_some, huok.2] at hwf
            change off.toNat + 1 ≤ ks0.alen.toNat at hwf
            have := hcl0.alen_le; omega
          let uLit := ks0.arena[off.toNat]'hoff_ar
          have hu_vl : uLit.toNat < vl.length := by
            change uLit.toNat < 2 * ks0.nv.toNat at hu_lt
            rw [hvl_len]; have := hcl0.nv_le; omega
          have hu_val0 : vl[uLit.toNat]'hu_vl = 0#8 := by
            have hget := hvl0 uLit.toNat hu_lt
            rw [List.getElem?_eq_getElem hu_vl] at hget
            exact Option.some.inj hget
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_unroll_group fun J1 hJ1 => ?_
              sym =>
                fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                · ftactic =>
                    exfalso
                    have hsgt : BitVec.slt (BitVec.ofNat 32 0)
                        (BitVec.setWidth 32 (vl[uLit.toNat]'hu_vl)) = true := by assumption
                    rw [hu_val0] at hsgt
                    revert hsgt; decide
                · ftactic =>
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ih (bv, bs, ui + 1#32) m_s (by dsimp only; rw [hui1]; omega)
                          ⟨by dsimp only; rw [hui1]; omega, hm_s⟩
      · ftactic => exact hAfter bv bs ui m_s hm_s

private theorem k2_pre_rec_incons_finish {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRecIncons : Γ.Has "kitten_record_inconsistent_cid" kittenRecordInconsistentCidSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 ks : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {cid : BitVec 32} {m : Mem 64}
    (hE : E.Valid)
    (hfin : ∀ (r fuel' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      fuel'.toNat ≤ h.fuel.toNat → K2SolveFrame E.cap ks0 ks' →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64) →
      (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
      K2SolveMem E kPtr ks' { h with fuel := fuel' } hp Rtail m' → Q (r, ()) m')
    (hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32))
    (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32) (hsync : KittenTrailSynced ks)
    (hlvl0 : ks.lvl = 0#32) (hframe : K2SolveFrame E.cap ks0 ks)
    (hcid_lt : cid.toNat < ks.nc.toNat)
    (hcid_fals : ∀ l ∈ kittenClauseLits ks cid.toNat, ks.vals[l]? = some 2#8)
    (hm : K2PreMem E kPtr ks h hp Rtail m) :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i32]) "kitten_record_inconsistent_cid"
        (Arg.var kPtr, Arg.var cid, ()) fun p3 =>
      Expr.store (t := i32) (Arg.var p3.fst)
        (Arg.var (kPtr + BitVec.ofNat 64 26 * 4, ()).fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 6, ()) } fun p4 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p4.fst, Arg.imm 4, ()) }
          fun p5 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var kPtr, Arg.var p5.fst, ()) }
          fun p6 =>
        Expr.store (t := i32) (Arg.imm 1) (Arg.var p6.fst)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) } fun p7 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p7.fst, Arg.imm 4, ()) }
            fun p8 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var kPtr, Arg.var p8.fst, ()) } fun p9 =>
          Expr.store (t := i32) (Arg.imm 20) (Arg.var p9.fst) (Expr.ret (Arg.imm 20, ()))))) m := by
  have huns := kitten_conflict_unsat_lvl0 hinv hlvl0 hcid_lt hcid_fals
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hRecIncons
  refine ⟨E, P, ks, Eq (h.At hp) ⋆ Rtail,
    hE, hinv, hsync, hmv, hlvl0, Or.inr hcid_lt, fun _ => hcid_fals,
    by rw [kittenMem_eq_pre]; exact hm,
    fun fcid ks1 m1 hinv1 hsync1 htail1 hnv1 _ hna1 has1 _ hneq1 hfcid1 hm1 => ?_⟩
  have hmv1 : ks1.max_v = E.mv32 := htail1.2.1.trans hmv
  have hsh1 := kittenInv_shapes_at hE hinv1 hmv1
  have hkh1 : (kittenHdrWords ks1).length = 32 := kittenHdrWords_length hsh1.hdrTail_len
  rw [kittenMem_eq_solve] at hm1
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ _ hfc_eq _ _ _ _ hinc_eq _ _ _ _ hst_eq _ hm2
      let ks2 : KittenState :=
        { ks1 with hdrTail := ks1.hdrTail.set 1 fcid, incons := 1#32, status := 20#32 }
      have hhdr2 :
          (((kittenHdrWords ks1).set (104 / 4) fcid).set (24 / 4) 1#32).set (72 / 4) 20#32 =
            kittenHdrWords ks2 := rfl
      rw [hst_eq, hinc_eq, hfc_eq, hhdr2] at hm2
      rw [← fullHdr_with_fuel_self h] at hm2
      have hinv2 : KittenInv E.cap P ks2 :=
        kittenSetStatus_preserves_inv
          (kittenSetIncons_preserves_inv (k2_inv_set_fail_cid hinv1 hfcid1) huns) 20#32
      have hframe2 : K2SolveFrame E.cap ks0 ks2 :=
        K2SolveFrame.trans hframe
          ⟨hnv1, kittenTailEq_trans htail1
            (kittenTailEq_trans (k2_tailEq_set_fail_cid fcid)
              (k2_tailEq_set_hdr _ _ _ _ _)),
           hna1, has1, hneq1⟩
      exact hfin 20#64 h.fuel ks2 _ hinv2 hmv1 (kittenTrailSynced_cast hsync1) (Nat.le_refl _)
        hframe2 (Or.inr (Or.inr rfl)) (fun h0 => absurd h0 hno_inc)
        (fun _ β hP _ => huns β hP) hm2

private theorem k2_pre_loop3_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRecIncons : Γ.Has "kitten_record_inconsistent_cid" kittenRecordInconsistentCidSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 ks2 : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    {afterLoop3 : Expr Val Cont [i64]}
    (hE : E.Valid)
    (hfin : ∀ (r fuel' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      fuel'.toNat ≤ h.fuel.toNat → K2SolveFrame E.cap ks0 ks' →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64) →
      (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
      K2SolveMem E kPtr ks' { h with fuel := fuel' } hp Rtail m' → Q (r, ()) m')
    (hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32))
    (hinv2 : KittenInv E.cap P ks2) (hmv2 : ks2.max_v = E.mv32) (hsync2 : KittenTrailSynced ks2)
    (hlvl2 : ks2.lvl = 0#32) (hframe2 : K2SolveFrame E.cap ks0 ks2)
    (hnu2 : (ks0.hdrTail[4]?.getD 0#32).toNat ≤ (ks2.hdrTail[4]?.getD 0#32).toNat)
    (hm0 : K2PreMem E kPtr ks2 h hp Rtail m0)
    (hAfter : ∀ (ks3 : KittenState) (m3 : Mem 64),
      KittenInv E.cap P ks3 → ks3.max_v = E.mv32 → KittenTrailSynced ks3 →
      ks3.lvl = 0#32 → K2SolveFrame E.cap ks0 ks3 → K2PreMem E kPtr ks3 h hp Rtail m3 →
      wp Γ Q X afterLoop3 m3) :
    wp Γ Q X (k2PreLoop3Expr E kPtr (ks0.hdrTail[4]?.getD 0#32) afterLoop3) m0 := by
  let nunits := ks0.hdrTail[4]?.getD 0#32
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × KittenState)
    (fun st => (st.1, ())) (fun st => nunits.toNat - st.1.toNat)
    (fun st m_s => st.1.toNat ≤ nunits.toNat ∧ KittenInv E.cap P st.2 ∧
      st.2.max_v = E.mv32 ∧ KittenTrailSynced st.2 ∧ st.2.lvl = 0#32 ∧
      K2SolveFrame E.cap ks0 st.2 ∧ nunits.toNat ≤ (st.2.hdrTail[4]?.getD 0#32).toNat ∧
      K2PreMem E kPtr st.2 h hp Rtail m_s) ?_ ?_
  · intro J hJ
    exact wp_jump_state (proj := fun st : BitVec 32 × KittenState => (st.1, ()))
      (0#32, ks2) rfl
      (hJ _ m0 ⟨Nat.zero_le _, hinv2, hmv2, hsync2, hlvl2, hframe2, hnu2, hm0⟩)
  · rintro J ⟨ui, ks⟩ m_s ⟨hui_le, hinv, hmv, hsync, hlvl0, hframe, hnu, hm_s⟩ ih
    rw [Blocks.get_here]; dsimp only at hui_le hinv hmv hsync hlvl0 hframe hnu hm_s ⊢
    have hsh := kittenInv_shapes_at hE hinv hmv
    have hcl := kittenInv_clauses_at hE hinv hmv
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hui_lt : ui.toNat < nunits.toNat := by assumption
          have hui_lt' : ui.toNat < (ks.hdrTail[4]?.getD 0#32).toNat :=
            Nat.lt_of_lt_of_le hui_lt hnu
          have hnu_le : nunits.toNat ≤ E.effV := Nat.le_trans hnu hcl.nunits_le
          have hmE := (kittenSub_effV_bounds hE).2.1
          have hui1 : (ui + 1#32).toNat = ui.toNat + 1 := by bv_omega
          obtain ⟨huc_lt, huc_lits, hu_lt, hu_vl⟩ := k2_unit_clause_lits hE hinv hmv hui_lt'
          have hui_u : ui.toNat < ks.units.length := by rw [hsh.units_len]; omega
          have huc_co : (ks.units[ui.toNat]'hui_u).toNat < ks.clOff.length := by
            rw [hsh.clOff_len]; have := hcl.nc_le; omega
          have hoff_ar : (ks.clOff[(ks.units[ui.toNat]'hui_u).toNat]'huc_co).toNat <
              ks.arena.length := by
            rw [hsh.arena_len]
            have huok := hcl.units_ok ui.toNat hui_lt'
            rw [List.getElem?_eq_getElem hui_u, Option.getD_some] at huok
            have hwf := (hcl.cl_wf _ huok.1).1
            unfold kittenClauseOff at hwf
            rw [List.getElem?_eq_getElem huc_co, Option.getD_some, huok.2] at hwf
            have := hcl.alen_le; omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact ih (ui + 1#32, ks) m_s (by dsimp only; rw [hui1]; omega)
                  ⟨by dsimp only; rw [hui1]; omega, hinv, hmv, hsync, hlvl0, hframe, hnu, hm_s⟩
            · ftactic =>
                let uLit :=
                  ks.arena[(ks.clOff[(ks.units[ui.toNat]'hui_u).toNat]'huc_co).toNat]'hoff_ar
                have hv2 : ks.vals[uLit.toNat]'hu_vl = 2#8 :=
                  k1_u8_of_sw32 (by decide) (by assumption)
                have hcid_fals : ∀ l ∈ kittenClauseLits ks (ks.units[ui.toNat]'hui_u).toNat,
                    ks.vals[l]? = some 2#8 := by
                  intro l hl; rw [huc_lits] at hl; simp at hl; subst hl
                  rw [List.getElem?_eq_getElem hu_vl, hv2]
                exact k2_pre_rec_incons_finish hRecIncons hE hfin hno_inc hinv hmv hsync hlvl0
                  hframe huc_lt hcid_fals hm_s
            · ftactic =>
                let uLit :=
                  ks.arena[(ks.clOff[(ks.units[ui.toNat]'hui_u).toNat]'huc_co).toNat]'hoff_ar
                have hne1 : ks.vals[uLit.toNat]'hu_vl ≠ 1#8 :=
                  k1_u8_ne_of_sw32 (by decide) (by assumption)
                have hne2 : ks.vals[uLit.toNat]'hu_vl ≠ 2#8 :=
                  k1_u8_ne_of_sw32 (by decide) (by assumption)
                have hv0 : ks.vals[uLit.toNat]? = some 0#8 := by
                  have hdom := hinv.assign.vals_dom _ hu_lt
                  rw [List.getElem?_eq_getElem hu_vl, Option.getD_some] at hdom
                  rcases hdom with h0 | h1 | h2
                  · rw [List.getElem?_eq_getElem hu_vl, h0]
                  · exact absurd h1 hne1
                  · exact absurd h2 hne2
                have hte_lt := kitten_trl_end_lt_of_unassigned hsh hcl.nv_le hinv.assign hu_lt
                  (by change ks.vals[uLit.toNat]?.getD 0#8 = 0#8; rw [hv0]; rfl)
                have huc_ne : ks.units[ui.toNat]'hui_u ≠ 0xFFFFFFFF#32 := by
                  have := hcl.nc_le; have := (kittenSub_maxCl_bounds hE).2
                  intro heq; rw [heq] at huc_lt
                  have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
                  omega
                apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hAssign
                refine ⟨E, P, ks, Eq (h.At hp) ⋆ Rtail,
                  hE, hinv, hsync, hmv, hu_lt, hte_lt, hv0,
                  fun _ hff => absurd hff huc_ne,
                  fun hpos _ => by rw [hlvl0] at hpos; simp at hpos,
                  Or.inr ⟨huc_lt,
                    fun x hx => by rw [huc_lits] at hx; simp at hx; exact Or.inl hx,
                    by rw [huc_lits]; simp⟩,
                  by rw [kittenMem_eq_pre]; exact hm_s,
                  fun ks' mA hpost_a hmA => ?_⟩
                rw [kittenMem_eq_pre] at hmA
                have hmv' : ks'.max_v = E.mv32 := hpost_a.tail.2.1.trans hmv
                have hframe' : K2SolveFrame E.cap ks0 ks' :=
                  K2SolveFrame.trans hframe
                    ⟨hpost_a.nv_eq, hpost_a.tail, hpost_a.nassump_eq, hpost_a.assump_eq,
                     hpost_a.neq_eq⟩
                exact ih (ui + 1#32, ks') mA (by dsimp only; rw [hui1]; omega)
                  ⟨by dsimp only; rw [hui1]; omega, hpost_a.inv, hmv', hpost_a.sync,
                   hpost_a.lvl_eq.trans hlvl0, hframe', Nat.le_trans hnu hpost_a.nunits_ge, hmA⟩
      · ftactic => exact hAfter ks m_s hinv hmv hsync hlvl0 hframe hm_s

/-! ## 5. Complete V2 Prelude WP -/

/-- Complete V2 prelude WP proof for `kitten_solve` (from `best_v = k[K6H_QSEARCH]` through
initial `kitten_propagate`). -/
public theorem k2_solve_v2_prelude_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRecIncons : Γ.Has "kitten_record_inconsistent_cid" kittenRecordInconsistentCidSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 : KittenState} {kPtr tick_lim : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {m : Mem 64}
    {afterPrelude : Tup Val [i32] → Tup Val [i32] → Expr Val Cont [i64]}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (hfin : ∀ (r fuel' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      fuel'.toNat ≤ h.fuel.toNat → K2SolveFrame E.cap ks0 ks' →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64) →
      (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
      K2SolveMem E kPtr ks' { h with fuel := fuel' } hp Rtail m' → Q (r, ()) m')
    (hm0 : K2SolveMem E kPtr ks0 h hp Rtail m)
    (hAfter : ∀ (tlim confl_p : BitVec 32) (ks_p : KittenState) (m_p : Mem 64),
      ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32) →
      (kittenHdrWords ks_p).length = 32 →
      confl_p = 0xFFFFFFFF#32 →
      K2SolveFrame E.cap ks0 ks_p →
      K2SolveLoopInv E.cap P ks0 ks_p 0xFFFFFFFF#32 →
      K2SolveMem E kPtr ks_p h hp Rtail m_p →
      wp Γ Q X (afterPrelude (tlim, ()) (confl_p, ())) m_p) :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
         (fun _ => Blocks.cons (fun p_95 =>
           Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 4, ()) }
             fun p_96 =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var p_96.fst, Arg.imm 4, ()) } fun p_97 =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var kPtr, Arg.var p_97.fst, ()) } fun p_98 =>
           Expr.load i32 (Arg.var p_98.fst) fun ld_99 =>
           k2PreLoop1Expr E kPtr ld_99 ks0.qsearch p_95.fst fun p_101 =>
             Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) }
               fun p_152 =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var p_152.fst, Arg.imm 4, ()) } fun p_153 =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var kPtr, Arg.var p_153.fst, ()) } fun p_154 =>
             Expr.load i32 (Arg.var p_154.fst) fun ld_155 =>
             k2PreLoop2Expr E kPtr ld_155 p_101.fst p_101.snd.fst fun p_157 =>
               Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 9, ()) }
                 fun p_216 =>
               Expr.let_
                 { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p_216.fst, Arg.imm 4, ()) } fun p_217 =>
               Expr.let_
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var kPtr, Arg.var p_217.fst, ()) } fun p_218 =>
               Expr.store (t := i32) (Arg.var p_157.fst) (Arg.var p_218.fst)
                 (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 4, ()) }
                   fun p_219 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p_219.fst, Arg.imm 4, ()) } fun p_220 =>
                 Expr.let_
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var kPtr, Arg.var p_220.fst, ()) } fun p_221 =>
                 Expr.store (t := i32) (Arg.imm 0) (Arg.var p_221.fst)
                   (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 3, ()) }
                     fun p_222 =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var p_222.fst, Arg.imm 4, ()) } fun p_223 =>
                   Expr.let_
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var kPtr, Arg.var p_223.fst, ()) } fun p_224 =>
                   Expr.store (t := i32) (Arg.imm 0) (Arg.var p_224.fst)
                     (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 2, ()) }
                       fun p_225 =>
                     Expr.let_
                       { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var p_225.fst, Arg.imm 4, ()) } fun p_226 =>
                     Expr.let_
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var kPtr, Arg.var p_226.fst, ()) } fun p_227 =>
                     Expr.store (t := i32) (Arg.imm 0) (Arg.var p_227.fst)
                       (Expr.let_
                         { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) }
                         fun p_228 =>
                       Expr.let_
                         { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var p_228.fst, Arg.imm 4, ()) } fun p_229 =>
                       Expr.let_
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var kPtr, Arg.var p_229.fst, ()) } fun p_230 =>
                       Expr.store (t := i32) (Arg.imm 0) (Arg.var p_230.fst)
                         (Expr.let_
                           { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 6, ()) }
                           fun p_231 =>
                         Expr.let_
                           { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var p_231.fst, Arg.imm 4, ()) } fun p_232 =>
                         Expr.let_
                           { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var kPtr, Arg.var p_232.fst, ()) } fun p_233 =>
                         Expr.load i32 (Arg.var p_233.fst) fun ld_234 =>
                         Expr.let_
                           { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                             args := (Arg.var ld_234, Arg.imm 0, ()) } fun p_235 =>
                         Expr.jnz (Arg.var p_235.fst)
                           (Expr.let_
                             { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 18, ()) }
                             fun p_236 =>
                           Expr.let_
                             { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var p_236.fst, Arg.imm 4, ()) } fun p_237 =>
                           Expr.let_
                             { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var kPtr, Arg.var p_237.fst, ()) } fun p_238 =>
                           Expr.store (t := i32) (Arg.imm 20) (Arg.var p_238.fst)
                             (Expr.ret (Arg.imm 20, ())))
                           (Expr.let_
                             { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 26, ()) }
                             fun p_239 =>
                           Expr.let_
                             { sig := [i64, i64], code := OpCode.mul i64,
                               args := (Arg.var p_239.fst, Arg.imm 4, ()) } fun p_240 =>
                           Expr.let_
                             { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var kPtr, Arg.var p_240.fst, ()) } fun p_241 =>
                           Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_241.fst)
                             (Expr.let_
                               { sig := [i32], code := OpCode.zext 32 64,
                                 args := (Arg.imm 11, ()) } fun p_242 =>
                             Expr.let_
                               { sig := [i64, i64], code := OpCode.mul i64,
                                 args := (Arg.var p_242.fst, Arg.imm 4, ()) } fun p_243 =>
                             Expr.let_
                               { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var kPtr, Arg.var p_243.fst, ()) } fun p_244 =>
                             Expr.load i32 (Arg.var p_244.fst) fun ld_245 =>
                             Expr.let_
                               { sig := [i32], code := OpCode.zext 32 64,
                                 args := (Arg.var ld_245, ()) } fun p_246 =>
                             Expr.let_
                               { sig := [i64, i64], code := OpCode.sub i64,
                                 args := (Arg.imm 4294967295, Arg.var p_246.fst, ()) } fun p_247 =>
                             Expr.group (sig := [[i32]])
                               (fun _ => Blocks.cons (fun p_249 =>
                                 Expr.let_
                                   { sig := [i32], code := OpCode.zext 32 64,
                                     args := (Arg.imm 12, ()) } fun p_250 =>
                                 Expr.let_
                                   { sig := [i64, i64], code := OpCode.mul i64,
                                     args := (Arg.var p_250.fst, Arg.imm 4, ()) } fun p_251 =>
                                 Expr.let_
                                   { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var kPtr, Arg.var p_251.fst, ()) } fun p_252 =>
                                 Expr.store (t := i32) (Arg.var p_249.fst) (Arg.var p_252.fst)
                                   (k2PreLoop3Expr E kPtr ld_155
                                     (Expr.call (as := [i64]) (bs := [i32])
                                       "kitten_propagate" (Arg.var kPtr, ()) fun p_291 =>
                                     Expr.let_
                                       { sig := [i32, i32],
                                         code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                         args := (Arg.var p_291.fst, Arg.imm 4294967295, ()) }
                                       fun p_292 =>
                                     Expr.jnz (Arg.var p_292.fst)
                                       (k2PreRecInconsExpr kPtr p_291.fst)
                                       (afterPrelude p_249 p_291)))) Blocks.nil)
                               fun Js_539 =>
                               Expr.let_
                                 { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                                   args := (Arg.var tick_lim, Arg.var p_247.fst, ()) } fun p_540 =>
                               Expr.jnz (Arg.var p_540.fst)
                                 (Expr.jump Js_539.fst (Arg.imm 4294967295, ()))
                                 (Expr.let_
                                   { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var p_246.fst, Arg.var tick_lim, ()) }
                                   fun p_541 =>
                                 Expr.let_
                                   { sig := [i64], code := OpCode.trunc 64 32,
                                     args := (Arg.var p_541.fst, ()) } fun p_542 =>
                                 Expr.jump Js_539.fst (Arg.var p_542.fst, ())))))))))) Blocks.nil)
         fun Js_545 =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
             args := (Arg.var ks0.qsearch, Arg.var ks0.nv, ()) } fun p_546 =>
         Expr.jnz (Arg.var p_546.fst)
           (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ks0.qsearch, ()) }
             fun p_547 =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var p_547.fst, Arg.imm 4, ()) } fun p_548 =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)),
                 Arg.var p_548.fst, ()) } fun p_549 =>
           Expr.load i32 (Arg.var p_549.fst) fun ld_550 =>
           Expr.jump Js_545.fst (Arg.var ld_550, ()))
           (Expr.jump Js_545.fst (Arg.imm 0, ()))) m := by
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  have hkh0 : (kittenHdrWords ks0).length = 32 := kittenHdrWords_length hsh0.hdrTail_len
  rw [k2SolveMem_eq_pre] at hm0
  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
    (fun st => (st, ())) (fun _ => True) ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt : ks0.qsearch.toNat < ks0.nv.toNat := by assumption
            have hqs : ks0.qsearch.toNat < ks0.qstampArr.length := by
              rw [hsh0.qstampArr_len]; have := hcl0.nv_le; omega
            sym =>
              fsteps_nogrp
              ftactic => trivial
        · ftactic => trivial)
  rintro _ bs0 _
  rw [Blocks.get_here]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine k2_pre_loop1_wp hE hinv0 hmv0 hm0 fun bv1 bs1 vl lv rs m1 hl1 hm1 => ?_
      obtain ⟨_, hvl0, hlv0, hrs0⟩ := k2_pre_l1_exit hE hinv0 hmv0 hl1
      let ks1 : KittenState :=
        { ks0 with vals := vl, lvlArr := lv, rsn := rs, unass := ks0.nv }
      have hkh1 : (kittenHdrWords ks1).length = 32 := kittenHdrWords_length hsh0.hdrTail_len
      have hnu_eq : (kittenHdrWords ks1)[116 / 4]'(by rw [hkh1]; decide) =
          ks0.hdrTail[4]?.getD 0#32 := by
        have h4 : 4 < ks0.hdrTail.length := by rw [hsh0.hdrTail_len]; omega
        rw [List.getElem?_eq_getElem h4, Option.getD_some]; rfl
      sym =>
        fsteps_nogrp
        ftactic =>
          rw [hnu_eq]
          refine k2_pre_loop2_wp hE hinv0 hmv0 hl1.hvl_len hvl0 hm1
            fun bv2 _ _ m2 hm2 => ?_
          let ks_r : KittenState :=
            { ks0 with
              lvl := 0#32, prop := 0#32, trl_end := 0#32, unass := ks0.nv,
              qsearch := bv2, status := 0#32, vals := vl, lvlArr := lv, rsn := rs }
          have hhdr_r :
              (((((kittenHdrWords
                { ks0 with vals := vl, lvlArr := lv, rsn := rs, unass := ks0.nv }).set
                (36 / 4) bv2).set (16 / 4) 0#32).set (12 / 4) 0#32).set
                (8 / 4) 0#32).set (72 / 4) 0#32 = kittenHdrWords ks_r := rfl
          obtain ⟨hinv_r, hsync_r, hframe_r⟩ := k2_solve_unass_all_inv (best_v := bv2)
            hE hinv0 hmv0 hl1.hvl_len hl1.hlv_len hl1.hrs_len
            (fun l hl => by rw [hvl0 l hl]; rfl) hlv0 hrs0 hl1.htail
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i hq_eq _ _ _ _ hte_eq _ _ _ _ hpr_eq _ _ _ _ hlv_eq
                  _ _ _ pk5 hst_eq _ _ _ _ hst20_eq _ hm4
                have hpk5 : pk5 = kittenHdrWords ks_r := by
                  rw [hst_eq, hlv_eq, hpr_eq, hte_eq, hq_eq, hhdr_r]
                subst hpk5
                have hinc_r : ks_r.incons ≠ 0#32 := hc
                rw [hst20_eq, k2_solve_hdr_set_status] at hm4
                change K2PreMem E kPtr { ks_r with status := 20#32 } h hp Rtail _ at hm4
                rw [← k2SolveMem_eq_pre, ← fullHdr_with_fuel_self h] at hm4
                exact hfin 20#64 h.fuel { ks_r with status := 20#32 } _
                  (kittenSetStatus_preserves_inv hinv_r 20#32) hmv0
                  (kittenTrailSynced_cast hsync_r) (Nat.le_refl _)
                  (K2SolveFrame.trans hframe_r
                    ⟨rfl, k2_tailEq_set_hdr _ _ _ _ _, rfl, rfl, rfl⟩)
                  (Or.inr (Or.inr rfl)) (fun _ => rfl)
                  (fun _ β hP _ => hinv_r.clauses.incons_ok hinc_r β hP) hm4
            · ftactic =>
                rename_i hq_eq _ _ _ _ hte_eq _ _ _ _ hpr_eq _ _ _ _ hlv_eq
                  _ _ _ pk5 hst_eq _ _ _ pk6 hfc_eq _ hm4
                have hpk5 : pk5 = kittenHdrWords ks_r := by
                  rw [hst_eq, hlv_eq, hpr_eq, hte_eq, hq_eq, hhdr_r]
                subst hpk5
                have hinc0' : ks_r.incons = 0#32 := hc
                have hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32) :=
                  fun ⟨_, hi⟩ => hi hinc0'
                let ks_f : KittenState :=
                  { ks_r with hdrTail := ks_r.hdrTail.set 1 0xFFFFFFFF#32 }
                have hpk6 : pk6 = kittenHdrWords ks_f := by
                  rw [hfc_eq, k2_solve_hdr_set_fail_cid]
                subst hpk6
                have hinv_f : KittenInv E.cap P ks_f :=
                  k2_inv_set_fail_cid hinv_r (Or.inl rfl)
                have hsync_f : KittenTrailSynced ks_f :=
                  kittenTrailSynced_cast hsync_r
                have hframe_f : K2SolveFrame E.cap ks0 ks_f :=
                  K2SolveFrame.trans hframe_r
                    ⟨rfl, k2_tailEq_set_fail_cid 0xFFFFFFFF#32, rfl, rfl, rfl⟩
                have hkh_f : (kittenHdrWords ks_f).length = 32 :=
                  kittenHdrWords_length (by simp [ks_f, ks_r, hsh0.hdrTail_len])
                have hnu_f : ks_f.hdrTail[4]?.getD 0#32 =
                    ks0.hdrTail[4]?.getD 0#32 := by
                  dsimp only [ks_f, ks_r]
                  rw [List.getElem?_set_ne (by decide)]
                refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                  (fun tlim => (tlim, ())) (fun _ => True) ?_ (fun _ _ => by
                    sym =>
                      fsteps_nogrp
                      · ftactic => trivial
                      · ftactic => trivial)
                rintro _ tlim _
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i _ _ htl_eq _ hm5
                    let ks_t : KittenState := { ks_f with tick_lim := tlim }
                    rw [htl_eq, k2_solve_hdr_set_tick_lim] at hm5
                    have hinv_t : KittenInv E.cap P ks_t :=
                      k2_inv_set_tick_lim hinv_f tlim
                    have hsync_t : KittenTrailSynced ks_t :=
                      kittenTrailSynced_cast hsync_f
                    have hframe_t : K2SolveFrame E.cap ks0 ks_t :=
                      K2SolveFrame.trans hframe_f
                        ⟨rfl, k2_tailEq_set_hdr _ _ _ _ _, rfl, rfl, rfl⟩
                    refine k2_pre_loop3_wp hRecIncons hAssign hE hfin hno_inc
                      hinv_t hmv0 hsync_t rfl hframe_t (by rw [hnu_f]; exact Nat.le_refl _) hm5
                      fun ks3 m3 hinv3 hmv3 hsync3 hlvl3 hframe3 hm3 => ?_
                    apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hProp
                    refine ⟨E, P, ks3, Eq (h.At hp) ⋆ Rtail,
                      ⟨hE, hinv3, hmv3, hsync3⟩,
                      by rw [kittenMem_eq_pre]; exact hm3,
                      fun confl_p ks_p m_p hpost_p hm_p => ?_⟩
                    rw [kittenMem_eq_pre] at hm_p
                    have hmv_p : ks_p.max_v = E.mv32 := hpost_p.tail.2.1.trans hmv3
                    have hsh_p := kittenInv_shapes_at hE hpost_p.inv hmv_p
                    have hkh_p : (kittenHdrWords ks_p).length = 32 :=
                      kittenHdrWords_length hsh_p.hdrTail_len
                    have hframe_p : K2SolveFrame E.cap ks0 ks_p :=
                      K2SolveFrame.trans hframe3
                        ⟨hpost_p.pres.nv, hpost_p.tail, hpost_p.pres.nassump,
                         hpost_p.pres.assump, hpost_p.pres.neq⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hc_ne : confl_p ≠ 0xFFFFFFFF#32 := by assumption
                          obtain ⟨hc_lt, hc_fals⟩ := hpost_p.confl_ok hc_ne
                          exact k2_pre_rec_incons_finish hRecIncons hE hfin hno_inc
                            hpost_p.inv hmv_p hpost_p.sync
                            (hpost_p.pres.lvl.trans hlvl3) hframe_p
                            hc_lt hc_fals hm_p
                      · ftactic =>
                          have hc_ff : confl_p = 0xFFFFFFFF#32 := by assumption
                          change K2PreMem E kPtr ks_p h hp Rtail m_p at hm_p
                          rw [← k2SolveMem_eq_pre] at hm_p
                          exact hAfter tlim confl_p ks_p m_p hno_inc hkh_p hc_ff
                            hframe_p (k2_solveLoopInv_of_lvl0 hpost_p.inv hpost_p.sync
                              (hpost_p.pres.lvl.trans hlvl3) hframe_p) hm_p

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
