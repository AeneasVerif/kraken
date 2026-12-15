/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.RefLemmas
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Pure, BitVec, Arena, Trail & Witness Helpers for `Proofs.Vivify` (`Proofs.Vivify.Basic`)

Provides:
1. BitVec bitmask/flag helpers (`PH_GARB`, `PH_SHRK`, `PH_RED`, `PH_RSN`, `PH_VIV`, glue bits,
   `frame_trail` high-bit marking) using `grind`.
2. `ArrLensOk` and `ArrSet` unowned-preservation / congruence lemmas.
3. Arena header update, literal permutation, and `mark_garbage` witness preservation lemmas.
4. `coreWitnessInv_of_backtrack` lifting `BacktrackPost` back to `CoreWitnessInv` over `ArrSet`.

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Pure `BitVec` & Header Flag Helpers -/

public theorem viv_bv32_bit_disj (x mask target : BitVec 32)
    (hm : (target &&& mask) = 0#32) :
    ((x ||| target) &&& mask) = (x &&& mask) ∧
    ((x &&& ~~~target) &&& mask) = (x &&& mask) := by
  refine ⟨?_, ?_⟩ <;> (ext i; have := congrArg (·[i]) hm; grind)

public theorem viv_bv32_set_glue_pres {hdr ng : BitVec 32} (hng : ng.toNat < 2 ^ 19) :
    let v := (hdr &&& ~~~0x0007FFFF#32) ||| ng
    (v &&& 0x00080000#32) = (hdr &&& 0x00080000#32) ∧
    (v &&& 0x00800000#32) = (hdr &&& 0x00800000#32) ∧
    (v &&& 0x00400000#32) = (hdr &&& 0x00400000#32) ∧
    (v &&& 0x00200000#32) = (hdr &&& 0x00200000#32) ∧
    (v &&& 0x01000000#32) = (hdr &&& 0x01000000#32) := by
  intro v
  have hlt : ng.toNat ≤ 0x7FFFF := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [v]; c0_bv_bit_grind)

public theorem viv_bv32_or_and_cancel {x : BitVec 32} (h : (x &&& 0x80000000#32) = 0#32) :
    ((x ||| 0x80000000#32) &&& 0x7FFFFFFF#32) = x := by
  have h1 := congrArg (·[31]) h
  simp only [BitVec.getElem_and, BitVec.getElem_zero,
    show (0x80000000#32 : BitVec 32)[31] = true by decide, Bool.and_true] at h1
  have hx : x.toNat < 2 ^ 31 := by
    have hlt := x.isLt
    have htb : x.toNat.testBit 31 = false := by
      simpa [BitVec.getElem_eq_testBit_toNat] using h1
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at htb
    omega
  rw [BitVec.and_or_distrib_right, show (0x80000000#32 &&& 0x7FFFFFFF#32) = 0#32 from by decide,
    BitVec.or_zero]
  grind

public theorem viv_bv32_bit31_set_nz {x : BitVec 32} :
    ((x ||| 0x80000000#32) &&& 0x80000000#32) ≠ 0#32 := by
  intro h
  have h31 := congrArg (·[31]) h
  revert h31
  simp [show (0x80000000#32 : BitVec 32)[31] = true by decide]

public theorem viv_bv32_garb_bits (x : BitVec 32) :
    ((x ||| 0x00080000#32) &&& 0x00080000#32) ≠ 0#32 ∧
    ((x ||| 0x00080000#32) &&& 0x00800000#32) = (x &&& 0x00800000#32) :=
  ⟨(bv32_or_garb_bits x).1, (bv32_or_garb_bits x).2.2⟩

/-! ## 2. `ArrLensOk` & `ArrSet` Helpers -/

public theorem viv_arrSet_congr_unowned {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hcfg : h.CfgEq h') (hun : ∀ a, a ∉ sub → vs' a = vs a) :
    ArrSet h (as.filter (· ∉ sub)) vs = ArrSet h' (as.filter (· ∉ sub)) vs' := by
  rw [ArrSet.congr_hdr hcfg]
  refine ArrSet.congr_vals fun a ha => ?_
  have hnot : a ∉ sub := by
    simpa [List.mem_filter] using (List.mem_filter.mp ha).2
  exact (hun a hnot).symm

public theorem viv_arrLensOk_of_cfgEq {h h' : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hcfg : h.CfgEq h') (hlen : ArrLensOk h as vs) : ArrLensOk h' as vs := fun a ha => by
  rw [expectedArrLen_congr_hdr hcfg a]; exact hlen a ha

public theorem viv_arrLensOk_with_tag {h : FullHdr} {as : List ArrayFieldTag} {vs vs' : ArrVals}
    (hlen : ArrLensOk h as vs)
    (hupd : ∀ a ∈ as, (vs' a).length = (vs a).length) : ArrLensOk h as vs' := fun a ha =>
  (hupd a ha).trans (hlen a ha)

public theorem viv_arrLensOk_subset {h : FullHdr} {sub as : List ArrayFieldTag} {vs : ArrVals}
    (hsub : sub ⊆ as) (hlen : ArrLensOk h as vs) : ArrLensOk h sub vs := fun a ha =>
  hlen a (hsub ha)

/-! ## 3. Arena Header-Update & `VivArena*Pres` Lemmas -/

public theorem viv_arena_hdr_update_glue_pres {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {cref : Nat} {v : BitVec 32}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar) (hnd : ArenaVarsNodup al ar)
    (href : cref ∈ arenaClauseRefs ar al) (hcr : cref < ar.length)
    (h19 : (v &&& 0x00080000#32) = (arenaHdr ar cref &&& 0x00080000#32))
    (h23 : (v &&& 0x00800000#32) = (arenaHdr ar cref &&& 0x00800000#32))
    (h22 : (v &&& 0x00400000#32) = (arenaHdr ar cref &&& 0x00400000#32))
    (h21 : (v &&& 0x00200000#32) = (arenaHdr ar cref &&& 0x00200000#32))
    (h24 : (v &&& 0x01000000#32) = (arenaHdr ar cref &&& 0x01000000#32)) :
    let ar' := ar.set cref v
    ArenaClausesInv F_cur cv al ar' ∧ ArenaVarsNodup al ar' ∧
    VivArenaGluePres al ar ar' := by
  intro ar'
  have hu := arenaClausesInv_update_hdr_pres hal ha href h19 h23
  have hnd' := arenaVarsNodup_update_hdr_pres hal ha hnd href h19 h23
  refine ⟨hu.1, hnd', hu.2.1, fun r hr => ?_⟩
  obtain ⟨hg, hsz, hlits⟩ := hu.2.2 r hr
  have hne1 : cref ≠ r + 1 := by
    by_cases hrc : r = cref
    · omega
    · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
      · have := arenaScanRefs_disjoint hr href hlt
        have := (Dense.arenaNextOff_bounds (ar := ar) (ha.refs_wf r hr).1).1; omega
      · have := arenaScanRefs_disjoint href hr hgt
        have := (Dense.arenaNextOff_bounds (ar := ar) (ha.refs_wf cref href).1).1; omega
  refine ⟨hg, hsz, hlits, ?_, ?_, ?_, ?_, ?_⟩
  · unfold arenaHdr; dsimp only [ar']; by_cases hrc : r = cref
    · subst hrc; rw [List.getElem?_set_self hcr, Option.getD_some]; exact h22
    · rw [List.getElem?_set_ne (Ne.symm hrc)]
  · unfold arenaHdr; dsimp only [ar']; by_cases hrc : r = cref
    · subst hrc; rw [List.getElem?_set_self hcr, Option.getD_some]; exact h21
    · rw [List.getElem?_set_ne (Ne.symm hrc)]
  · unfold arenaHdr; dsimp only [ar']; by_cases hrc : r = cref
    · subst hrc; rw [List.getElem?_set_self hcr, Option.getD_some]; exact h23
    · rw [List.getElem?_set_ne (Ne.symm hrc)]
  · unfold arenaHdr; dsimp only [ar']; by_cases hrc : r = cref
    · subst hrc; rw [List.getElem?_set_self hcr, Option.getD_some]; exact h24
    · rw [List.getElem?_set_ne (Ne.symm hrc)]
  · dsimp only [ar']; rw [List.getElem?_set_ne hne1]

public theorem viv_arena_hdr_update_viv_pres {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {cref : Nat} {v : BitVec 32}
    (hal : al ≤ ar.length) (ha : ArenaClausesInv F_cur cv al ar) (hnd : ArenaVarsNodup al ar)
    (href : cref ∈ arenaClauseRefs ar al) (hcr : cref < ar.length)
    (h19 : (v &&& 0x00080000#32) = (arenaHdr ar cref &&& 0x00080000#32))
    (h23 : (v &&& 0x00800000#32) = (arenaHdr ar cref &&& 0x00800000#32))
    (h22 : (v &&& 0x00400000#32) = (arenaHdr ar cref &&& 0x00400000#32))
    (h21 : (v &&& 0x00200000#32) = (arenaHdr ar cref &&& 0x00200000#32))
    (hg : (v &&& 0x0007FFFF#32) = (arenaHdr ar cref &&& 0x0007FFFF#32)) :
    let ar' := ar.set cref v
    ArenaClausesInv F_cur cv al ar' ∧ ArenaVarsNodup al ar' ∧
    VivArenaVivPres al ar ar' := by
  intro ar'
  have hu := arenaClausesInv_update_hdr_pres hal ha href h19 h23
  have hnd' := arenaVarsNodup_update_hdr_pres hal ha hnd href h19 h23
  refine ⟨hu.1, hnd', hu.2.1, fun r hr => ?_⟩
  obtain ⟨hgb, hsz, hlits⟩ := hu.2.2 r hr
  have hne1 : cref ≠ r + 1 := by
    by_cases hrc : r = cref
    · omega
    · rcases Nat.lt_or_gt_of_ne hrc with hlt | hgt
      · have := arenaScanRefs_disjoint hr href hlt
        have := (Dense.arenaNextOff_bounds (ar := ar) (ha.refs_wf r hr).1).1; omega
      · have := arenaScanRefs_disjoint href hr hgt
        have := (Dense.arenaNextOff_bounds (ar := ar) (ha.refs_wf cref href).1).1; omega
  refine ⟨hgb, hsz, hlits, ?_, ?_, ?_, ?_, ?_⟩
  · unfold arenaHdr; dsimp only [ar']; by_cases hrc : r = cref
    · subst hrc; rw [List.getElem?_set_self hcr, Option.getD_some]; exact h23
    · rw [List.getElem?_set_ne (Ne.symm hrc)]
  · unfold arenaHdr; dsimp only [ar']; by_cases hrc : r = cref
    · subst hrc; rw [List.getElem?_set_self hcr, Option.getD_some]; exact h22
    · rw [List.getElem?_set_ne (Ne.symm hrc)]
  · unfold arenaHdr; dsimp only [ar']; by_cases hrc : r = cref
    · subst hrc; rw [List.getElem?_set_self hcr, Option.getD_some]; exact h21
    · rw [List.getElem?_set_ne (Ne.symm hrc)]
  · unfold arenaHdr; dsimp only [ar']; by_cases hrc : r = cref
    · subst hrc; rw [List.getElem?_set_self hcr, Option.getD_some]; exact hg
    · rw [List.getElem?_set_ne (Ne.symm hrc)]
  · dsimp only [ar']; rw [List.getElem?_set_ne hne1]

public theorem viv_arenaGluePres_refl (al : Nat) (ar : List (BitVec 32)) :
    VivArenaGluePres al ar ar :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

public theorem viv_arenaGluePres_trans {al : Nat} {ar0 ar1 ar2 : List (BitVec 32)}
    (h01 : VivArenaGluePres al ar0 ar1) (h12 : VivArenaGluePres al ar1 ar2) :
    VivArenaGluePres al ar0 ar2 := by
  refine ⟨h12.1.trans h01.1, fun r hr => ?_⟩
  obtain ⟨a1, b1, c1, d1, e1, f1, g1, s1⟩ := h01.2 r hr
  obtain ⟨a2, b2, c2, d2, e2, f2, g2, s2⟩ := h12.2 r (h01.1.symm ▸ hr)
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1,
    f2.trans f1, g2.trans g1, s2.trans s1⟩

public theorem viv_arenaLargeSrchOk_of_pres {al : Nat} {ar ar' : List (BitVec 32)}
    (hsrch : arenaLargeSrchOk (arenaClauseRefs ar al) ar)
    (hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al)
    (hkeep : ∀ r ∈ arenaClauseRefs ar al,
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      ar'[r + 1]?.getD 0#32 = ar[r + 1]?.getD 0#32) :
    arenaLargeSrchOk (arenaClauseRefs ar' al) ar' := by
  intro r hr hng
  rw [hrefs] at hr
  obtain ⟨hgb, hsz, hsrch_w⟩ := hkeep r hr
  have hgb0 : ((ar[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
    change arenaClauseGarb ar r = false; rw [← hgb]; exact hng
  change 2 ≤ (ar'[r + 1]?.getD 0#32).toNat ∧
    (ar'[r + 1]?.getD 0#32).toNat < arenaClauseSize ar' r
  rw [hsrch_w, hsz]
  exact hsrch r hr hgb0

/-! ## 4. `CoreWitnessInv` Projections & `BacktrackPost` Preservation -/

public theorem coreWitnessInv_toBacktrackTrailInv {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hte : h.trail_end.toNat ≤ vs.trail.length) :
    BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail := by
  have hnd : ((vs.trail.take h.trail_end.toNat).map (fun l => l.toNat / 2)).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij hbad
    have hlen : (List.map (fun l => l.toNat / 2)
        (vs.trail.take h.trail_end.toNat)).length = h.trail_end.toNat := by
      rw [List.length_map, List.length_take, Nat.min_eq_left hte]
    simp only [List.getElem_map, List.getElem_take] at hbad
    have hit : i < h.trail_end.toNat := hlen ▸ hi
    have hjt : j < h.trail_end.toNat := hlen ▸ hj
    have heq : (vs.trail[i]?.getD 0#32).toNat / 2 = (vs.trail[j]?.getD 0#32).toNat / 2 := by
      simp only [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hit hte),
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hjt hte), Option.getD_some]
      exact hbad
    have := hw.trail_vars_nodup i j hit hjt heq
    omega
  exact ⟨hw.trail_lits_lt, hnd, hw.vals_domain, hw.vals_neg_iff, hw.trail_vals_true,
    hw.vals_pos_on_trail, hw.vals_lvl_le, hw.trail_pos_inv, hw.frame_trail_lt, hw.frame_trail_mono,
    hw.frame_trail_before_lt⟩

public theorem coreWitnessInv_toLevel0RsnNone {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) :
    Level0RsnNone h vs := fun idx hidx hlv =>
  hw.vals_level0_rsn_none _ (hw.trail_lits_lt idx hidx) (hw.trail_vals_true idx hidx) hlv

public theorem nonActiveReason_of_level0 {h : FullHdr} {vs : ArrVals}
    (hl0 : h.cur_level = 0#64)
    (hlvl : ∀ i < h.trail_end.toNat,
      (vs.level[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat)
    (hrsn : Level0RsnNone h vs) (cref : Nat) : NonActiveReason h vs cref := by
  intro idx hidx _ rsn_ne _
  have hlz : (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
    have := hlvl idx hidx; rw [hl0] at this; exact Nat.le_zero.mp this
  exact absurd (hrsn idx hidx hlz) rsn_ne

private theorem viv_bt_pairwise_lt_range (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    exact ⟨ih, List.pairwise_singleton _ _, fun a ha _ hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact List.mem_range.mp ha⟩

private theorem viv_bt_pairwise_lt_map_succ_nodup :
    ∀ {l : List Nat}, l.Pairwise (· < ·) → (l.map (· + 1)).Nodup
  | [], _ => List.nodup_nil
  | _ :: xs, h => by
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, viv_bt_pairwise_lt_map_succ_nodup h.2⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hy_eq⟩
    have := h.1 y hy
    omega

private theorem viv_bt_nodup_subset_len :
    ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hx : x ∈ l2 := hsub x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ∈ l2.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun he => by subst he; exact hnd.1 hy)).mpr
        (hsub y (List.mem_cons_of_mem _ hy))
    have hle := viv_bt_nodup_subset_len xs (l2.erase x) hnd.2 hxs
    have hlen : (l2.erase x).length = l2.length - 1 := List.length_erase_of_mem hx
    have hpos : 0 < l2.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

private theorem viv_bt_nodup_card_le {n m : Nat} (g : Nat → Nat)
    (hg : ∀ L, 1 ≤ L → L ≤ n → ∃ i < m, g i = L) : n ≤ m := by
  suffices h : ∀ (ks : List Nat), ks.Nodup → (∀ k ∈ ks, 1 ≤ k ∧ k ≤ n) →
      ∃ is : List Nat, is.Nodup ∧ is.length = ks.length ∧
        (∀ i ∈ is, i < m ∧ g i ∈ ks) by
    obtain ⟨is, hnd, hlen, hlt⟩ :=
      h ((List.range n).map (· + 1))
        (viv_bt_pairwise_lt_map_succ_nodup (viv_bt_pairwise_lt_range n))
        (fun k hk => by
          simp only [List.mem_map, List.mem_range] at hk
          rcases hk with ⟨j, hj, rfl⟩; omega)
    have hsub : ∀ i ∈ is, i ∈ List.range m := fun i hi => List.mem_range.mpr (hlt i hi).1
    have hle := viv_bt_nodup_subset_len is (List.range m) hnd hsub
    simp only [List.length_range, List.length_map] at hle hlen
    omega
  intro ks hnd hmem
  induction ks with
  | nil => exact ⟨[], List.nodup_nil, rfl, fun _ h => by cases h⟩
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨is, hnd_is, hlen_is, hlt_is⟩ :=
      ih hnd.2 (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    obtain ⟨i0, hi0_lt, hi0_eq⟩ :=
      hg k (hmem k List.mem_cons_self).1 (hmem k List.mem_cons_self).2
    have hi0_not : i0 ∉ is := fun hin => hnd.1 (hi0_eq ▸ (hlt_is i0 hin).2)
    refine ⟨i0 :: is, List.nodup_cons.mpr ⟨hi0_not, hnd_is⟩, by simp [hlen_is], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hi0_lt, List.mem_cons.mpr (Or.inl hi0_eq)⟩
    · exact ⟨(hlt_is x hx).1, List.mem_cons_of_mem _ (hlt_is x hx).2⟩

private theorem viv_list_take_eq_map_range {α : Type} [Inhabited α] (xs : List α) {n : Nat}
    (hn : n ≤ xs.length) :
    xs.take n = (List.range n).map (fun i => xs[i]?.getD default) := by
  apply List.ext_getElem
  · simp [List.length_take, hn]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem viv_drop_map {α β : Type} (f : α → β) :
    ∀ (k : Nat) (xs : List α), List.drop k (xs.map f) = (List.drop k xs).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: xs => viv_drop_map f k xs

private theorem viv_range_split {n q : Nat} (hq : q ≤ n) :
    List.range n = List.range q ++ (List.range n).drop q := by
  exact (List.take_append_drop q (List.range n)).symm |>.trans (by
    congr 1
    apply List.ext_getElem
    · simp [List.length_range, hq]
    · intro i h1 h2; simp [List.getElem_range])

private theorem viv_filter_map {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) :
    (xs.map f).filter p = (xs.filter (fun x => p (f x))).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.filter_cons]; split <;> simp [ih]

private theorem viv_pairwise_lt_getElem {xs : List Nat} (hp : xs.Pairwise (· < ·)) :
    ∀ a b (ha : a < xs.length) (hb : b < xs.length), a < b → xs[a] < xs[b] := by
  induction xs with
  | nil => intro a b ha; simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    intro a b ha hb hab
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b => exact hp.1 _ (List.getElem_mem _)
    | succ a =>
      cases b with
      | zero => omega
      | succ b => exact ih hp.2 a b (by simp at ha; omega) (by simp at hb; omega) (by omega)

/-- Lift `BacktrackPost` (when `target_lvl.toNat < h.cur_level.toNat`) to full `CoreWitnessInv`
over `ArrSet` (`arena`, `watch_vec`, `watch_stk`, `frame_trail` unchanged). -/
public theorem coreWitnessInv_of_backtrack {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} {target_lvl : BitVec 64}
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hte_len : h.trail_end.toNat ≤ vs.trail.length)
    (hlt : target_lvl.toNat < h.cur_level.toNat)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hinc : h'.inconsistent = h.inconsistent) (hcl : h'.cur_level = target_lvl)
    (har : vs'.arena = vs.arena) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk) (hftr : vs'.frame_trail = vs.frame_trail)
    (hbt : BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason
      vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos target_lvl h'.heap_len h'.unassigned
      h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated vs'.values vs'.phases_target
      vs'.phases_best vs'.level vs'.reason vs'.trail vs'.trail_pos vs'.heap vs'.pos) :
    CoreWitnessInv F0 F_cur h' vs' := by
  have hbt_inv := coreWitnessInv_toBacktrackTrailInv hw hte_len
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hlvl_pres, hrsn_pres, hinv⟩ := hbt
  obtain ⟨hw_inv, hw_te, hw_trl, hw_vals, hw_lvl, hw_rsns⟩ := hinv hbt_inv
  have hqs_le : min (vs.frame_trail[target_lvl.toNat + 1]?.getD 0#32).toNat h.trail_end.toNat ≤
      h.trail_end.toNat := Nat.min_le_right _ _
  have hqs_eq : min (vs.frame_trail[target_lvl.toNat + 1]?.getD 0#32).toNat h.trail_end.toNat =
      (vs.frame_trail[target_lvl.toNat + 1]?.getD 0#32).toNat :=
    Nat.min_eq_left (hw.frame_trail_lt (target_lvl.toNat + 1) (by omega))
  let q_start := min (vs.frame_trail[target_lvl.toNat + 1]?.getD 0#32).toNat h.trail_end.toNat
  let keptPred : BitVec 32 → Bool :=
    fun lit => decide ((vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat)
  let keptList := btKeptList target_lvl.toNat h.trail_end.toNat vs.level vs.trail vs.frame_trail
  let f_idxs : List Nat := List.range q_start ++
    ((List.range h.trail_end.toNat).drop q_start).filter
      (fun idx => keptPred (vs.trail[idx]?.getD 0#32))
  have htake_eq : List.take h.trail_end.toNat vs.trail =
      (List.range h.trail_end.toNat).map (fun i => vs.trail[i]?.getD 0#32) :=
    viv_list_take_eq_map_range vs.trail hte_len
  have hq_take : List.take q_start vs.trail =
      (List.range q_start).map (fun i => vs.trail[i]?.getD 0#32) :=
    viv_list_take_eq_map_range vs.trail (Nat.le_trans hqs_le hte_len)
  have hdrop_take : List.drop q_start (List.take h.trail_end.toNat vs.trail) =
      ((List.range h.trail_end.toNat).drop q_start).map (fun i => vs.trail[i]?.getD 0#32) := by
    rw [htake_eq, viv_drop_map]
  have hkept_map : keptList = f_idxs.map (fun i => vs.trail[i]?.getD 0#32) := by
    dsimp only [keptList, btKeptList, f_idxs]
    rw [hq_take, hdrop_take, viv_filter_map, List.map_append]
  have hf_len : f_idxs.length = h'.trail_end.toNat := by
    have h_eq : h'.trail_end.toNat = keptList.length := by simpa using hw_te
    rw [hkept_map, List.length_map] at h_eq
    exact h_eq.symm
  have hf_pw : f_idxs.Pairwise (· < ·) := by
    have h1 : (List.range q_start ++ ((List.range h.trail_end.toNat).drop q_start)).Pairwise
        (· < ·) := by
      rw [← viv_range_split hqs_le]; exact viv_bt_pairwise_lt_range _
    rw [List.pairwise_append] at h1 ⊢
    exact ⟨h1.1, h1.2.1.sublist List.filter_sublist,
      fun a ha b hb => h1.2.2 a ha b (List.mem_filter.mp hb).1⟩
  have hf_mono : ∀ a b (ha : a < h'.trail_end.toNat) (hb : b < h'.trail_end.toNat),
      a < b → f_idxs[a]'(by omega) < f_idxs[b]'(by omega) := fun a b ha hb hab =>
    viv_pairwise_lt_getElem hf_pw a b (by omega) (by omega) hab
  have hf_mem_iff : ∀ idx, idx ∈ f_idxs ↔ idx < h.trail_end.toNat ∧
      (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat := by
    intro idx
    dsimp only [f_idxs]
    rw [List.mem_append, List.mem_filter, List.mem_range]
    constructor
    · rintro (hq | ⟨hd, hk⟩)
      · refine ⟨by omega, ?_⟩
        have hb := hw.frame_trail_before_lt (target_lvl.toNat + 1) (by omega) (by omega) idx
          (by rw [← hqs_eq]; exact hq)
        omega
      · have hr : idx ∈ List.range h.trail_end.toNat := List.mem_of_mem_drop hd
        rw [List.mem_range] at hr
        simp only [keptPred, decide_eq_true_eq] at hk
        exact ⟨hr, hk⟩
    · rintro ⟨hlt_idx, hlv_le⟩
      by_cases hq : idx < q_start
      · exact Or.inl hq
      · right
        refine ⟨?_, by simp [keptPred, hlv_le]⟩
        rw [List.mem_iff_getElem]
        refine ⟨idx - q_start, by simp [List.length_drop, List.length_range]; omega, ?_⟩
        simp [List.getElem_drop, List.getElem_range]; omega
  have hf_elem : ∀ i (hi : i < h'.trail_end.toNat),
      (vs'.trail[i]?.getD 0#32).toNat =
        (vs.trail[f_idxs[i]'(by omega)]?.getD 0#32).toNat := fun i hi => by
    have ht : (vs'.trail[i]?.getD 0#32).toNat = (keptList[i]?.getD 0#32).toNat := by
      simpa using hw_trl i (by simpa using hi)
    have heq : keptList[i]?.getD 0#32 = vs.trail[f_idxs[i]'(by omega)]?.getD 0#32 := by
      rw [hkept_map, List.getElem?_eq_getElem (by rw [List.length_map]; omega),
        Option.getD_some, List.getElem_map]
    exact ht.trans (congrArg BitVec.toNat heq)
  have hf_get_spec : ∀ i (hi : i < h'.trail_end.toNat),
      f_idxs[i]'(by omega) < h.trail_end.toNat ∧
        (vs.level[(vs.trail[f_idxs[i]'(by omega)]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
          target_lvl.toNat :=
    fun i hi => (hf_mem_iff _).mp (List.getElem_mem _)
  have hf_lvl_eq : ∀ i (hi : i < h'.trail_end.toNat),
      vs'.level[(vs'.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32 =
        vs.level[(vs.trail[f_idxs[i]'(by omega)]?.getD 0#32).toNat / 2]?.getD 0#32 := by
    intro i hi
    have hs := hf_get_spec i hi
    rw [hf_elem i hi, hw_lvl _ hs.1]
    simp only [hs.2, ite_true]
  have hf_rsns_eq : ∀ i (hi : i < h'.trail_end.toNat),
      vs'.reason[(vs'.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        vs.reason[(vs.trail[f_idxs[i]'(by omega)]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 := by
    intro i hi
    have hs := hf_get_spec i hi
    rw [hf_elem i hi, hw_rsns _ hs.1]
    simp only [hs.2, ite_true]
  have hf_find : ∀ idx, idx < h.trail_end.toNat →
      (vs.level[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl.toNat →
      ∃ i, ∃ (_ : i < h'.trail_end.toNat), f_idxs[i]'(by omega) = idx := by
    intro idx hidx hlv
    have hm : idx ∈ f_idxs := (hf_mem_iff idx).mpr ⟨hidx, hlv⟩
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hm
    exact ⟨i, by omega, heq⟩
  have hlevels' : ∀ L, 1 ≤ L → L ≤ h'.cur_level.toNat →
      ∃ i < h'.trail_end.toNat,
        (vs'.level[(vs'.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = L := by
    intro L hL1 hL2
    rw [hcl] at hL2
    obtain ⟨idx, hidx, hlv⟩ := hw.levels_inhabited L hL1 (by omega)
    obtain ⟨i, hi, rfl⟩ := hf_find idx hidx (by omega)
    exact ⟨i, hi, by rw [hf_lvl_eq i hi]; exact hlv⟩
  refine
    { ext_sound := hcv ▸ hw.ext_sound
      inconsistent_sound := hinc ▸ hw.inconsistent_sound
      arena := by rw [hcv, hal, har]; exact hw.arena
      watches := by rw [hcv, hal, hwl, hdm, har, hwv, hws]; exact hw.watches
      cur_level_le := viv_bt_nodup_card_le
        (fun i => (vs'.level[(vs'.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
        hlevels'
      trail_lits_lt := fun i hi => by
        rw [hcv, hf_elem i hi]; exact hw.trail_lits_lt _ (hf_get_spec i hi).1
      trail_vars_nodup := fun i j hi hj heq => by
        rw [hf_elem i hi, hf_elem j hj] at heq
        have hij := hw.trail_vars_nodup _ _ (hf_get_spec i hi).1 (hf_get_spec j hj).1 heq
        refine Classical.byContradiction (fun hne => ?_)
        rcases Nat.lt_or_gt_of_ne hne with hlt_ij | hlt_ji
        · have := hf_mono i j hi hj hlt_ij; omega
        · have := hf_mono j i hj hi hlt_ji; omega
      vals_domain := fun l hl => by
        rw [hcv] at hl
        exact hw_inv.vals_domain l hl
      vals_neg_iff := fun l hl => by
        rw [hcv] at hl
        exact hw_inv.vals_neg_iff l hl
      trail_vals_true := fun i hi => hw_inv.trail_vals_true i hi
      vals_pos_on_trail := fun l hl hv hpos => by
        rw [hcv] at hl
        exact hw_inv.vals_pos_on_trail l hl hv hpos
      vals_lvl_le := fun l hl hv => by
        rw [hcv] at hl
        simpa only [hcl, backtrackRawHdrSet, FullHdr.set_heap_len, FullHdr.set_unassigned,
          FullHdr.set_q_search_idx, FullHdr.set_q_search_stamp, FullHdr.set_trail_end,
          FullHdr.set_propagated, FullHdr.set_cur_level] using hw_inv.vals_lvl_le l hl hv
      dec_earliest := fun i j hi hj hlv_eq ⟨hpos, hrsn⟩ => by
        rw [hf_lvl_eq i hi, hf_lvl_eq j hj] at hlv_eq
        rw [hf_lvl_eq j hj] at hpos
        rw [hf_rsns_eq j hj] at hrsn
        have hij := hw.dec_earliest _ _ (hf_get_spec i hi).1 (hf_get_spec j hj).1
          hlv_eq ⟨hpos, hrsn⟩
        refine Classical.byContradiction (fun hlt_ji => ?_)
        have := hf_mono i j hi hj (by omega); omega
      levels_inhabited := hlevels'
      vals_level0_sound := fun l hl hv1 hlv0 => by
        rw [hcv] at hl
        rw [hw_vals l hl] at hv1
        split at hv1
        · next hle =>
          have hlv_eq : vs'.level[l / 2]?.getD 0#32 = vs.level[l / 2]?.getD 0#32 :=
            hlvl_pres (l / 2) (by omega) hle
          rw [hlv_eq] at hlv0
          exact hw.vals_level0_sound l hl hv1 hlv0
        · cases hv1
      trail_pos_inv := fun i hi => by simpa [backtrackRawHdrSet] using hw_inv.trail_pos_inv i hi
      vals_level0_rsn_none := fun l hl hv1 hlv0 => by
        rw [hcv] at hl
        rw [hw_vals l hl] at hv1
        split at hv1
        · next hle =>
          have hlv_eq : vs'.level[l / 2]?.getD 0#32 = vs.level[l / 2]?.getD 0#32 :=
            hlvl_pres (l / 2) (by omega) hle
          have hrs_eq : vs'.reason[l / 2]?.getD 0xFFFFFFFF#32 =
              vs.reason[l / 2]?.getD 0xFFFFFFFF#32 := hrsn_pres (l / 2) (by omega) hle
          rw [hlv_eq] at hlv0
          rw [hrs_eq]
          exact hw.vals_level0_rsn_none l hl hv1 hlv0
        · cases hv1
      frame_trail_lt := fun L hL => by
        rw [hftr]; rw [hcl] at hL
        have hm := hw.frame_trail_mono L (target_lvl.toNat + 1) (by omega) (by omega)
        rw [ite_eq_right (Nat.succ_ne_zero _)] at hm
        have hlen_c : keptList.length = h'.trail_end.toNat := by simpa using hw_te.symm
        have hqs_trl : q_start ≤ vs.trail.length := Nat.le_trans hqs_le hte_len
        have hlen_k : q_start ≤ keptList.length := by
          dsimp only [keptList, btKeptList]
          rw [List.length_append, List.length_take, Nat.min_eq_left hqs_trl]
          exact Nat.le_add_right _ _
        omega
      frame_trail_mono := fun L1 L2 h12 h2 => by
        rw [hftr]; rw [hcl] at h2; exact hw.frame_trail_mono L1 L2 h12 (by omega)
      frame_trail_before_lt := fun L h1 h2 i hi => by
        rw [hftr] at hi; rw [hcl] at h2
        have hm := hw.frame_trail_mono L (target_lvl.toNat + 1) (by omega) (by omega)
        rw [ite_eq_right (by omega : L ≠ 0), ite_eq_right (Nat.succ_ne_zero _)] at hm
        have hlen_c : keptList.length = h'.trail_end.toNat := by simpa using hw_te.symm
        have hqs_trl : q_start ≤ vs.trail.length := Nat.le_trans hqs_le hte_len
        have hlen_k : q_start ≤ keptList.length := by
          dsimp only [keptList, btKeptList]
          rw [List.length_append, List.length_take, Nat.min_eq_left hqs_trl]
          exact Nat.le_add_right _ _
        have hi_qs : i < q_start := by omega
        have hf_i : f_idxs[i]'(by omega) = i := by
          dsimp only [f_idxs]
          rw [List.getElem_append_left (by simp [hi_qs])]
          simp
        rw [hf_lvl_eq i (by omega), hf_i]
        exact hw.frame_trail_before_lt L h1 (by omega) i hi
      reason_inv := fun idx hidx hne => by
        have hspec := hf_get_spec idx hidx
        rw [hf_rsns_eq idx hidx] at hne
        have hr := hw.reason_inv _ hspec.1 hne
        dsimp only at hr ⊢
        rw [hf_rsns_eq idx hidx, hf_elem idx hidx]
        split at hr <;> split
        · refine ⟨hcv ▸ hr.1, hr.2.1, ?_⟩
          rcases hr.2.2 with ⟨hlv0, hval0⟩ | ⟨m0, hm0_lt, hm0_eq, hm0_lv⟩
          · left
            let ot := (vs.reason[(vs.trail[f_idxs[idx]'(by omega)]?.getD 0#32).toNat / 2]?.getD
                0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat
            have hot_lt : ot < 2 * h.cur_vars.toNat := hr.1
            have hlv_eq := hlvl_pres (ot / 2) (by omega) (by rw [hlv0]; omega)
            have hval_eq := hw_vals ot hot_lt
            simp only [show (vs.level[ot / 2]?.getD 0#32).toNat ≤ target_lvl.toNat by
                rw [hlv0]; omega, ↓reduceIte] at hval_eq
            exact ⟨by rw [hlv_eq]; exact hlv0, by rw [hval_eq]; exact hval0⟩
          · right
            have hm0_le : (vs.level[(vs.trail[m0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
                target_lvl.toNat := by
              rw [hm0_eq, Common.nat_xor1_div2]; omega
            obtain ⟨m, hm, hm_eq⟩ := hf_find m0 (by omega) hm0_le
            refine ⟨m, ?_, (hf_elem m hm).trans (hm_eq ▸ hm0_eq), ?_⟩
            · refine Classical.byContradiction (fun hge => ?_)
              rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hge) with rfl | hlt_m
              · omega
              · have := hf_mono idx m hidx hm hlt_m; omega
            · have hrlv : (vs.reason[(vs.trail[f_idxs[idx]'(by omega)]?.getD 0#32).toNat / 2]?.getD
                    0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat / 2 =
                    (vs.trail[m0]?.getD 0#32).toNat / 2 := by
                rw [hm0_eq, Common.nat_xor1_div2]
              rw [hrlv, hw_lvl m0 (by omega), hw_lvl _ hspec.1]
              simp only [hm0_le, hspec.2, ite_true]
              rw [← hrlv]; exact hm0_lv
        · contradiction
        · contradiction
        · refine ⟨?_, ?_, fun q hq => ?_⟩
          · simpa only [har, hal] using hr.1
          · simpa only [arenaClauseGarb, arenaHdr, har] using hr.2.1
          · have hq0 : q ∈ arenaClauseLits vs.arena
                (vs.reason[(vs.trail[f_idxs[idx]'(by omega)]?.getD 0#32).toNat / 2]?.getD
                  0xFFFFFFFF#32).toNat := by
              unfold arenaClauseLits arenaClauseSize at hq ⊢; rwa [har] at hq
            rcases hr.2.2 q hq0 with rfl | ⟨hlv0, hval0⟩ | ⟨m0, hm0_lt, hm0_eq, hm0_lv⟩
            · exact Or.inl rfl
            · right; left
              have hq_lt : q < 2 * h.cur_vars.toNat :=
                hw.arena.lits_lt _ hr.1 hr.2.1 q hq0
              have hlv_eq := hlvl_pres (q / 2) (by omega) (by omega)
              have hval_eq := hw_vals q hq_lt
              simp only [show (vs.level[q / 2]?.getD 0#32).toNat ≤ target_lvl.toNat by omega,
                ↓reduceIte] at hval_eq
              exact ⟨by rw [hlv_eq]; exact hlv0, by rw [hval_eq]; exact hval0⟩
            · right; right
              have hm0_le : (vs.level[(vs.trail[m0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
                  target_lvl.toNat := by
                rw [hm0_eq, Common.nat_xor1_div2]; omega
              obtain ⟨m, hm, hm_eq⟩ := hf_find m0 (by omega) hm0_le
              refine ⟨m, ?_, (hf_elem m hm).trans (hm_eq ▸ hm0_eq), ?_⟩
              · refine Classical.byContradiction (fun hge => ?_)
                rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hge) with rfl | hlt_m
                · omega
                · have := hf_mono idx m hidx hm hlt_m; omega
              · have hrlv : (vs.trail[m0]?.getD 0#32).toNat / 2 = q / 2 := by
                  rw [hm0_eq, Common.nat_xor1_div2]
                rw [← hrlv, hw_lvl m0 (by omega), hw_lvl _ hspec.1]
                simp only [hm0_le, hspec.2, ite_true]
                rw [hrlv]; exact hm0_lv
      reason_lit_mem := fun idx hidx hne hmask => by
        have hspec := hf_get_spec idx hidx
        rw [hf_rsns_eq idx hidx] at hne hmask
        rw [hf_rsns_eq idx hidx, hf_elem idx hidx]
        have hm := hw.reason_lit_mem _ hspec.1 hne hmask
        unfold arenaClauseLits arenaClauseSize at hm ⊢; rwa [har]
      srch_ok := by rw [har, hal]; exact hw.srch_ok }

/-! ## 5. `DenseWatchLargeOk` Preservation Helpers (`Vivify`) -/

public theorem viv_bv32_bit30_31_zero_of_lt {x : BitVec 32} (hx : x.toNat < 2 ^ 30) :
    (x &&& 0xC0000000#32) = 0#32 := by
  grind (instances := 0)

public theorem viv_arena_slot34_of_lits {ar ar' : List (BitVec 32)} {r : Nat}
    (hsz3 : 3 ≤ arenaClauseSize ar r) (hbd : r + 3 + arenaClauseSize ar r ≤ ar.length)
    (hbd' : r + 3 + arenaClauseSize ar' r ≤ ar'.length)
    (hsz : arenaClauseSize ar' r = arenaClauseSize ar r)
    (hlits : arenaClauseLits ar' r = arenaClauseLits ar r) :
    (ar'[r + 3]?.getD 0#32).toNat = (ar[r + 3]?.getD 0#32).toNat ∧
    (ar'[r + 4]?.getD 0#32).toNat = (ar[r + 4]?.getD 0#32).toNat := by
  have h3_lt : r + 3 < ar.length := by omega
  have h4_lt : r + 4 < ar.length := by omega
  have h3_lt' : r + 3 < ar'.length := by omega
  have h4_lt' : r + 4 < ar'.length := by omega
  have h0_mem : ((arenaClauseLits ar' r)[0]? ) = (arenaClauseLits ar r)[0]? := by rw [hlits]
  have h1_mem : ((arenaClauseLits ar' r)[1]? ) = (arenaClauseLits ar r)[1]? := by rw [hlits]
  unfold arenaClauseLits at h0_mem h1_mem
  rw [hsz] at h0_mem h1_mem
  have h0' : (ar'[r + 3]'h3_lt').toNat = (ar[r + 3]'h3_lt).toNat := by
    simpa [hsz3, show 0 < arenaClauseSize ar r by omega,
      show 0 < min (arenaClauseSize ar r) (ar'.length - (r + 3)) by omega,
      show 0 < min (arenaClauseSize ar r) (ar.length - (r + 3)) by omega] using h0_mem
  have h1' : (ar'[r + 4]'h4_lt').toNat = (ar[r + 4]'h4_lt).toNat := by
    simpa [show 1 < arenaClauseSize ar r by omega,
      show 1 < min (arenaClauseSize ar r) (ar'.length - (r + 3)) by omega,
      show 1 < min (arenaClauseSize ar r) (ar.length - (r + 3)) by omega,
      Nat.add_assoc] using h1_mem
  rw [List.getElem?_eq_getElem h3_lt', List.getElem?_eq_getElem h3_lt,
    List.getElem?_eq_getElem h4_lt', List.getElem?_eq_getElem h4_lt]
  exact ⟨by simpa using h0', by simpa using h1'⟩

public theorem viv_denseWatchLargeOk_of_arenaKeep {h h' : FullHdr} {vs vs' : ArrVals}
    (hwat : DenseWatchLargeOk h vs)
    (hdm : h'.dense_mode = h.dense_mode) (hcv : h'.cur_vars = h.cur_vars)
    (_hal : h'.arena_len = h.arena_len) (hoom : h'.oom = 0#64 → h.oom = 0#64)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk)
    (hrefs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hkeep : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r ∧
      (vs'.arena[r + 3]?.getD 0#32).toNat = (vs.arena[r + 3]?.getD 0#32).toNat ∧
      (vs'.arena[r + 4]?.getD 0#32).toNat = (vs.arena[r + 4]?.getD 0#32).toNat) :
    DenseWatchLargeOk h' vs' := by
  intro hdm' l hl
  have ⟨hnd, hall⟩ := hwat (hdm ▸ hdm') l (hcv ▸ hl)
  rw [hwv, hws]
  refine ⟨hnd, fun pr hmem => ?_⟩
  have ⟨h1, h2, h3⟩ := hall pr hmem
  refine ⟨hcv ▸ h1, hrefs ▸ h2, fun hoom' hng' => ?_⟩
  obtain ⟨hg, h3eq, h4eq⟩ := hkeep pr.2.toNat h2
  have hng : ((vs.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
    change arenaClauseGarb vs.arena pr.2.toNat = false
    rw [← hg]; exact hng'
  rw [h3eq, h4eq]
  exact h3 (hoom hoom') hng

public theorem viv_denseWatchLargeOk_markGarb_gen {h h' : FullHdr} {vs vs' : ArrVals}
    {cref : Nat} (hwat : DenseWatchLargeOk h vs)
    (hdm : h'.dense_mode = h.dense_mode) (hcv : h'.cur_vars = h.cur_vars)
    (_hal : h'.arena_len = h.arena_len) (hoom : h'.oom = 0#64 → h.oom = 0#64)
    (hrefs : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hsub : ∀ l < 2 * h.cur_vars.toNat,
      (arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
        (watchSize vs'.watch_vec l)).Sublist
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)))
    (hgarb_c : arenaClauseGarb vs'.arena cref = true)
    (hother : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r ≠ cref →
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r ∧
      (vs'.arena[r + 3]?.getD 0#32).toNat = (vs.arena[r + 3]?.getD 0#32).toNat ∧
      (vs'.arena[r + 4]?.getD 0#32).toNat = (vs.arena[r + 4]?.getD 0#32).toNat) :
    DenseWatchLargeOk h' vs' := by
  intro hdm' l hl
  have hl0 : l < 2 * h.cur_vars.toNat := hcv ▸ hl
  have ⟨hnd, hall⟩ := hwat (hdm ▸ hdm') l hl0
  refine ⟨((hsub l hl0).map _).nodup hnd, fun pr hmem => ?_⟩
  have ⟨h1, h2, h3⟩ := hall pr ((hsub l hl0).mem hmem)
  refine ⟨hcv ▸ h1, hrefs ▸ h2, fun hoom' hng' => ?_⟩
  by_cases hrc : pr.2.toNat = cref
  · change arenaClauseGarb vs'.arena pr.2.toNat = false at hng'
    rw [hrc, hgarb_c] at hng'; cases hng'
  · obtain ⟨hg, h3eq, h4eq⟩ := hother pr.2.toNat h2 hrc
    have hng : ((vs.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
      change arenaClauseGarb vs.arena pr.2.toNat = false
      rw [← hg]; exact hng'
    rw [h3eq, h4eq]
    exact h3 (hoom hoom') hng

public theorem viv_denseWatchLargeOk_unwatch_two {h0 h2 : FullHdr}
    {vs0 vs2 : ArrVals} {wv1 ws1 : List (BitVec 32)} {cref l0 l1 : BitVec 32}
    (hdw0 : DenseWatchLargeOk h0 vs0) (hdm0 : h0.dense_mode = 0#64) (hoom0 : h0.oom = 0#64)
    (hgarb0 : arenaClauseGarb vs0.arena cref.toNat = false)
    (_hl0_lt : l0.toNat < 2 * h0.cur_vars.toNat) (_hl1_lt : l1.toNat < 2 * h0.cur_vars.toNat)
    (hl0_slot : (vs0.arena[cref.toNat + 3]?.getD 0#32).toNat = l0.toNat)
    (hl1_slot : (vs0.arena[cref.toNat + 4]?.getD 0#32).toNat = l1.toNat)
    (hsub1 : ∀ l < 2 * h0.cur_vars.toNat,
      (arenaWatchLargePairs ws1 (watchOff wv1 l) (watchSize wv1 l)).Sublist
        (arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l) (watchSize vs0.watch_vec l)))
    (habs1 : ∀ pr ∈ arenaWatchLargePairs ws1 (watchOff wv1 l0.toNat) (watchSize wv1 l0.toNat),
      pr.2 ≠ cref)
    (hsub2 : ∀ l < 2 * h0.cur_vars.toNat,
      (arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
        (watchSize vs2.watch_vec l)).Sublist
        (arenaWatchLargePairs ws1 (watchOff wv1 l) (watchSize wv1 l)))
    (habs2 : ∀ pr ∈ arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l1.toNat)
      (watchSize vs2.watch_vec l1.toNat), pr.2 ≠ cref)
    (har2 : vs2.arena = vs0.arena) (hcv2 : h2.cur_vars = h0.cur_vars)
    (hal2 : h2.arena_len = h0.arena_len) (_hdm2 : h2.dense_mode = 0#64) :
    DenseWatchLargeOk h2 vs2 ∧
      ∀ l < 2 * h2.cur_vars.toNat,
        ∀ pr ∈ arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
          (watchSize vs2.watch_vec l), pr.2 ≠ cref := by
  have hdw2 : DenseWatchLargeOk h2 vs2 := by
    intro hdm2' l hl
    have hl0 : l < 2 * h0.cur_vars.toNat := hcv2 ▸ hl
    have ⟨hnd0, hall0⟩ := hdw0 hdm0 l hl0
    have hsub := (hsub2 l hl0).trans (hsub1 l hl0)
    refine ⟨(hsub.map _).nodup hnd0, fun pr hmem => ?_⟩
    have ⟨p1, p2, p3⟩ := hall0 pr (hsub.mem hmem)
    refine ⟨hcv2 ▸ p1, hal2 ▸ har2 ▸ p2, fun _ hng => ?_⟩
    have hng0 : ((vs0.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
      rwa [har2] at hng
    rw [har2]
    exact p3 hoom0 hng0
  refine ⟨hdw2, fun l hl pr hmem hce => ?_⟩
  have hl0 : l < 2 * h0.cur_vars.toNat := hcv2 ▸ hl
  have ⟨_, hall0⟩ := hdw0 hdm0 l hl0
  have hmem1 := (hsub2 l hl0).mem hmem
  have hmem0 := (hsub1 l hl0).mem hmem1
  have hslots := (hall0 pr hmem0).2.2 hoom0 (by simpa [arenaClauseGarb, arenaHdr, hce] using hgarb0)
  rw [hce, hl0_slot, hl1_slot] at hslots
  rcases hslots with hll0 | hll1
  · subst hll0; exact habs1 pr hmem1 hce
  · subst hll1; exact habs2 pr hmem hce

public theorem viv_denseWatchLargeOk_push_one_ok {F_cur : List (List Nat)} {ha hb : FullHdr}
    {vsa vsb : ArrVals} {ar_orig : List (BitVec 32)} {cref lit w0 : BitVec 32}
    (hnot : ∀ pr ∈ arenaWatchLargePairs vsa.watch_stk (watchOff vsa.watch_vec lit.toNat)
      (watchSize vsa.watch_vec lit.toNat), pr.2 ≠ cref)
    (hdw : DenseWatchLargeOk ha vsa)
    (hda : ha.dense_mode = 0#64) (_hdb : hb.dense_mode = 0#64)
    (hcva : hb.cur_vars = ha.cur_vars) (hala : hb.arena_len = ha.arena_len)
    (hooma : ha.oom = 0#64) (_hoomb : hb.oom = 0#64)
    (hara : vsa.arena = ar_orig) (harb : vsb.arena = ar_orig)
    (href0 : cref.toNat ∈ arenaClauseRefs ar_orig ha.arena_len.toNat)
    (hlit : lit.toNat < 2 * ha.cur_vars.toNat)
    (hw0_lt : w0.toNat < 2 * ha.cur_vars.toNat) (hw0_f : (w0 &&& 0x80000000#32) = 0#32)
    (hslot : (ar_orig[cref.toNat + 3]?.getD 0#32).toNat = lit.toNat ∨
      (ar_orig[cref.toNat + 4]?.getD 0#32).toNat = lit.toNat)
    (hwa : WatchesInv F_cur ha.cur_vars.toNat ha.arena_len.toNat ha.wlen.toNat
      vsa.arena vsa.watch_vec vsa.watch_stk)
    (hpush : Dense.PushWatchPost ha vsa.watch_vec vsa.watch_stk lit w0 cref 2#32
      true hb.wlen vsb.watch_vec vsb.watch_stk vsb.wsort) :
    DenseWatchLargeOk hb vsb := by
  intro _ l hl
  have hl_a : l < 2 * ha.cur_vars.toNat := hcva ▸ hl
  obtain ⟨_, _, _, _, _, hoth, honT, _⟩ := hpush
  by_cases hll : l = lit.toNat
  · subst hll
    obtain ⟨_, _, hsz, hpre, hw0', hw1'⟩ := honT rfl
    have hsl' := watchSliceOk_relocate hpre (hwa.slices lit.toNat hlit)
    have heq : arenaWatchLargePairs vsb.watch_stk (watchOff vsb.watch_vec lit.toNat)
        (watchSize vsb.watch_vec lit.toNat) =
        arenaWatchLargePairs vsa.watch_stk (watchOff vsa.watch_vec lit.toNat)
          (watchSize vsa.watch_vec lit.toNat) ++ [(w0, cref)] := by
      rw [hsz]
      change arenaWatchLargePairs vsb.watch_stk (watchOff vsb.watch_vec lit.toNat)
          (watchSize vsa.watch_vec lit.toNat + 2) = _
      rw [arenaWatchLargePairs_append_pair hsl' hw0' (hw1' rfl) hw0_f,
        arenaWatchLargePairs_congr_slice hpre]
    rw [heq]
    have ⟨hnd_old, hall_old⟩ := hdw hda lit.toNat hlit
    refine ⟨?_, fun pr hmem => ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨hnd_old, by simp, fun x hx y hy => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy; subst hy
      rcases List.mem_map.mp hx with ⟨pr0, hpr0, rfl⟩
      exact fun heqv => hnot pr0 hpr0 (BitVec.eq_of_toNat_eq heqv)
    · rcases List.mem_append.mp hmem with hmem_o | hmem_n
      · have ⟨p1, p2, p3⟩ := hall_old pr hmem_o
        refine ⟨hcva ▸ p1, by rwa [hala, harb, ← hara], fun _ hng => ?_⟩
        have hng_a : ((vsa.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
          rwa [hara, ← harb]
        rw [harb, ← hara]
        exact p3 hooma hng_a
      · simp only [List.mem_singleton] at hmem_n; subst hmem_n
        exact ⟨hcva ▸ hw0_lt, by rw [hala, harb]; exact href0,
          fun _ _ => by rw [harb]; exact hslot⟩
  · obtain ⟨hsz, hpre⟩ := hoth l hl_a hll
    have heq : arenaWatchLargePairs vsb.watch_stk (watchOff vsb.watch_vec l)
        (watchSize vsb.watch_vec l) =
        arenaWatchLargePairs vsa.watch_stk (watchOff vsa.watch_vec l)
          (watchSize vsa.watch_vec l) := by
      rw [hsz]; exact arenaWatchLargePairs_congr_slice hpre
    rw [heq]
    have ⟨hnd_old, hall_old⟩ := hdw hda l hl_a
    refine ⟨hnd_old, fun pr hmem => ?_⟩
    have ⟨p1, p2, p3⟩ := hall_old pr hmem
    refine ⟨hcva ▸ p1, by rwa [hala, harb, ← hara], fun _ hng => ?_⟩
    have hng_a : ((vsa.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
      rwa [hara, ← harb]
    rw [harb, ← hara]
    exact p3 hooma hng_a

public theorem viv_denseWatchLargeOk_push_two_ok {F_cur : List (List Nat)} {h0 h1 h2 : FullHdr}
    {vs0 vs1 vs2 : ArrVals} {cref l0 l1 : BitVec 32}
    (habs : ∀ l < 2 * h0.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l)
        (watchSize vs0.watch_vec l), pr.2 ≠ cref)
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (hdm0 : h0.dense_mode = 0#64) (hoom0 : h0.oom = 0#64)
    (href0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hgarb0 : arenaClauseGarb vs0.arena cref.toNat = false)
    (hother : ∀ r ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat, r ≠ cref.toNat →
      arenaClauseGarb vs0.arena r = arenaClauseGarb vs0.arena r)
    (har_eq : vs1.arena = vs0.arena) (har2_eq : vs2.arena = vs0.arena)
    (hl0_lt : l0.toNat < 2 * h0.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h0.cur_vars.toNat)
    (hl0_slot : (vs0.arena[cref.toNat + 3]?.getD 0#32).toNat = l0.toNat)
    (hl1_slot : (vs0.arena[cref.toNat + 4]?.getD 0#32).toNat = l1.toNat)
    (hne_lits : l0 ≠ l1)
    (hw0 : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk)
    (hp1 : Dense.PushWatchPost h0 vs0.watch_vec vs0.watch_stk l0 (l1 &&& 0x7FFFFFFF#32) cref 2#32
      true h1.wlen vs1.watch_vec vs1.watch_stk vs1.wsort)
    (hcv1 : h1.cur_vars = h0.cur_vars) (hal1 : h1.arena_len = h0.arena_len)
    (hdm1 : h1.dense_mode = 0#64) (hoom1 : h1.oom = 0#64)
    (hw1 : WatchesInv F_cur h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat
      vs1.arena vs1.watch_vec vs1.watch_stk)
    (hp2 : Dense.PushWatchPost h1 vs1.watch_vec vs1.watch_stk l1 (l0 &&& 0x7FFFFFFF#32) cref 2#32
      true h2.wlen vs2.watch_vec vs2.watch_stk vs2.wsort)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hdm2 : h2.dense_mode = 0#64) (hoom2 : h2.oom = 0#64) :
    DenseWatchLargeOk h2 vs2 := by
  have _ := hother; have _ := hgarb0
  have h1_dw : DenseWatchLargeOk h1 vs1 := viv_denseWatchLargeOk_push_one_ok
    (habs l0.toNat hl0_lt) hdw0 hdm0 hdm1 hcv1 hal1 hoom0 hoom1 rfl har_eq href0
    hl0_lt (Nat.lt_of_le_of_lt (by rw [BitVec.toNat_and]; exact Nat.and_le_left) hl1_lt)
    (by rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32 : BitVec 32) = 0#32 from rfl,
      BitVec.and_zero])
    (Or.inl hl0_slot) hw0 hp1
  have hnot1 : ∀ pr ∈ arenaWatchLargePairs vs1.watch_stk (watchOff vs1.watch_vec l1.toNat)
      (watchSize vs1.watch_vec l1.toNat), pr.2 ≠ cref := by
    intro pr hmem
    obtain ⟨_, _, _, _, _, hoth, _, _⟩ := hp1
    have hne : l1.toNat ≠ l0.toNat := fun h => hne_lits (BitVec.eq_of_toNat_eq h).symm
    obtain ⟨hsz, hpre⟩ := hoth l1.toNat (hcv1 ▸ hl1_lt) hne
    have hmem0 : pr ∈ arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l1.toNat)
        (watchSize vs0.watch_vec l1.toNat) := by
      rwa [hsz, arenaWatchLargePairs_congr_slice hpre] at hmem
    exact habs l1.toNat hl1_lt pr hmem0
  exact viv_denseWatchLargeOk_push_one_ok hnot1 h1_dw hdm1 hdm2
    (hcv2.trans hcv1.symm) (hal2.trans hal1.symm) hoom1 hoom2 har_eq har2_eq
    (hal1 ▸ href0) (hcv1 ▸ hl1_lt)
    (hcv1 ▸ Nat.lt_of_le_of_lt (by rw [BitVec.toNat_and]; exact Nat.and_le_left) hl0_lt)
    (by rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32 : BitVec 32) = 0#32 from rfl,
      BitVec.and_zero])
    (Or.inr hl1_slot) hw1 hp2

public theorem viv_denseWatchLargeOk_push_one_oom {F_cur : List (List Nat)} {h0 h1 : FullHdr}
    {vs0 vs1 : ArrVals} {cref lit w0 : BitVec 32} {ok : Bool}
    (habs : ∀ pr ∈ arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec lit.toNat)
      (watchSize vs0.watch_vec lit.toNat), pr.2 ≠ cref)
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (hdm0 : h0.dense_mode = 0#64)
    (href0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (har_eq : vs1.arena = vs0.arena)
    (hlit_lt : lit.toNat < 2 * h0.cur_vars.toNat)
    (hw0_lt : w0.toNat < 2 * h0.cur_vars.toNat)
    (hw0_f : (w0 &&& 0x80000000#32) = 0#32)
    (hw0 : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk)
    (hp1 : Dense.PushWatchPost h0 vs0.watch_vec vs0.watch_stk lit w0 cref 2#32
      ok h1.wlen vs1.watch_vec vs1.watch_stk vs1.wsort)
    (hcv1 : h1.cur_vars = h0.cur_vars) (hal1 : h1.arena_len = h0.arena_len)
    (_hdm1 : h1.dense_mode = 0#64) :
    DenseWatchLargeOk (h1.set_oom 1#64) vs1 := by
  intro hdm1' l hl
  have hl0 : l < 2 * h0.cur_vars.toNat := hcv1 ▸ hl
  obtain ⟨_, _, _, _, _, hoth, honT, honF⟩ := hp1
  have ⟨hnd_old, hall_old⟩ := hdw0 hdm0 l hl0
  have hold_pairs : ∀ pr ∈ arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l)
      (watchSize vs0.watch_vec l),
      pr.1.toNat < 2 * (h1.set_oom 1#64).cur_vars.toNat ∧
      pr.2.toNat ∈ arenaClauseRefs vs1.arena (h1.set_oom 1#64).arena_len.toNat ∧
      ((h1.set_oom 1#64).oom = 0#64 →
        ((vs1.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
        (vs1.arena[pr.2.toNat + 3]?.getD 0#32).toNat = l ∨
        (vs1.arena[pr.2.toNat + 4]?.getD 0#32).toNat = l) := fun pr hmem =>
    ⟨hcv1 ▸ (hall_old pr hmem).1,
      by change pr.2.toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat
         rw [hal1, har_eq]; exact (hall_old pr hmem).2.1,
      fun h1 _ => by change (1#64 : BitVec 64) = 0#64 at h1; exact absurd h1 (by decide)⟩
  by_cases hll : l = lit.toNat
  · subst hll
    cases ok with
    | false =>
      obtain ⟨hsz, hpre⟩ := honF rfl hlit_lt
      have heq : arenaWatchLargePairs vs1.watch_stk (watchOff vs1.watch_vec lit.toNat)
          (watchSize vs1.watch_vec lit.toNat) =
          arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec lit.toNat)
            (watchSize vs0.watch_vec lit.toNat) := by
        rw [hsz]; exact arenaWatchLargePairs_congr_slice hpre
      rw [heq]
      exact ⟨hnd_old, fun pr hmem => hold_pairs pr hmem⟩
    | true =>
      obtain ⟨_, _, hsz, hpre, hw0', hw1'⟩ := honT rfl
      have hsl' := watchSliceOk_relocate hpre (hw0.slices lit.toNat hlit_lt)
      have heq : arenaWatchLargePairs vs1.watch_stk (watchOff vs1.watch_vec lit.toNat)
          (watchSize vs1.watch_vec lit.toNat) =
          arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec lit.toNat)
            (watchSize vs0.watch_vec lit.toNat) ++ [(w0, cref)] := by
        rw [hsz]
        change arenaWatchLargePairs vs1.watch_stk (watchOff vs1.watch_vec lit.toNat)
            (watchSize vs0.watch_vec lit.toNat + 2) = _
        rw [arenaWatchLargePairs_append_pair hsl' hw0' (hw1' rfl) hw0_f,
          arenaWatchLargePairs_congr_slice hpre]
      rw [heq]
      refine ⟨?_, fun pr hmem => ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨hnd_old, by simp, fun x hx y hy => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy; subst hy
        rcases List.mem_map.mp hx with ⟨pr0, hpr0, rfl⟩
        exact fun heqv => habs pr0 hpr0 (BitVec.eq_of_toNat_eq heqv)
      · rcases List.mem_append.mp hmem with hmem_o | hmem_n
        · exact hold_pairs pr hmem_o
        · simp only [List.mem_singleton] at hmem_n; subst hmem_n
          refine ⟨hcv1 ▸ hw0_lt, ?_, fun h1 _ => by
            change (1#64 : BitVec 64) = 0#64 at h1; exact absurd h1 (by decide)⟩
          change cref.toNat ∈ arenaClauseRefs vs1.arena h1.arena_len.toNat
          rw [hal1, har_eq]; exact href0
  · obtain ⟨hsz, hpre⟩ := hoth l hl0 hll
    have heq : arenaWatchLargePairs vs1.watch_stk (watchOff vs1.watch_vec l)
        (watchSize vs1.watch_vec l) =
        arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l)
          (watchSize vs0.watch_vec l) := by
      rw [hsz]; exact arenaWatchLargePairs_congr_slice hpre
    rw [heq]
    exact ⟨hnd_old, fun pr hmem => hold_pairs pr hmem⟩

private theorem viv_watchLargePairs_binTail {wstk : List (BitVec 32)} :
    ∀ {p d : Nat},
      (∀ k < d, ∃ w0 : BitVec 32, wstk[p + k]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32) →
      arenaWatchLargePairs wstk p d = []
  | _, 0, _ => rfl
  | p, d + 1, h => by
    obtain ⟨w0, hp, hf⟩ := h 0 (Nat.zero_lt_succ _)
    unfold arenaWatchLargePairs
    rw [Nat.add_zero] at hp
    rw [hp]; simp only [Option.getD_some, hf, ↓reduceIte]
    exact viv_watchLargePairs_binTail fun k hk => by
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) (by omega)

private theorem viv_watchLargePairs_of_watchSlice_binExtend
    {F_cur : List (List Nat)} {cv al : Nat} {ar wstk wstk' : List (BitVec 32)} {lit : Nat} :
    ∀ {p p' rem d : Nat},
      WatchSliceOk F_cur cv al ar wstk lit p rem →
      (∀ k < rem, wstk'[p' + k]? = wstk[p + k]?) →
      (∀ k, rem ≤ k → k < rem + d →
        ∃ w0 : BitVec 32, wstk'[p' + k]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32) →
      arenaWatchLargePairs wstk' p' (rem + d) = arenaWatchLargePairs wstk p rem
  | p, p', 0, d, .empty, _, htail => by
    rw [Nat.zero_add] at htail ⊢
    exact viv_watchLargePairs_binTail fun k hk => htail k (Nat.zero_le _) hk
  | p, p', rem + 1, d, .bin (w0 := w0) hp0 hf _ _ _ hrest, hpre, htail => by
    have hp0' : wstk'[p']? = some w0 := by
      simpa only [Nat.add_zero] using (hpre 0 (Nat.zero_lt_succ _)).trans hp0
    rw [show rem + 1 + d = (rem + d) + 1 by omega]
    unfold arenaWatchLargePairs
    rw [hp0, hp0']; simp only [Option.getD_some, hf, ↓reduceIte]
    exact viv_watchLargePairs_of_watchSlice_binExtend hrest
      (fun k hk => by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hpre (k + 1) (by omega))
      (fun k hk1 hk2 => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 k] using htail (k + 1) (by omega) (by omega))
  | p, p', rem + 2, d, .large (w0 := w0) (cref := cref) hp0 hp1 hf _ _ hrest, hpre, htail => by
    have hp0' : wstk'[p']? = some w0 := by
      simpa only [Nat.add_zero] using (hpre 0 (by omega)).trans hp0
    have hp1' : wstk'[p' + 1]? = some cref := (hpre 1 (by omega)).trans hp1
    rw [show rem + 2 + d = (rem + d) + 2 by omega]
    unfold arenaWatchLargePairs
    rw [hp0, hp1, hp0', hp1']; simp only [Option.getD_some, hf, ↓reduceIte]
    congr 1
    exact viv_watchLargePairs_of_watchSlice_binExtend hrest
      (fun k hk => by simpa only [Nat.add_assoc, Nat.add_comm 2 k] using hpre (k + 2) (by omega))
      (fun k hk1 hk2 => by
        simpa only [Nat.add_assoc, Nat.add_comm 2 k] using htail (k + 2) (by omega) (by omega))

public theorem viv_largePairs_of_bin_extend {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals} {ar_orig : List (BitVec 32)}
    (hwat : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      ar_orig vs.watch_vec vs.watch_stk)
    (hwe : Clause.WatchBinExtendOk F_cur h vs vs') :
    ∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
        (watchSize vs'.watch_vec l) =
      arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l) := by
  intro l hl
  obtain ⟨hsz_le, hpre, hbin⟩ := hwe l hl
  rw [show watchSize vs'.watch_vec l = watchSize vs.watch_vec l +
      (watchSize vs'.watch_vec l - watchSize vs.watch_vec l) by omega]
  exact viv_watchLargePairs_of_watchSlice_binExtend (hwat.slices l hl) hpre fun k hk1 hk2 => by
    obtain ⟨w0, hw0, hhf, _⟩ := hbin k hk1 (by omega)
    exact ⟨w0, hw0, hhf⟩

public theorem viv_denseWatchLargeOk_of_abs_upd {h : FullHdr} {vs vs' : ArrVals}
    {cref : BitVec 32}
    (hdw : DenseWatchLargeOk h vs)
    (hwv_eq : vs'.watch_vec = vs.watch_vec) (hws_eq : vs'.watch_stk = vs.watch_stk)
    (hrefs : arenaClauseRefs vs'.arena h.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (habs : ∀ l < 2 * h.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l), pr.2 ≠ cref)
    (hother : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r ≠ cref.toNat →
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs.arena r ∧
      (vs'.arena[r + 3]?.getD 0#32).toNat = (vs.arena[r + 3]?.getD 0#32).toNat ∧
      (vs'.arena[r + 4]?.getD 0#32).toNat = (vs.arena[r + 4]?.getD 0#32).toNat) :
    DenseWatchLargeOk h vs' := by
  intro hdm l hl
  rw [hwv_eq, hws_eq]
  have ⟨hnd, hall⟩ := hdw hdm l hl
  refine ⟨hnd, fun pr hmem => ?_⟩
  have ⟨p1, p2, p3⟩ := hall pr hmem
  have hne : pr.2.toNat ≠ cref.toNat := fun h => habs l hl pr hmem (BitVec.eq_of_toNat_eq h)
  have ⟨hgb, hs3, hs4⟩ := hother pr.2.toNat p2 hne
  refine ⟨p1, hrefs ▸ p2, fun hoom hng => ?_⟩
  have hng0 : ((vs.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
    change arenaClauseGarb vs.arena pr.2.toNat = false
    rw [← hgb]; exact hng
  rw [hs3, hs4]
  exact p3 hoom hng0

public theorem viv_frameDecOk_of_curLevel_zero {h : FullHdr} {vs : ArrVals}
    (hcl : h.cur_level = 0#64) : VivFrameDecOk h vs := fun L h1 hL => by
  rw [hcl] at hL; simp at hL; omega

public theorem viv_frameDecOk_congr {h h' : FullHdr} {vs vs' : ArrVals}
    (hfd : VivFrameDecOk h vs) (hcl : h'.cur_level.toNat ≤ h.cur_level.toNat)
    (hcv : h'.cur_vars = h.cur_vars) (hfd_eq : vs'.frame_dec = vs.frame_dec)
    (hvl : vs'.values = vs.values) (hlv : vs'.level = vs.level)
    (hrs : vs'.reason = vs.reason) : VivFrameDecOk h' vs' := fun L h1 hL => by
  rw [hfd_eq, hcv, hvl, hlv, hrs]
  exact hfd L h1 (Nat.le_trans hL hcl)

public theorem viv_frameDecOk_of_backtrack {h h' : FullHdr} {vs vs' : ArrVals}
    {target_lvl : BitVec 64}
    (hfd : VivFrameDecOk h vs) (hcv : h'.cur_vars = h.cur_vars)
    (hcl : h'.cur_level = target_lvl) (htl : target_lvl.toNat < h.cur_level.toNat)
    (hfd_eq : vs'.frame_dec = vs.frame_dec)
    (hbti : BacktrackTrailInv h vs.values vs.level vs.trail vs.trail_pos vs.frame_trail)
    (hbt : BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason
      vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos target_lvl h'.heap_len
      h'.unassigned h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated
      vs'.values vs'.phases_target vs'.phases_best vs'.level vs'.reason vs'.trail
      vs'.trail_pos vs'.heap vs'.pos) :
    VivFrameDecOk h' vs' := fun L h1 hL => by
  have hL_le_tl : L ≤ target_lvl.toNat := by rwa [hcl] at hL
  have ⟨hdl_lt, hval, hlvl, hrsn⟩ := hfd L h1 (by omega)
  have hdl_v : (vs.frame_dec[L]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := by omega
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hlvl_p, hrsn_p, hti⟩ := hbt
  have ⟨_, _, _, hval_p, _, _⟩ := hti hbti
  have hle_tl : (vs.level[(vs.frame_dec[L]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      target_lvl.toNat := by omega
  rw [hfd_eq, hcv]
  refine ⟨hdl_lt, ?_, ?_, ?_⟩
  · rw [hval_p _ hdl_lt, ite_eq_left hle_tl]; exact hval
  · rw [hlvl_p _ hdl_v hle_tl]; exact hlvl
  · rw [hrsn_p _ hdl_v hle_tl]; exact hrsn

public theorem viv_nodup_len_le {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have ih := viv_nodup_len_le hnd.2 (ys := ys.erase a) fun x hx =>
      (List.mem_erase_of_ne (fun h => hnd.1 (by rw [← h]; exact hx))).mpr
        (hsub x (List.mem_cons_of_mem a hx))
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    rw [List.length_erase_of_mem ha] at ih
    simp only [List.length_cons]; omega

end LeanQbe.T.Examples.Kissat.Proofs.Vivify

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers

public theorem vivUnreasonArrs_nodup : vivUnreasonArrs.Nodup := by decide

public theorem vivMarkGarbArrs_nodup : vivMarkGarbArrs.Nodup := by decide

public theorem vivBestImpliedArrs_nodup : vivBestImpliedArrs.Nodup := by decide

public theorem vivReestablishArrs_nodup : vivReestablishArrs.Nodup := by decide

public theorem vivSiftCountsArrs_nodup : vivSiftCountsArrs.Nodup := by decide

public theorem vivCollectArrs_nodup : vivCollectArrs.Nodup := by decide

public theorem vivSortScheduleArrs_nodup : vivSortScheduleArrs.Nodup := by decide

public theorem vivSortSiftArrs_nodup : vivSortSiftArrs.Nodup := by decide

public theorem vivSimplifyArrs_nodup : vivSimplifyArrs.Nodup := by decide

public theorem vivCommitArrs_nodup : vivCommitArrs.Nodup := by decide

public theorem vivDeduceArrs_nodup : vivDeduceArrs.Nodup := by decide

public theorem vivFullArrs_nodup : vivFullArrs.Nodup := by decide

namespace VivMetaPres

public theorem refl (h : FullHdr) : VivMetaPres h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem trans {h₁ h₂ h₃ : FullHdr} (h₁₂ : VivMetaPres h₁ h₂) (h₂₃ : VivMetaPres h₂ h₃) :
    VivMetaPres h₁ h₃ :=
  ⟨h₁₂.cfg.trans h₂₃.cfg, h₂₃.cur_vars.trans h₁₂.cur_vars, h₂₃.arena_len.trans h₁₂.arena_len,
   h₂₃.first_reducible.trans h₁₂.first_reducible,
   h₂₃.probing.trans h₁₂.probing, h₂₃.fuel.trans h₁₂.fuel, h₂₃.dense_mode.trans h₁₂.dense_mode,
   h₂₃.wlen.trans h₁₂.wlen, h₂₃.inconsistent.trans h₁₂.inconsistent, h₂₃.oom.trans h₁₂.oom,
   h₂₃.tmp_len.trans h₁₂.tmp_len, h₂₃.min_clr_len.trans h₁₂.min_clr_len,
   h₂₃.extend_len.trans h₁₂.extend_len, h₂₃.delayed_len.trans h₁₂.delayed_len,
   h₂₃.d_cur.trans h₁₂.d_cur, h₂₃.d_val.trans h₁₂.d_val⟩

end VivMetaPres

/-- Project `VivDeduceCoreOk` from `CoreWitnessInv`. -/
public theorem vivDeduceCoreOk_of_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) :
    VivDeduceCoreOk F0 F_cur h vs :=
  { ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    arena := hw.arena
    cur_level_le := hw.cur_level_le
    trail_lits_lt := hw.trail_lits_lt
    trail_vars_nodup := hw.trail_vars_nodup
    vals_domain := hw.vals_domain
    vals_neg_iff := hw.vals_neg_iff
    trail_vals_true := hw.trail_vals_true
    vals_pos_on_trail := hw.vals_pos_on_trail
    vals_lvl_le := hw.vals_lvl_le
    dec_earliest := hw.dec_earliest
    levels_inhabited := hw.levels_inhabited
    vals_level0_sound := hw.vals_level0_sound
    trail_pos_inv := hw.trail_pos_inv
    vals_level0_rsn_none := hw.vals_level0_rsn_none
    frame_trail_lt := hw.frame_trail_lt
    frame_trail_mono := hw.frame_trail_mono
    frame_trail_before_lt := hw.frame_trail_before_lt
    reason_inv := hw.reason_inv
    reason_lit_mem := hw.reason_lit_mem
    srch_ok := hw.srch_ok }

/-- Rebuild `CoreWitnessInv` from `VivDeduceCoreOk` and `ModeWatchesInv`. -/
public theorem coreWitnessInv_of_vivDeduceCoreOk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hd : VivDeduceCoreOk F0 F_cur h vs)
    (hw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena vs.watch_vec vs.watch_stk) :
    CoreWitnessInv F0 F_cur h vs :=
  { ext_sound := hd.ext_sound
    inconsistent_sound := hd.inconsistent_sound
    arena := hd.arena
    watches := hw
    cur_level_le := hd.cur_level_le
    trail_lits_lt := hd.trail_lits_lt
    trail_vars_nodup := hd.trail_vars_nodup
    vals_domain := hd.vals_domain
    vals_neg_iff := hd.vals_neg_iff
    trail_vals_true := hd.trail_vals_true
    vals_pos_on_trail := hd.vals_pos_on_trail
    vals_lvl_le := hd.vals_lvl_le
    dec_earliest := hd.dec_earliest
    levels_inhabited := hd.levels_inhabited
    vals_level0_sound := hd.vals_level0_sound
    trail_pos_inv := hd.trail_pos_inv
    vals_level0_rsn_none := hd.vals_level0_rsn_none
    frame_trail_lt := hd.frame_trail_lt
    frame_trail_mono := hd.frame_trail_mono
    frame_trail_before_lt := hd.frame_trail_before_lt
    reason_inv := hd.reason_inv
    reason_lit_mem := hd.reason_lit_mem
    srch_ok := hd.srch_ok }

end LeanQbe.T.Examples.Kissat.Spec.Vivify
