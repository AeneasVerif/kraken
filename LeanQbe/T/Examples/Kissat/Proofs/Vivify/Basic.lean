/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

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

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Pure `BitVec` & Header Flag Helpers -/

public theorem viv_bv32_bit_disj (x mask target : BitVec 32)
    (hm : (target &&& mask) = 0#32) :
    ((x ||| target) &&& mask) = (x &&& mask) ∧
    ((x &&& ~~~target) &&& mask) = (x &&& mask) := by
  refine ⟨?_, ?_⟩ <;> (ext i; have := congrArg (·[i]) hm; grind)

public theorem viv_bit24_or_pres (x : BitVec 32) :
    ((x ||| 0x01000000#32) &&& 0x00080000#32) = (x &&& 0x00080000#32) ∧
    ((x ||| 0x01000000#32) &&& 0x00800000#32) = (x &&& 0x00800000#32) ∧
    ((x ||| 0x01000000#32) &&& 0x00400000#32) = (x &&& 0x00400000#32) ∧
    ((x ||| 0x01000000#32) &&& 0x00200000#32) = (x &&& 0x00200000#32) ∧
    ((x ||| 0x01000000#32) &&& 0x0007FFFF#32) = (x &&& 0x0007FFFF#32) :=
  ⟨(viv_bv32_bit_disj x 0x00080000#32 0x01000000#32 (by decide)).1,
   (viv_bv32_bit_disj x 0x00800000#32 0x01000000#32 (by decide)).1,
   (viv_bv32_bit_disj x 0x00400000#32 0x01000000#32 (by decide)).1,
   (viv_bv32_bit_disj x 0x00200000#32 0x01000000#32 (by decide)).1,
   (viv_bv32_bit_disj x 0x0007FFFF#32 0x01000000#32 (by decide)).1⟩

public theorem viv_bit24_clear_pres (x : BitVec 32) :
    ((x &&& ~~~0x01000000#32) &&& 0x00080000#32) = (x &&& 0x00080000#32) ∧
    ((x &&& ~~~0x01000000#32) &&& 0x00800000#32) = (x &&& 0x00800000#32) ∧
    ((x &&& ~~~0x01000000#32) &&& 0x00400000#32) = (x &&& 0x00400000#32) ∧
    ((x &&& ~~~0x01000000#32) &&& 0x00200000#32) = (x &&& 0x00200000#32) ∧
    ((x &&& ~~~0x01000000#32) &&& 0x0007FFFF#32) = (x &&& 0x0007FFFF#32) :=
  ⟨(viv_bv32_bit_disj x 0x00080000#32 0x01000000#32 (by decide)).2,
   (viv_bv32_bit_disj x 0x00800000#32 0x01000000#32 (by decide)).2,
   (viv_bv32_bit_disj x 0x00400000#32 0x01000000#32 (by decide)).2,
   (viv_bv32_bit_disj x 0x00200000#32 0x01000000#32 (by decide)).2,
   (viv_bv32_bit_disj x 0x0007FFFF#32 0x01000000#32 (by decide)).2⟩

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

public theorem viv_bv32_bit31_clr_of_lt {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x &&& 0x80000000#32) = 0#32 := by
  grind

public theorem viv_bv32_bit31_set_nz {x : BitVec 32} :
    ((x ||| 0x80000000#32) &&& 0x80000000#32) ≠ 0#32 := by
  intro h
  have h31 := congrArg (·[31]) h
  revert h31
  simp [show (0x80000000#32 : BitVec 32)[31] = true by decide]

public theorem viv_bv32_ne_sent_of_lt {x : BitVec 32} (hlt : x.toNat < 2 ^ 31) :
    x ≠ 0xFFFFFFFF#32 := by
  grind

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

public theorem viv_arenaVivPres_refl (al : Nat) (ar : List (BitVec 32)) :
    VivArenaVivPres al ar ar :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

public theorem viv_arenaVivPres_trans {al : Nat} {ar0 ar1 ar2 : List (BitVec 32)}
    (h01 : VivArenaVivPres al ar0 ar1) (h12 : VivArenaVivPres al ar1 ar2) :
    VivArenaVivPres al ar0 ar2 := by
  refine ⟨h12.1.trans h01.1, fun r hr => ?_⟩
  obtain ⟨a1, b1, c1, d1, e1, f1, g1, s1⟩ := h01.2 r hr
  obtain ⟨a2, b2, c2, d2, e2, f2, g2, s2⟩ := h12.2 r (h01.1.symm ▸ hr)
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1,
    f2.trans f1, g2.trans g1, s2.trans s1⟩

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
  exact ⟨hw.trail_lits_lt, hnd, hw.vals_domain, hw.vals_true_iff, hw.vals_false_iff,
    hw.lvl_le, hw.trail_pos_inv, hw.frame_trail_lt, hw.frame_trail_mono,
    hw.frame_trail_before_lt⟩

public theorem coreWitnessInv_toLevel0RsnNone {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) :
    Level0RsnNone h vs := fun idx hidx hlv => hw.level0_rsn_none idx hidx hlv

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
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinv⟩ := hbt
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
      vals_true_iff := fun l hl => by
        rw [hcv] at hl
        simpa only [backtrackRawHdrSet, FullHdr.set_heap_len, FullHdr.set_unassigned,
          FullHdr.set_q_search_idx, FullHdr.set_q_search_stamp, FullHdr.set_trail_end,
          FullHdr.set_propagated, FullHdr.set_cur_level] using hw_inv.vals_true_iff l hl
      vals_false_iff := fun l hl => by
        rw [hcv] at hl
        simpa only [backtrackRawHdrSet, FullHdr.set_heap_len, FullHdr.set_unassigned,
          FullHdr.set_q_search_idx, FullHdr.set_q_search_stamp, FullHdr.set_trail_end,
          FullHdr.set_propagated, FullHdr.set_cur_level] using hw_inv.vals_false_iff l hl
      lvl_le := fun i hi => by
        rw [hcl, hf_lvl_eq i hi]; exact (hf_get_spec i hi).2
      dec_earliest := fun i j hi hj hlv_eq ⟨hpos, hrsn⟩ => by
        rw [hf_lvl_eq i hi, hf_lvl_eq j hj] at hlv_eq
        rw [hf_lvl_eq j hj] at hpos
        rw [hf_rsns_eq j hj] at hrsn
        have hij := hw.dec_earliest _ _ (hf_get_spec i hi).1 (hf_get_spec j hj).1
          hlv_eq ⟨hpos, hrsn⟩
        refine Classical.byContradiction (fun hlt_ji => ?_)
        have := hf_mono i j hi hj (by omega); omega
      levels_inhabited := hlevels'
      level0_sound := fun i hi hlv0 => by
        rw [hf_lvl_eq i hi] at hlv0; rw [hf_elem i hi]
        exact hw.level0_sound _ (hf_get_spec i hi).1 hlv0
      trail_pos_inv := fun i hi => by simpa [backtrackRawHdrSet] using hw_inv.trail_pos_inv i hi
      level0_rsn_none := fun idx hidx hlv0 => by
        rw [hf_lvl_eq idx hidx] at hlv0; rw [hf_rsns_eq idx hidx]
        exact hw.level0_rsn_none _ (hf_get_spec idx hidx).1 hlv0
      frame_trail_lt := fun L hL => by
        rw [hftr]; rw [hcl] at hL
        have hm := hw.frame_trail_mono L (target_lvl.toNat + 1) (by omega) (by omega)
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
          obtain ⟨m0, hm0_lt, hm0_eq, hm0_lv⟩ := hr.2.2
          have hm0_le : (vs.level[(vs.trail[m0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
              target_lvl.toNat := by
            rw [hm0_eq, Clause.nat_xor1_div2]; omega
          obtain ⟨m, hm, hm_eq⟩ := hf_find m0 (by omega) hm0_le
          refine ⟨m, ?_, (hf_elem m hm).trans (hm_eq ▸ hm0_eq), ?_⟩
          · refine Classical.byContradiction (fun hge => ?_)
            rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hge) with rfl | hlt_m
            · omega
            · have := hf_mono idx m hidx hm hlt_m; omega
          · have hrlv : (vs.reason[(vs.trail[f_idxs[idx]'(by omega)]?.getD 0#32).toNat / 2]?.getD
                  0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat / 2 =
                  (vs.trail[m0]?.getD 0#32).toNat / 2 := by
              rw [hm0_eq, Clause.nat_xor1_div2]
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
            rcases hr.2.2 q hq0 with rfl | ⟨m0, hm0_lt, hm0_eq, hm0_lv⟩
            · exact Or.inl rfl
            · right
              have hm0_le : (vs.level[(vs.trail[m0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
                  target_lvl.toNat := by
                rw [hm0_eq, Clause.nat_xor1_div2]; omega
              obtain ⟨m, hm, hm_eq⟩ := hf_find m0 (by omega) hm0_le
              refine ⟨m, ?_, (hf_elem m hm).trans (hm_eq ▸ hm0_eq), ?_⟩
              · refine Classical.byContradiction (fun hge => ?_)
                rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hge) with rfl | hlt_m
                · omega
                · have := hf_mono idx m hidx hm hlt_m; omega
              · have hrlv : (vs.trail[m0]?.getD 0#32).toNat / 2 = q / 2 := by
                  rw [hm0_eq, Clause.nat_xor1_div2]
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

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
