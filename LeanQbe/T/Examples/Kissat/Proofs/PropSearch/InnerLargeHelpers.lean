/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WatchFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.WitnessHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.ArenaSplitHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.InnerBin
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Shared Inner Large-Watch Helpers & Invariant Updates (`Proofs.PropSearch.InnerLargeHelpers`)

Provides:
1. `PropOvfExit` structure capturing the delayed-watch overflow exit out of `innerReplDelExpr`.
2. Pure arena / literal / invariant helpers (`propInnerInv_set_srch`, `propInnerInv_repl_del`,
   `propInnerInv_write_large_skip`, `large_clause_falsified`, `large_unit_inv`,
   `otherWlp_swap_watched`, `otherWlp_skip_cref_not_mem`, `lits_xor_other`).
3. Separation-logic carve/pack helpers for `[.arena, .delayed]`, `[.watch_stk]`,
   and `[.arena, .level]`.

Zero `Proof.*` imports (`R3`), zero hub imports (`R9`), zero `public section` (`R2`),
`framecalc.check = true` (`R7`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. `PropOvfExit` & Pure Arena / Invariant Helpers -/

/-- Delayed-watch overflow exit state produced by `innerReplDelExpr` (`pok = true`) after storing
`arena[cref + 1] := ri` and leaving the watched slots `[0]/[1]/[ri]` unswapped for
`PostOvfTail`. -/
public structure PropOvfExit (mode : PropSearchMode) (F0 : CNF Nat) (F_cur : List (List Nat))
    (ctx : PropStaticCtx) (hSlice : FullHdr) (vs0 : ArrVals) (hMem h : FullHdr) (vs : ArrVals)
    (notLit32 w0 cref other repl : BitVec 32) (off end_v : Nat) (ri : BitVec 64)
    (st : PropInnerState) (R : Mem 64 → Prop) (m : Mem 64) : Prop where
  inv_ovf : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st
  q_add2_le_p : st.q.toNat + 2 ≤ st.p.toNat
  dlim_le : ctx.dlim.toNat ≤ st.di.toNat
  cref_lt31 : cref.toNat < 0x80000000
  cref_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat
  cref_ng : arenaClauseGarb vs.arena cref.toNat = false
  csz_ge3 : 3 ≤ arenaClauseSize vs.arena cref.toNat
  ri_ge2 : 2 ≤ ri.toNat
  ri_lt : ri.toNat < arenaClauseSize vs.arena cref.toNat
  w0_lt : w0.toNat < 2 * h.cur_vars.toNat
  w0_flag : (w0 &&& pwBinFlag) = 0#32
  repl_lt : repl.toNat < 2 * h.cur_vars.toNat
  repl_ne_not : repl.toNat ≠ notLit32.toNat
  other_lt : other.toNat < 2 * h.cur_vars.toNat
  other_flag : (other &&& pwBinFlag) = 0#32
  ar_lits :
    ((vs.arena[cref.toNat + 3]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 4]?.getD 0#32 = other) ∨
      (vs.arena[cref.toNat + 4]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 3]?.getD 0#32 = other)) ∧
    vs.arena[cref.toNat + 3 + ri.toNat]? = some repl
  cref_not_pref : cref.toNat ∉
    (arenaWatchLargePairs vs.watch_stk off (st.q.toNat - off)).map (·.2.toNat)
  cref_not_rem : cref.toNat ∉
    (arenaWatchLargePairs vs.watch_stk st.p.toNat (end_v - st.p.toNat)).map (·.2.toNat)
  cref_not_del : ∀ j < st.di.toNat / 3, (vs.delayed[3 * j + 2]?.getD 0#32).toNat ≠ cref.toNat
  cref_not_other_wlp : cref.toNat ∉
    (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec repl.toNat)
      (watchSize vs.watch_vec repl.toNat)).map (·.2.toNat)
  no_large_absurd : PropNoLarge hSlice vs0 → False
  mem : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m

public theorem arenaPermEq_trans {al : Nat} {a0 a1 a2 : List (BitVec 32)}
    (h01 : ArenaPermEq al a0 a1) (h12 : ArenaPermEq al a1 a2) : ArenaPermEq al a0 a2 := by
  refine ⟨h12.1.trans h01.1, fun r hr => ?_⟩
  have h0 := h01.2 r hr
  have h1 := h12.2 r (h01.1 ▸ hr)
  exact ⟨h1.1.trans h0.1, h1.2.1.trans h0.2.1, h1.2.2.trans h0.2.2⟩

public theorem lits_xor_other {l0 l1 not_lit : BitVec 32}
    (hl : l0 = not_lit ∨ l1 = not_lit) :
    (l0 = not_lit ∧ l0 ^^^ l1 ^^^ not_lit = l1) ∨
    (l1 = not_lit ∧ l0 ^^^ l1 ^^^ not_lit = l0) := by
  rcases hl with rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp [BitVec.getLsbD_xor, Bool.xor_comm]
  · right; refine ⟨rfl, ?_⟩
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp [BitVec.getLsbD_xor]

public theorem arena_lit_mem {ar : List (BitVec 32)} {cref r : Nat}
    (hr : r < arenaClauseSize ar cref) (hfit : cref + 3 + arenaClauseSize ar cref ≤ ar.length) :
    (ar[cref + 3 + r]?.getD 0#32).toNat ∈ arenaClauseLits ar cref := by
  unfold arenaClauseLits
  rw [List.mem_map]
  refine ⟨ar[cref + 3 + r]'(by omega), ?_, ?_⟩
  · have ht : r < (List.take (arenaClauseSize ar cref) (List.drop (cref + 3) ar)).length := by
      rw [List.length_take, List.length_drop]; omega
    have hg : (List.take (arenaClauseSize ar cref) (List.drop (cref + 3) ar))[r]'ht =
        ar[cref + 3 + r]'(by omega) := by
      simp [List.getElem_take, List.getElem_drop]
    rw [← hg]; exact List.getElem_mem ht
  · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem mem_arena_lit_ex {ar : List (BitVec 32)} {cref l : Nat}
    (hfit : cref + 3 + arenaClauseSize ar cref ≤ ar.length)
    (hl : l ∈ arenaClauseLits ar cref) :
    ∃ r < arenaClauseSize ar cref, (ar[cref + 3 + r]?.getD 0#32).toNat = l := by
  unfold arenaClauseLits at hl
  rw [List.mem_map] at hl
  rcases hl with ⟨w, hw, rfl⟩
  rw [List.mem_iff_getElem] at hw
  rcases hw with ⟨r, hr, hw_eq⟩
  have hsz : r < arenaClauseSize ar cref := by
    rw [List.length_take, List.length_drop] at hr; omega
  refine ⟨r, hsz, ?_⟩
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  have h1 : (List.take (arenaClauseSize ar cref) (List.drop (cref + 3) ar))[r]'hr =
      ar[cref + 3 + r]'(by omega) := by
    simp [List.getElem_take, List.getElem_drop]
  rw [← hw_eq, h1]

public theorem nodup_repl_ne {ar : List (BitVec 32)} {cref ri : Nat} {l0 l1 repl : BitVec 32}
    (hnd : ((arenaClauseLits ar cref).map (· / 2)).Nodup)
    (hcsz3 : 3 ≤ arenaClauseSize ar cref)
    (hfit : cref + 3 + arenaClauseSize ar cref ≤ ar.length)
    (hri2 : 2 ≤ ri) (hri_lt : ri < arenaClauseSize ar cref)
    (hl0 : ar[cref + 3]? = some l0) (hl1 : ar[cref + 4]? = some l1)
    (hrep : ar[cref + 3 + ri]? = some repl) :
    repl.toNat ≠ l0.toNat ∧ repl.toNat ≠ l1.toNat := by
  let xs := ((ar.drop (cref + 3)).take (arenaClauseSize ar cref)).map (fun w => w.toNat / 2)
  have hxs : xs = (arenaClauseLits ar cref).map (· / 2) := by
    simp [xs, arenaClauseLits, List.map_map]; rfl
  have hnd' : xs.Nodup := hxs ▸ hnd
  have hlen : xs.length = arenaClauseSize ar cref := by
    simp [xs, List.length_map, List.length_take, List.length_drop]; omega
  have hget : ∀ i (hi : i < arenaClauseSize ar cref),
      xs[i]'(hlen ▸ hi) = (ar[cref + 3 + i]'(by omega)).toNat / 2 := fun i hi => by
    simp [xs, List.getElem_map, List.getElem_take, List.getElem_drop]
  have h_l0 : xs[0]'(hlen ▸ by omega) = l0.toNat / 2 := by
    rw [hget 0 (by omega)]
    have := (List.getElem?_eq_getElem (by omega : cref + 3 + 0 < ar.length)).symm.trans hl0
    rw [Option.some.inj this]
  have h_l1 : xs[1]'(hlen ▸ by omega) = l1.toNat / 2 := by
    rw [hget 1 (by omega)]
    have := (List.getElem?_eq_getElem (by omega : cref + 3 + 1 < ar.length)).symm.trans hl1
    rw [Option.some.inj this]
  have h_rep : xs[ri]'(hlen ▸ hri_lt) = repl.toNat / 2 := by
    rw [hget ri hri_lt]
    have := (List.getElem?_eq_getElem (by omega : cref + 3 + ri < ar.length)).symm.trans hrep
    rw [Option.some.inj this]
  have hp := List.pairwise_iff_getElem.mp hnd'
  have h0r : xs[0]'(hlen ▸ by omega) ≠ xs[ri]'(hlen ▸ hri_lt) :=
    hp 0 ri (by omega) (by omega) (by omega)
  have h1r : xs[1]'(hlen ▸ by omega) ≠ xs[ri]'(hlen ▸ hri_lt) :=
    hp 1 ri (by omega) (by omega) (by omega)
  have hne0 : l0.toNat / 2 ≠ repl.toNat / 2 := fun h => h0r (by rw [h_l0, h_rep, h])
  have hne1 : l1.toNat / 2 ≠ repl.toNat / 2 := fun h => h1r (by rw [h_l1, h_rep, h])
  exact ⟨fun h => hne0 (by rw [h]), fun h => hne1 (by rw [h])⟩

public theorem large_false_lvl_le {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {l : Nat}
    (hw : CoreWitnessInv F0 F_cur h vs) (hlt : l < 2 * h.cur_vars.toNat)
    (hf : vs.values[l]?.getD 0#8 = 0xFF#8) :
    (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat := by
  have ht := (hw.vals_neg_iff l hlt).mp hf
  have hdiv : (l ^^^ 1) / 2 = l / 2 := nat_xor1_div2 l
  have hle := hw.vals_lvl_le (l ^^^ 1) (by omega) ht
  simpa [hdiv] using hle

public theorem large_clause_falsified {vs : ArrVals} {cref : Nat}
    {l0 l1 not_lit other : BitVec 32}
    (hfit : cref + 3 + arenaClauseSize vs.arena cref ≤ vs.arena.length)
    (hnl_or : l0 = not_lit ∨ l1 = not_lit) (hoth : other = l0 ^^^ l1 ^^^ not_lit)
    (hl0 : vs.arena[cref + 3]? = some l0) (hl1 : vs.arena[cref + 4]? = some l1)
    (hnot_f : vs.values[not_lit.toNat]?.getD 0#8 = 0xFF#8)
    (hoth_f : vs.values[other.toNat]?.getD 0#8 = 0xFF#8)
    (hrest : ∀ r, 2 ≤ r → r < arenaClauseSize vs.arena cref →
      vs.values[(vs.arena[cref + 3 + r]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    ∀ l ∈ arenaClauseLits vs.arena cref, vs.values[l]?.getD 0#8 = 0xFF#8 := by
  intro l hl
  obtain ⟨r, hr_lt, rfl⟩ := mem_arena_lit_ex hfit hl
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr2) with hr0 | hr1
    · have hr0' : r = 0 := by omega
      subst hr0'
      rw [Nat.add_zero, hl0, Option.getD_some]
      rcases lits_xor_other hnl_or with ⟨rfl, _⟩ | ⟨_, hoth_eq⟩
      · exact hnot_f
      · rw [← hoth_eq, ← hoth]; exact hoth_f
    · subst hr1
      rw [show cref + 3 + 1 = cref + 4 by omega, hl1, Option.getD_some]
      rcases lits_xor_other hnl_or with ⟨_, hoth_eq⟩ | ⟨rfl, _⟩
      · rw [← hoth_eq, ← hoth]; exact hoth_f
      · exact hnot_f
  · exact hrest r hr2 hr_lt

public theorem large_unit_inv {vs : ArrVals} {cref : Nat} {l0 l1 not_lit other : BitVec 32}
    (hfit : cref + 3 + arenaClauseSize vs.arena cref ≤ vs.arena.length)
    (hnl_or : l0 = not_lit ∨ l1 = not_lit) (hoth : other = l0 ^^^ l1 ^^^ not_lit)
    (hl0 : vs.arena[cref + 3]? = some l0) (hl1 : vs.arena[cref + 4]? = some l1)
    (hnot_f : vs.values[not_lit.toNat]?.getD 0#8 = 0xFF#8)
    (hrest : ∀ r, 2 ≤ r → r < arenaClauseSize vs.arena cref →
      vs.values[(vs.arena[cref + 3 + r]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    ∀ l ∈ arenaClauseLits vs.arena cref, l = other.toNat ∨ vs.values[l]?.getD 0#8 = 0xFF#8 := by
  intro l hl
  obtain ⟨r, hr_lt, rfl⟩ := mem_arena_lit_ex hfit hl
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr2) with hr0 | hr1
    · have hr0' : r = 0 := by omega
      subst hr0'
      rw [Nat.add_zero, hl0, Option.getD_some]
      rcases lits_xor_other hnl_or with ⟨rfl, _⟩ | ⟨_, hoth_eq⟩
      · exact Or.inr hnot_f
      · exact Or.inl (by rw [hoth, hoth_eq])
    · subst hr1
      rw [show cref + 3 + 1 = cref + 4 by omega, hl1, Option.getD_some]
      rcases lits_xor_other hnl_or with ⟨_, hoth_eq⟩ | ⟨rfl, _⟩
      · exact Or.inl (by rw [hoth, hoth_eq])
      · exact Or.inr hnot_f
  · exact Or.inr (hrest r hr2 hr_lt)

public theorem otherWlp_skip_cref_not_mem {cv al : Nat}
    {ar wvec wstk : List (BitVec 32)} {not_lit cref l0 l1 other : BitVec 32} {l : Nat}
    (hwlp : arenaWatchLargePairsOk (arenaClauseRefs ar al) ar 0#64 cv l
      (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)))
    (hng : arenaClauseGarb ar cref.toNat = false)
    (hl0 : ar[cref.toNat + 3]? = some l0) (hl1 : ar[cref.toNat + 4]? = some l1)
    (hnl_or : l0 = not_lit ∨ l1 = not_lit) (hoth : other = l0 ^^^ l1 ^^^ not_lit)
    (hne_not : l ≠ not_lit.toNat) (hne_oth : l ≠ other.toNat) :
    cref.toNat ∉
      (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)).map (·.2.toNat) := by
  intro hmem
  rcases List.mem_map.mp hmem with ⟨pr, hpr, hcr⟩
  have ⟨_, _, hslot⟩ := hwlp.2 pr hpr
  have hgb : (ar[pr.2.toNat]?.getD 0#32 &&& 524288#32 != 0#32) = false := by
    rw [hcr]; exact hng
  have hsl := hslot rfl hgb
  rw [hcr, hl0, hl1, Option.getD_some, Option.getD_some] at hsl
  rcases lits_xor_other hnl_or with ⟨rfl, hoth_eq⟩ | ⟨rfl, hoth_eq⟩
  · rw [← hoth_eq, ← hoth] at hsl
    rcases hsl with h | h
    · exact hne_not h.symm
    · exact hne_oth h.symm
  · rw [← hoth_eq, ← hoth] at hsl
    rcases hsl with h | h
    · exact hne_oth h.symm
    · exact hne_not h.symm

public theorem otherWlp_set_srch {F_cur : List (List Nat)} {cv al : Nat}
    {ar wvec wstk : List (BitVec 32)} {not_lit cref : Nat} {nsrch : BitVec 32}
    (ha : ArenaClausesInv F_cur cv al ar) (href : cref ∈ arenaClauseRefs ar al)
    (hrefs_eq : arenaClauseRefs (ar.set (cref + 1) nsrch) al = arenaClauseRefs ar al)
    (hwlp : ∀ l < 2 * cv, l ≠ not_lit →
      arenaWatchLargePairsOk (arenaClauseRefs ar al) ar 0#64 cv l
        (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) :
    let ar' := ar.set (cref + 1) nsrch
    ∀ l < 2 * cv, l ≠ not_lit →
      arenaWatchLargePairsOk (arenaClauseRefs ar' al) ar' 0#64 cv l
        (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := by
  intro ar' l hl hne
  refine arenaWatchLargePairsOk_update_ar (hwlp l hl hne) (fun _ h => hrefs_eq ▸ h) fun pr hpr => ?_
  have hslots := arena_set_srch_slots ha href nsrch pr.2.toNat ((hwlp l hl hne).2 pr hpr).2.1
  exact ⟨hslots.1, by rw [hslots.2.1], by rw [hslots.2.2]⟩

public theorem otherWlp_swap_watched {al cv : Nat} {ar ar' wvec wstk : List (BitVec 32)}
    {not_lit cref other : BitVec 32}
    (hrefs_eq : arenaClauseRefs ar' al = arenaClauseRefs ar al)
    (hl0 : ar[cref.toNat + 3]? = some not_lit ∧ ar[cref.toNat + 4]? = some other ∨
      ar[cref.toNat + 4]? = some not_lit ∧ ar[cref.toNat + 3]? = some other)
    (hng : arenaClauseGarb ar cref.toNat = false)
    (hself3 : ar'[cref.toNat + 3]?.getD 0#32 = other)
    (hother_slots : ∀ r ∈ arenaClauseRefs ar al, r ≠ cref.toNat →
      ar'[r]? = ar[r]? ∧ ar'[r + 3]? = ar[r + 3]? ∧ ar'[r + 4]? = ar[r + 4]?)
    (hwlp : ∀ l < 2 * cv, l ≠ not_lit.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs ar al) ar 0#64 cv l
        (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l))) :
    ∀ l < 2 * cv, l ≠ not_lit.toNat →
      arenaWatchLargePairsOk (arenaClauseRefs ar' al) ar' 0#64 cv l
        (arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l)) := by
  intro l hl hne
  have h0 := hwlp l hl hne
  refine ⟨h0.1, fun pr hpr => ?_⟩
  obtain ⟨hw0, hpr_ref, hpr_slot⟩ := h0.2 pr hpr
  refine ⟨hw0, hrefs_eq ▸ hpr_ref, fun hoom hng' => ?_⟩
  by_cases hcr : pr.2.toNat = cref.toNat
  · by_cases hloth : l = other.toNat
    · rw [hcr, hself3, hloth]; exact Or.inl rfl
    · have hng0 : (ar[pr.2.toNat]?.getD 0#32 &&& 524288#32 != 0#32) = false := by
        rw [hcr]; exact hng
      have hs := hpr_slot hoom hng0
      rw [hcr] at hs
      rcases hl0 with ⟨h3, h4⟩ | ⟨h4, h3⟩
      · rw [h3, h4, Option.getD_some, Option.getD_some] at hs
        rcases hs with h | h
        · exact absurd h.symm hne
        · exact absurd h.symm hloth
      · rw [h3, h4, Option.getD_some, Option.getD_some] at hs
        rcases hs with h | h
        · exact absurd h.symm hloth
        · exact absurd h.symm hne
  · have hhar := hother_slots pr.2.toNat hpr_ref hcr
    have hng0 : (ar[pr.2.toNat]?.getD 0#32 &&& 524288#32 != 0#32) = false := by
      rwa [← hhar.1]
    have hs := hpr_slot hoom hng0
    rw [hhar.2.1, hhar.2.2]; exact hs

public theorem propInnerInv_set_srch {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hSlice hMem h : FullHdr}
    {vs0 vs : ArrVals} {notLit32 w0 cref : BitVec 32} {off end_v : Nat}
    {st : PropInnerState} {ri tk2 : BitVec 64}
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st)
    (hp_lt2 : st.p.toNat + 2 ≤ end_v) (hp0 : vs.watch_stk[st.p.toNat]? = some w0)
    (hp1 : vs.watch_stk[st.p.toNat + 1]? = some cref) (hfl : (w0 &&& pwBinFlag) = 0#32)
    (hri_ge : 2 ≤ ri.toNat) (hri_lt : ri.toNat < arenaClauseSize vs.arena cref.toNat)
    (hcref_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcref_ng : arenaClauseGarb vs.arena cref.toNat = false) :
    let nsrch : BitVec 32 := ri.truncate 32
    let vs' := vs.set .arena (vs.arena.set (cref.toNat + 1) nsrch)
    let st' := { st with p := st.p + 2#64, ticks := tk2 }
    PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs' st' ∧
    cref.toNat ∈ arenaClauseRefs vs'.arena h.arena_len.toNat ∧
    arenaClauseGarb vs'.arena cref.toNat = false ∧
    cref.toNat ∉ (arenaWatchLargePairs vs'.watch_stk off (st'.q.toNat - off)).map (·.2.toNat) ∧
    cref.toNat ∉ (arenaWatchLargePairs vs'.watch_stk st'.p.toNat
      (end_v - st'.p.toNat)).map (·.2.toNat) ∧
    (∀ j < st'.di.toNat / 3, (vs'.delayed[3 * j + 2]?.getD 0#32).toNat ≠ cref.toNat) := by
  intro nsrch vs' st'
  have hend_wlen := SplitWatchesInv.end_le_wlen inv.split_w inv.not_lt
  have hwcap_32 := propSearchHdrBounds_wcap_lt32 inv.bounds
  have hp2 : (st.p + 2#64).toNat = st.p.toNat + 2 := bv64_add2_toNat (by omega)
  have har_len : vs.arena.length = h.arena_cap.toNat := inv.lens .arena (by decide)
  have hal_len : h.arena_len.toNat ≤ vs.arena.length := by
    rw [har_len]; exact inv.bounds.dense.arena_len_le
  have hri32_eq : nsrch.toNat = ri.toNat := by
    have hwf := inv.nw.arena.refs_wf cref.toNat hcref_ref
    have hwf_sz : 3 ≤ arenaClauseSize vs.arena cref.toNat := hwf.2.1
    have hwf_bd : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ h.arena_len.toNat :=
      Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
    have hac_lt : h.arena_cap.toNat < 2 * dimacsBound := inv.bounds.dense.arena_cap_lt
    unfold dimacsBound at hac_lt
    dsimp only [nsrch, BitVec.truncate]; rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have ⟨ha', hperm', hsrch', hnd', hrefs_eq, hrest'⟩ :=
    arena_set_srch_preserves inv.nw.arena inv.srch_ok inv.nd hcref_ref hcref_ng
      ⟨hri32_eq ▸ hri_ge, hri32_eq ▸ hri_lt⟩ hal_len
  have hhref_sub : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs vs'.arena h.arena_len.toNat := fun _ hr => hrefs_eq ▸ hr
  have hrem := inv.split_w.rem_slice
  generalize hk_rem : end_v - st.p.toNat = k_rem at hrem
  cases hrem with
  | empty => omega
  | @bin _ r bw hp0_s hhi =>
    exact False.elim (hhi (by rw [← Option.some.inj (hp0.symm.trans hp0_s)]; exact hfl))
  | @large _ r lw lcr hp0_s hp1_s hlo _ _ hrem_tail =>
    have hsw_adv := SplitWatchesInv.advance_rem (p' := st.p.toNat + 2) inv.split_w
      (by omega) (by omega) (by rw [show end_v - (st.p.toNat + 2) = r by omega]; exact hrem_tail)
    have hsw_ar := splitWatchesInv_congr_refs hhref_sub (hp2 ▸ hsw_adv)
    have hrem_step : arenaWatchLargePairs vs.watch_stk st.p.toNat (end_v - st.p.toNat) =
        (w0, cref) :: arenaWatchLargePairs vs.watch_stk (st.p.toNat + 2)
          (end_v - (st.p.toNat + 2)) := by
      rw [show end_v - st.p.toNat = (end_v - (st.p.toNat + 2)) + 1 + 1 by omega,
        arenaWatchLargePairs_succ]
      simp [hp0, hp1, show (w0 &&& 0x80000000#32) = 0#32 from hfl]
    have hnd_pairs : ((arenaWatchLargePairs vs.watch_stk off (st.q.toNat - off) ++
        (w0, cref) :: arenaWatchLargePairs vs.watch_stk (st.p.toNat + 2)
          (end_v - (st.p.toNat + 2))).map (·.2.toNat)).Nodup := by
      have := inv.split_pairs.1; rwa [hrem_step] at this
    have hcr_not_pref : cref.toNat ∉
        (arenaWatchLargePairs vs'.watch_stk off (st'.q.toNat - off)).map (·.2.toNat) := by
      rw [List.map_append] at hnd_pairs
      have hdis := (List.nodup_append.mp hnd_pairs).2.2
      exact fun hm => hdis cref.toNat hm cref.toNat (by simp) rfl
    have hcr_not_rem : cref.toNat ∉
        (arenaWatchLargePairs vs'.watch_stk st'.p.toNat (end_v - st'.p.toNat)).map (·.2.toNat) := by
      rw [List.map_append] at hnd_pairs
      have hnr := (List.nodup_append.mp hnd_pairs).2.1
      rw [List.map_cons, List.nodup_cons] at hnr
      dsimp only [vs', st']; rw [hp2]; exact hnr.1
    have hsp_skip := splitLargePairsOk_step_large_skip inv.split_pairs (by omega) hp0 hp1 hfl
    have hsp_ar : SplitLargePairsOk h.cur_vars.toNat h.arena_len.toNat 0#64 vs'.arena vs'.watch_stk
        notLit32.toNat off st'.q.toNat st'.p.toNat end_v := by
      rw [show st'.p.toNat = st.p.toNat + 2 by exact hp2]
      refine splitLargePairsOk_update_ar hsp_skip hhref_sub fun pr hpr => ?_
      have hmem_pr := (hsp_skip.2 pr hpr).2.1
      have hslots : vs'.arena[pr.snd.toNat]? = vs.arena[pr.snd.toNat]? ∧
          vs'.arena[pr.snd.toNat + 3]? = vs.arena[pr.snd.toNat + 3]? ∧
          vs'.arena[pr.snd.toNat + 4]? = vs.arena[pr.snd.toNat + 4]? :=
        arena_set_srch_slots inv.nw.arena hcref_ref nsrch pr.2.toNat hmem_pr
      exact ⟨hslots.1, by rw [hslots.2.1], by rw [hslots.2.2]⟩
    have hwlp' := otherWlp_set_srch inv.nw.arena hcref_ref hrefs_eq inv.other_wlp
    have hdel' : DelayedWatchesOk h.cur_vars.toNat h.arena_len.toNat vs'.arena vs'.delayed
        (st'.di.toNat / 3) notLit32.toNat := delayedWatchesOk_congr_ar inv.del_ok hhref_sub
    have hdp' : DelayedWatchesPairsOk h.cur_vars.toNat h.arena_len.toNat vs'.arena vs'.watch_vec
        vs'.watch_stk vs'.delayed 0 (st'.di.toNat / 3) notLit32.toNat :=
      delayedWatchesPairsOk_congr_ar inv.del_pairs fun j _ hj =>
        arena_set_srch_slots inv.nw.arena hcref_ref nsrch _ (inv.del_ok j hj).2.2.2.2
    have hnw_ar : CoreWitnessInv F0 F_cur (emptyWatchHdr h) (emptyWatchArrs h vs') := by
      have heq : emptyWatchArrs h vs' = (emptyWatchArrs h vs).set .arena vs'.arena := by
        cases vs; rfl
      rw [heq]
      refine coreWitnessInv_arena_congr inv.nw ha' ?_ hsrch' fun i hi hrsn_ne hzero => ?_
      · have hdm : (h.set_wlen 0#64).dense_mode = 0#64 := inv.hdr_sync.2.2.2.2.2.2.2.1
        have hnw_w := inv.nw.watches
        dsimp only [ModeWatchesInv, emptyWatchHdr, emptyWatchArrs] at hnw_w ⊢
        rw [hdm] at hnw_w ⊢
        simp only [↓reduceIte] at hnw_w ⊢
        exact ⟨hnw_w.layout, fun l hl => watchSliceOk_congr_refs hhref_sub (hnw_w.slices l hl)⟩
      · have h0 := inv.nw.reason_inv i hi hrsn_ne
        split at h0
        · contradiction
        · have hperm_i := hperm'.2 _ h0.1
          exact ⟨hrefs_eq ▸ h0.1, hperm_i.2.1.trans h0.2.1, hperm_i.2.2⟩
    have hdel_nr' : ∀ j < st'.di.toNat / 3,
        (vs'.delayed[3 * j + 2]?.getD 0#32).toNat ∉
          (arenaWatchLargePairs vs'.watch_stk st'.p.toNat (end_v - st'.p.toNat)).map (·.2.toNat) :=
      fun j hj hm => by
        rw [hp2] at hm
        have h0 := inv.del_not_rem j hj
        rw [hrem_step] at h0
        exact h0 (List.mem_cons_of_mem _ hm)
    have hdel_ne_cr : ∀ j < st'.di.toNat / 3,
        (vs'.delayed[3 * j + 2]?.getD 0#32).toNat ≠ cref.toNat := fun j hj heq => by
      dsimp only [vs', ArrVals.set] at heq
      have h0 := inv.del_not_rem j hj
      rw [hrem_step, heq] at h0
      exact h0 (List.mem_cons_self ..)
    refine ⟨{
      ctx_valid := inv.ctx_valid
      cfg_mem := inv.cfg_mem
      mem_sync := inv.mem_sync
      cfg_eq := inv.cfg_eq
      hdr_sync := inv.hdr_sync
      hdr_pres := inv.hdr_pres
      mem_pres := inv.mem_pres
      mem_tp := inv.mem_tp
      bounds := inv.bounds
      lens :=
        have har_len' : (vs.arena.set (cref.toNat + 1) nsrch).length = h.arena_cap.toNat := by
          simp [List.length_set]; exact inv.lens .arena (by decide)
        propArrLensOk_set inv.lens (a := .arena) (xs := vs.arena.set (cref.toNat + 1) nsrch)
          (by dsimp only [expectedArrLen]; exact har_len')
      unowned := fun a ha => by
        have hu := inv.unowned a ha
        cases a <;> first | exact False.elim (ha (by decide)) | exact hu
      nw := hnw_ar
      nd := hnd'
      srch_ok := hsrch'
      perm_eq := arenaPermEq_trans inv.perm_eq hperm'
      trail_ext := ⟨inv.trail_ext.trail_end_ge, inv.trail_ext.trail_pres,
        inv.trail_ext.values_pres, inv.trail_ext.level_pres, inv.trail_ext.trail_pos_pres⟩
      rsns_pres := inv.rsns_pres
      vals_lvl_pres := inv.vals_lvl_pres
      no_large := fun hnol =>
        False.elim (innerNoLarge_large_absurd (inv.no_large hnol) hp_lt2 hp0 hfl)
      split_w := hsw_ar
      split_pairs := hsp_ar
      other_wlp := hwlp'
      del_ok := hdel'
      del_pairs := hdp'
      del_zero := inv.del_zero
      not_lt := inv.not_lt
      not_false := inv.not_false
      not_lvl_ok := inv.not_lvl_ok
      not_on_trail := inv.not_on_trail
      unfl_eq := inv.unfl_eq
      unass_eq := inv.unass_eq
      del_mul3 := inv.del_mul3
      del_bound := inv.del_bound
      del_not_rem := hdel_nr'
    }, hrefs_eq ▸ hcref_ref, hperm'.2 cref.toNat hcref_ref |>.2.1 ▸ hcref_ng,
      hcr_not_pref, hcr_not_rem, hdel_ne_cr⟩

public theorem propInnerInv_repl_del {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hSlice hMem h : FullHdr}
    {vs0 vs : ArrVals} {notLit32 other repl cref : BitVec 32} {off end_v ri : Nat}
    {st : PropInnerState}
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st)
    (hdi_lt : st.di.toNat < ctx.dlim.toNat)
    (hcref_31 : cref.toNat < 0x80000000)
    (hcref_ref : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcref_ng : arenaClauseGarb vs.arena cref.toNat = false)
    (hri : 2 ≤ ri ∧ ri < arenaClauseSize vs.arena cref.toNat)
    (hrep : vs.arena[cref.toNat + 3 + ri]? = some repl)
    (hl01 : (vs.arena[cref.toNat + 3]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 4]?.getD 0#32 = other) ∨
      (vs.arena[cref.toNat + 4]?.getD 0#32 = notLit32 ∧
        vs.arena[cref.toNat + 3]?.getD 0#32 = other))
    (hrep_lt : repl.toNat < 2 * h.cur_vars.toNat)
    (hrep_ne : repl.toNat ≠ notLit32.toNat)
    (hoth_lt : other.toNat < 2 * h.cur_vars.toNat) (hoth_f : (other &&& pwBinFlag) = 0#32)
    (hcr_not_pref : cref.toNat ∉
      (arenaWatchLargePairs vs.watch_stk off (st.q.toNat - off)).map (·.2.toNat))
    (hcr_not_rem : cref.toNat ∉
      (arenaWatchLargePairs vs.watch_stk st.p.toNat (end_v - st.p.toNat)).map (·.2.toNat))
    (hcr_not_del : ∀ j < st.di.toNat / 3,
      (vs.delayed[3 * j + 2]?.getD 0#32).toNat ≠ cref.toNat)
    (hnol_abs : PropNoLarge hSlice vs0 → False) :
    let ar' := ((vs.arena.set (cref.toNat + 3) other).set (cref.toNat + 4) repl).set
      (cref.toNat + 3 + ri) notLit32
    let del' := ((vs.delayed.set st.di.toNat repl).set (st.di.toNat + 1) other).set
      (st.di.toNat + 2) cref
    let vs' := (vs.set .arena ar').set .delayed del'
    let st' := { st with di := st.di + 3#64 }
    PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs' st' ∧
    st.di.toNat + 2 < vs.delayed.length ∧ (st.di + 3#64).toNat = st.di.toNat + 3 := by
  intro ar' del' vs' st'
  have hdel_len : vs.delayed.length = 3 * h.delayed_cap.toNat := inv.lens .delayed (by decide)
  have hdlim_eq : ctx.dlim = h.delayed_cap * 3#64 := inv.ctx_valid.2.2.2.2.2.2.2.2.2.2.1
  have hdcap_lt := inv.bounds.delayed_cap_lt
  have hdlim_n : ctx.dlim.toNat = 3 * h.delayed_cap.toNat := by
    rw [hdlim_eq]; unfold dimacsBound at hdcap_lt
    simp only [BitVec.toNat_mul, show (3#64 : BitVec 64).toNat = 3 from rfl]
    omega
  have hmul3 := inv.del_mul3
  have hdlen_pos : 0 < h.delayed_cap.toNat := by omega
  have hdi_sub : 3 * (st.di.toNat / 3) = st.di.toNat := by omega
  have hdi_bnd2 : st.di.toNat + 2 < vs.delayed.length := by omega
  have hdi3 : (st.di + 3#64).toNat = st.di.toNat + 3 := by
    unfold dimacsBound at hdcap_lt
    rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have har_len : vs.arena.length = h.arena_cap.toNat := inv.lens .arena (by decide)
  have hal_len : h.arena_len.toNat ≤ vs.arena.length := by
    rw [har_len]; exact inv.bounds.dense.arena_len_le
  have hwf := inv.nw.arena.refs_wf cref.toNat hcref_ref
  have hwf_sz : 3 ≤ arenaClauseSize vs.arena cref.toNat := hwf.2.1
  have hwf_bd : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ h.arena_len.toNat :=
    Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
  have hfit : cref.toNat + 3 + arenaClauseSize vs.arena cref.toNat ≤ vs.arena.length := by omega
  have hl0_some : vs.arena[cref.toNat + 3]? = some (vs.arena[cref.toNat + 3]?.getD 0#32) := by
    simp [List.getElem?_eq_getElem (by omega : cref.toNat + 3 < vs.arena.length)]
  have hl1_some : vs.arena[cref.toNat + 4]? = some (vs.arena[cref.toNat + 4]?.getD 0#32) := by
    simp [List.getElem?_eq_getElem (by omega : cref.toNat + 4 < vs.arena.length)]
  have hl01_some : (vs.arena[cref.toNat + 3]? = some notLit32 ∧
        vs.arena[cref.toNat + 4]? = some other) ∨
      (vs.arena[cref.toNat + 4]? = some notLit32 ∧
        vs.arena[cref.toNat + 3]? = some other) := by
    rcases hl01 with ⟨h3, h4⟩ | ⟨h4, h3⟩
    · left; exact ⟨h3 ▸ hl0_some, h4 ▸ hl1_some⟩
    · right; exact ⟨h4 ▸ hl1_some, h3 ▸ hl0_some⟩
  have ⟨hne_l0, hne_l1⟩ := nodup_repl_ne (inv.nd cref.toNat hcref_ref hcref_ng) hwf_sz hfit
    hri.1 hri.2 hl0_some hl1_some hrep
  have hrep_ne_oth : repl.toNat ≠ other.toNat := by
    rcases hl01 with ⟨_, h4⟩ | ⟨_, h3⟩
    · rwa [← h4]
    · rwa [← h3]
  have ⟨ha', hperm', hsrch', hnd', hrefs_eq, hself3, hself4, hother_slots, hdisj⟩ :=
    arena_swap_watched_preserves (repl := repl) inv.nw.arena inv.srch_ok inv.nd hcref_ref hri
      (by dsimp only [emptyWatchArrs, ArrVals.set, ArrVals.get]; rw [hrep]; rfl) hl01 hal_len
  have hhref_sub : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs ar' h.arena_len.toNat := fun _ hr => hrefs_eq ▸ hr
  have hsw' := splitWatchesInv_congr_refs hhref_sub inv.split_w
  have hsp' : SplitLargePairsOk h.cur_vars.toNat h.arena_len.toNat 0#64 ar' vs.watch_stk
      notLit32.toNat off st.q.toNat st.p.toNat end_v :=
    splitLargePairsOk_update_ar inv.split_pairs hhref_sub fun pr hpr => by
      have hcr_ne : pr.2.toNat ≠ cref.toNat := fun heq => by
        rcases List.mem_append.mp hpr with hm | hm
        · exact hcr_not_pref (List.mem_map.mpr ⟨pr, hm, heq⟩)
        · exact hcr_not_rem (List.mem_map.mpr ⟨pr, hm, heq⟩)
      have hpr_ref := (inv.split_pairs.2 pr hpr).2.1
      have hslots := hother_slots pr.2.toNat hpr_ref hcr_ne
      dsimp only [emptyWatchArrs, ArrVals.set, ArrVals.get] at hslots
      exact ⟨by dsimp only [ar']; exact hslots.1,
        by dsimp only [ar']; rw [hslots.2.1],
        by dsimp only [ar']; rw [hslots.2.2]⟩
  have hwlp' := otherWlp_swap_watched hrefs_eq hl01_some hcref_ng hself3 hother_slots inv.other_wlp
  have hcr_not_wlp : cref.toNat ∉ (arenaWatchLargePairs vs.watch_stk
      (watchOff vs.watch_vec repl.toNat) (watchSize vs.watch_vec repl.toNat)).map (·.2.toNat) :=
    otherWlp_skip_cref_not_mem (inv.other_wlp repl.toNat hrep_lt hrep_ne) hcref_ng hl0_some hl1_some
      (Or.imp (fun h => h.1) (fun h => h.1) hl01)
      (by
        rcases hl01_some with ⟨h3, h4⟩ | ⟨h4, h3⟩
        · have e3 := Option.some.inj (hl0_some.symm.trans h3)
          have e4 := Option.some.inj (hl1_some.symm.trans h4)
          rw [e3, e4]
          apply BitVec.eq_of_getLsbD_eq; intro i; simp [BitVec.getLsbD_xor, Bool.xor_comm]
        · have e3 := Option.some.inj (hl0_some.symm.trans h3)
          have e4 := Option.some.inj (hl1_some.symm.trans h4)
          rw [e3, e4]
          apply BitVec.eq_of_getLsbD_eq; intro i; simp [BitVec.getLsbD_xor])
      hrep_ne hrep_ne_oth
  have hdel_ar : DelayedWatchesOk h.cur_vars.toNat h.arena_len.toNat ar' vs.delayed
      (st.di.toNat / 3) notLit32.toNat := delayedWatchesOk_congr_ar inv.del_ok hhref_sub
  have hdel' : DelayedWatchesOk h.cur_vars.toNat h.arena_len.toNat ar' del'
      (st'.di.toNat / 3) notLit32.toNat := by
    have hdiv : st'.di.toNat / 3 = st.di.toNat / 3 + 1 := by
      change (st.di + 3#64).toNat / 3 = _; omega
    rw [hdiv]
    have hdp_raw := delayedWatchesOk_push hdel_ar (by omega) hrep_lt hrep_ne hoth_f hcref_31
      (hrefs_eq ▸ hcref_ref)
    simpa only [hdi_sub] using hdp_raw
  have hdp_ar : DelayedWatchesPairsOk h.cur_vars.toNat h.arena_len.toNat ar' vs.watch_vec
      vs.watch_stk vs.delayed 0 (st.di.toNat / 3) notLit32.toNat :=
    delayedWatchesPairsOk_congr_ar inv.del_pairs fun j _ hj =>
      hother_slots _ (inv.del_ok j hj).2.2.2.2 (hcr_not_del j hj)
  have hdp' : DelayedWatchesPairsOk h.cur_vars.toNat h.arena_len.toNat ar' vs.watch_vec
      vs.watch_stk del' 0 (st'.di.toNat / 3) notLit32.toNat := by
    have hdiv : st'.di.toNat / 3 = st.di.toNat / 3 + 1 := by
      change (st.di + 3#64).toNat / 3 = _; omega
    rw [hdiv]
    have hdp_raw := delayedWatchesPairsOk_push hdp_ar (by omega) hoth_lt hrep_ne hcr_not_del
      hcr_not_wlp (fun _ => Or.inr (by
        dsimp only [ar']
        dsimp only [emptyWatchArrs, ArrVals.set, ArrVals.get] at hself4
        rw [hself4]))
    simpa only [hdi_sub] using hdp_raw
  have hnw_ar0 :
      CoreWitnessInv F0 F_cur (emptyWatchHdr h) ((emptyWatchArrs h vs).set .arena ar') := by
    refine coreWitnessInv_arena_congr inv.nw ha' ?_ hsrch' fun i hi hrsn_ne hzero => ?_
    · have hdm : (h.set_wlen 0#64).dense_mode = 0#64 := inv.hdr_sync.2.2.2.2.2.2.2.1
      have hnw_w := inv.nw.watches
      dsimp only [ModeWatchesInv, emptyWatchHdr, emptyWatchArrs] at hnw_w ⊢
      rw [hdm] at hnw_w ⊢
      simp only [↓reduceIte] at hnw_w ⊢
      exact ⟨hnw_w.layout, fun l hl => watchSliceOk_congr_refs hhref_sub (hnw_w.slices l hl)⟩
    · have h0 := inv.nw.reason_inv i hi hrsn_ne
      split at h0
      · contradiction
      · have hd := hdisj _ h0.1
        exact ⟨hrefs_eq ▸ h0.1, hd.1.trans h0.2.1, hd.2⟩
  have hnw_ar : CoreWitnessInv F0 F_cur (emptyWatchHdr h) (emptyWatchArrs h vs') := by
    have heq : emptyWatchArrs h vs' = ((emptyWatchArrs h vs).set .arena ar').set .delayed del' := by
      cases vs; rfl
    rw [heq]
    exact ⟨hnw_ar0.ext_sound, hnw_ar0.inconsistent_sound, hnw_ar0.arena, hnw_ar0.watches,
      hnw_ar0.cur_level_le, hnw_ar0.trail_lits_lt, hnw_ar0.trail_vars_nodup, hnw_ar0.vals_domain,
      hnw_ar0.vals_neg_iff, hnw_ar0.trail_vals_true, hnw_ar0.vals_pos_on_trail,
      hnw_ar0.vals_lvl_le, hnw_ar0.dec_earliest,
      hnw_ar0.levels_inhabited, hnw_ar0.vals_level0_sound, hnw_ar0.trail_pos_inv,
      hnw_ar0.vals_level0_rsn_none, hnw_ar0.frame_trail_lt, hnw_ar0.frame_trail_mono,
      hnw_ar0.frame_trail_before_lt, hnw_ar0.reason_inv, hnw_ar0.reason_lit_mem, hnw_ar0.srch_ok⟩
  have hdel_nr' : ∀ j < st'.di.toNat / 3,
      (vs'.delayed[3 * j + 2]?.getD 0#32).toNat ∉
        (arenaWatchLargePairs vs'.watch_stk st'.p.toNat (end_v - st'.p.toNat)).map (·.2.toNat) :=
    fun j hj hm => by
      have hdiv : st'.di.toNat / 3 = st.di.toNat / 3 + 1 := by
        change (st.di + 3#64).toNat / 3 = _; omega
      rw [hdiv] at hj
      dsimp only [vs', st', ArrVals.set, ArrVals.get] at hm
      by_cases hjd : j = st.di.toNat / 3
      · subst hjd
        have hg : del'[3 * (st.di.toNat / 3) + 2]? = some cref := by
          dsimp only [del']
          rw [show 3 * (st.di.toNat / 3) = st.di.toNat from hdi_sub]
          exact List.getElem?_set_self (by simp [List.length_set]; omega)
        rw [hg, Option.getD_some] at hm
        exact hcr_not_rem hm
      · have hne0 : 3 * j + 2 ≠ st.di.toNat := by omega
        have hne1 : 3 * j + 2 ≠ st.di.toNat + 1 := by omega
        have hne2 : 3 * j + 2 ≠ st.di.toNat + 2 := by omega
        have hg : del'[3 * j + 2]? = vs.delayed[3 * j + 2]? := by
          dsimp only [del']
          rw [List.getElem?_set_ne hne2.symm, List.getElem?_set_ne hne1.symm,
            List.getElem?_set_ne hne0.symm]
        rw [hg] at hm
        exact inv.del_not_rem j (by omega) hm
  have hdz' : hSlice.delayed_cap = 0#64 → vs'.delayed = vs0.delayed := fun hc0 => by
    have hceq : h.delayed_cap = hSlice.delayed_cap := congrArg (·.delayed_cap) inv.cfg_eq
    have hc1 : h.delayed_cap = 0#64 := hceq.trans hc0
    have hz : h.delayed_cap.toNat = 0 := by rw [hc1]; decide
    omega
  have har_len' : ar'.length = h.arena_cap.toNat := by
    simp [ar', List.length_set]; exact inv.lens .arena (by decide)
  have hdel_len' : del'.length = 3 * h.delayed_cap.toNat := by
    simp [del', List.length_set]; exact hdel_len
  have hlen1 := propArrLensOk_set inv.lens (a := .arena) (xs := ar')
    (by dsimp only [expectedArrLen]; exact har_len')
  have hlen2 := propArrLensOk_set hlen1 (a := .delayed) (xs := del')
    (by dsimp only [expectedArrLen]; exact hdel_len')
  refine ⟨{
    ctx_valid := inv.ctx_valid
    cfg_mem := inv.cfg_mem
    mem_sync := inv.mem_sync
    cfg_eq := inv.cfg_eq
    hdr_sync := inv.hdr_sync
    hdr_pres := inv.hdr_pres
    mem_pres := inv.mem_pres
    mem_tp := inv.mem_tp
    bounds := inv.bounds
    lens := hlen2
    unowned := fun a ha => by
      have hu := inv.unowned a ha
      cases a <;> first | exact False.elim (ha (by decide)) | exact hu
    nw := hnw_ar
    nd := hnd'
    srch_ok := hsrch'
    perm_eq := arenaPermEq_trans inv.perm_eq hperm'
    trail_ext := ⟨inv.trail_ext.trail_end_ge, inv.trail_ext.trail_pres,
      inv.trail_ext.values_pres, inv.trail_ext.level_pres, inv.trail_ext.trail_pos_pres⟩
    rsns_pres := inv.rsns_pres
    vals_lvl_pres := inv.vals_lvl_pres
    no_large := fun hnol => False.elim (hnol_abs hnol)
    split_w := hsw'
    split_pairs := hsp'
    other_wlp := hwlp'
    del_ok := hdel'
    del_pairs := hdp'
    del_zero := hdz'
    not_lt := inv.not_lt
    not_false := inv.not_false
    not_lvl_ok := inv.not_lvl_ok
    not_on_trail := inv.not_on_trail
    unfl_eq := inv.unfl_eq
    unass_eq := inv.unass_eq
    del_mul3 := by change (st.di + 3#64).toNat % 3 = 0; omega
    del_bound := by dsimp only [vs', st', ArrVals.set, ArrVals.get]; rw [hdel_len']; omega
    del_not_rem := hdel_nr'
  }, hdi_bnd2, hdi3⟩

public theorem propInnerInv_write_large_skip {mode : PropSearchMode} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {ctx : PropStaticCtx} {hSlice hMem h : FullHdr}
    {vs0 vs : ArrVals} {notLit32 w0 cref : BitVec 32} {off end_v : Nat}
    {st : PropInnerState} {tk' : BitVec 64}
    (inv : PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs st)
    (hp_lt2 : st.p.toNat + 2 ≤ end_v) (hp0 : vs.watch_stk[st.p.toNat]? = some w0)
    (hp1 : vs.watch_stk[st.p.toNat + 1]? = some cref) (hfl : (w0 &&& pwBinFlag) = 0#32) :
    let ws' := (vs.watch_stk.set st.q.toNat w0).set (st.q.toNat + 1) cref
    let vs' := vs.set .watch_stk ws'
    let st' := { st with p := st.p + 2#64, q := st.q + 2#64, ticks := tk' }
    PropInnerInv mode F0 F_cur ctx hSlice vs0 hMem notLit32 off end_v h vs' st' ∧
    st.q.toNat + 1 < vs.watch_stk.length ∧
    (st.p + 2#64).toNat = st.p.toNat + 2 ∧ (st.q + 2#64).toNat = st.q.toNat + 2 ∧
    cref.toNat < 0x80000000 ∧ cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
    w0.toNat < 2 * h.cur_vars.toNat := by
  intro ws' vs' st'
  have hend_wlen := SplitWatchesInv.end_le_wlen inv.split_w inv.not_lt
  have hwstk_len : vs.watch_stk.length = h.wcap.toNat := inv.lens .watch_stk (by decide)
  have hwlen_le := inv.bounds.dense.wlen_le
  have hwcap_32 := propSearchHdrBounds_wcap_lt32 inv.bounds
  have hqp := inv.split_w.q_le_p
  have hp2 : (st.p + 2#64).toNat = st.p.toNat + 2 := bv64_add2_toNat (by omega)
  have hq2 : (st.q + 2#64).toNat = st.q.toNat + 2 := bv64_add2_toNat (by omega)
  have hq1_lt : st.q.toNat + 1 < vs.watch_stk.length := by omega
  have hrem := inv.split_w.rem_slice
  generalize hk_rem : end_v - st.p.toNat = k_rem at hrem
  cases hrem with
  | empty => omega
  | @bin _ r bw hp0_s hhi =>
    exact False.elim (hhi (by rw [← Option.some.inj (hp0.symm.trans hp0_s)]; exact hfl))
  | @large _ r lw lcr hp0_s hp1_s hlo hcr_31 hcr_ref hrem_tail =>
    have hlcr : lcr = cref := Option.some.inj (hp1_s.symm.trans hp1)
    rw [hlcr] at hcr_31 hcr_ref
    have hsw_adv := SplitWatchesInv.advance_rem (p' := st.p.toNat + 2) inv.split_w
      (by omega) (by omega) (by rw [show end_v - (st.p.toNat + 2) = r by omega]; exact hrem_tail)
    have hsw' := SplitWatchesInv.write_large hsw_adv inv.not_lt (by omega) hq1_lt hfl hcr_31 hcr_ref
    have hsp' := splitLargePairsOk_step_large_keep inv.split_w inv.split_pairs hqp hp_lt2 hq1_lt
      hp0 hp1 hfl
    have hrem_step : arenaWatchLargePairs vs.watch_stk st.p.toNat (end_v - st.p.toNat) =
        (w0, cref) :: arenaWatchLargePairs vs.watch_stk (st.p.toNat + 2)
          (end_v - (st.p.toNat + 2)) := by
      rw [show end_v - st.p.toNat = (end_v - (st.p.toNat + 2)) + 1 + 1 by omega,
        arenaWatchLargePairs_succ]
      simp [hp0, hp1, show (w0 &&& 0x80000000#32) = 0#32 from hfl]
    have hw0_lt : w0.toNat < 2 * h.cur_vars.toNat := by
      have h0 := inv.split_pairs
      dsimp only [SplitLargePairsOk] at h0
      rw [hrem_step] at h0
      exact (h0.2 (w0, cref) (List.mem_append_right _ (List.mem_cons_self ..))).1
    have hws_step1 := otherWlp_write_slice (w := w0) inv.split_w.layout inv.split_w.off_eq
      inv.split_w.sz_eq inv.not_lt inv.split_w.q_ge (by omega) inv.other_wlp
    have hlay1 : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec
        (vs.watch_stk.set st.q.toNat w0) :=
      { bounds := inv.split_w.layout.bounds
        pos_off := inv.split_w.layout.pos_off
        disjoint := inv.split_w.layout.disjoint
        no_sentinel := fun l hl idx hidx => by
          by_cases hq_idx : watchOff vs.watch_vec l + idx = st.q.toNat
          · rw [hq_idx, List.getElem?_set_self (by omega)]
            intro heq; have hs := Option.some.inj heq
            have hnz : (0xFFFFFFFF#32 &&& pwBinFlag) ≠ 0#32 := by decide
            exact hnz (hs ▸ hfl)
          · rw [List.getElem?_set_ne (Ne.symm hq_idx)]
            exact inv.split_w.layout.no_sentinel l hl idx hidx }
    have hwlp' := otherWlp_write_slice (q := st.q.toNat + 1) (w := cref) hlay1 inv.split_w.off_eq
      inv.split_w.sz_eq inv.not_lt (by have := inv.split_w.q_ge; omega) (by omega) hws_step1
    have hdp1 := delayedWatchesPairsOk_write_slice (w := w0) inv.split_w.layout inv.split_w.off_eq
      inv.split_w.sz_eq inv.not_lt inv.split_w.q_ge (by omega) inv.del_ok inv.del_pairs
    have hdp' := delayedWatchesPairsOk_write_slice (q := st.q.toNat + 1) (w := cref) hlay1
      inv.split_w.off_eq inv.split_w.sz_eq inv.not_lt (by have := inv.split_w.q_ge; omega)
      (by omega) inv.del_ok hdp1
    have hnw' : CoreWitnessInv F0 F_cur (emptyWatchHdr h) (emptyWatchArrs h vs') := by
      have heq : emptyWatchArrs h vs' = emptyWatchArrs h vs := by cases vs; rfl
      rw [heq]; exact inv.nw
    have hrem_cong : arenaWatchLargePairs ws' (st.p.toNat + 2) (end_v - (st.p.toNat + 2)) =
        arenaWatchLargePairs vs.watch_stk (st.p.toNat + 2) (end_v - (st.p.toNat + 2)) :=
      Watch.arenaWatchLargePairs_congr_slice fun idx _ => by
        dsimp only [ws']; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    have hdel_nr' : ∀ j < st'.di.toNat / 3,
        (vs'.delayed[3 * j + 2]?.getD 0#32).toNat ∉
          (arenaWatchLargePairs vs'.watch_stk st'.p.toNat (end_v - st'.p.toNat)).map (·.2.toNat) :=
      (fun j hj hm => by
        dsimp only [vs', st', ArrVals.set] at hm
        rw [hp2, hrem_cong] at hm
        have h0 := inv.del_not_rem j hj
        rw [hrem_step] at h0
        exact h0 (List.mem_cons_of_mem _ hm))
    have hlen' : ws'.length = h.wcap.toNat := by
      simp [ws', List.length_set]; exact hwstk_len
    exact ⟨{
      ctx_valid := inv.ctx_valid
      cfg_mem := inv.cfg_mem
      mem_sync := inv.mem_sync
      cfg_eq := inv.cfg_eq
      hdr_sync := inv.hdr_sync
      hdr_pres := inv.hdr_pres
      mem_pres := inv.mem_pres
      mem_tp := inv.mem_tp
      bounds := inv.bounds
      lens := fun a ha => by
        have hl := inv.lens a ha
        cases a <;> first | exact hl |
          (dsimp only [expectedArrLen, vs', ArrVals.set, ArrVals.get]; exact hlen')
      unowned := fun a ha => by
        have hu := inv.unowned a ha
        cases a <;> first | exact False.elim (ha (by decide)) | exact hu
      nw := hnw'
      nd := inv.nd
      srch_ok := inv.srch_ok
      perm_eq := inv.perm_eq
      trail_ext := ⟨inv.trail_ext.trail_end_ge, inv.trail_ext.trail_pres,
        inv.trail_ext.values_pres, inv.trail_ext.level_pres, inv.trail_ext.trail_pos_pres⟩
      rsns_pres := inv.rsns_pres
      vals_lvl_pres := inv.vals_lvl_pres
      no_large := fun hnol =>
        False.elim (innerNoLarge_large_absurd (inv.no_large hnol) hp_lt2 hp0 hfl)
      split_w := by dsimp only [vs', st']; rw [hp2, hq2]; exact hsw'
      split_pairs := by dsimp only [vs', st']; rw [hp2, hq2]; exact hsp'
      other_wlp := hwlp'
      del_ok := inv.del_ok
      del_pairs := hdp'
      del_zero := inv.del_zero
      not_lt := inv.not_lt
      not_false := inv.not_false
      not_lvl_ok := inv.not_lvl_ok
      not_on_trail := inv.not_on_trail
      unfl_eq := inv.unfl_eq
      unass_eq := inv.unass_eq
      del_mul3 := inv.del_mul3
      del_bound := inv.del_bound
      del_not_rem := hdel_nr'
    }, hq1_lt, hp2, hq2, hcr_31, hcr_ref, hw0_lt⟩

/-! ## 2. Separation-Logic Carve/Pack Helpers -/

public theorem arrSet_carve_ar_del {ctx : PropStaticCtx} {hMem h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (har : ctx.arenaPtr = h.arena) (hdel : ctx.delPtr = h.delayed)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) :
    (array (t := i32) ctx.arenaPtr vs.arena ⋆ array (t := i32) ctx.delPtr vs.delayed ⋆
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.arena, .delayed])) vs ⋆
        R)) m := by
  rw [ArrSet.carve [.arena, .delayed] (by decide) propSearchArrs_nodup (by decide)] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.ptr,
    ArrayFieldTag.elemTy, ArrVals.get] at hm
  rw [← har, ← hdel] at hm
  framecalc

public theorem pack_ar3_del3 {ctx : PropStaticCtx} {hMem h : FullHdr} (vs vs' : ArrVals)
    {R : Mem 64 → Prop} {m' : Mem 64} {pk_a3 pk_a2 pk_a1 pk_d3 pk_d2 pk_d1 : List (BitVec 32)}
    (har : ctx.arenaPtr = h.arena) (hdel : ctx.delPtr = h.delayed)
    (hpres : ∀ a, a ∉ [.arena, .delayed] → vs'.get a = vs.get a)
    {i0 i1 i2 d0 d1 d2 : Nat} {v0 v1 v2 u0 u1 u2 : BitVec 32}
    (ha3 : pk_a3 = pk_a2.set i2 v2) (ha2 : pk_a2 = pk_a1.set i1 v1)
    (ha1 : pk_a1 = vs.arena.set i0 v0)
    (hd3 : pk_d3 = pk_d2.set d2 u2) (hd2 : pk_d2 = pk_d1.set d1 u1)
    (hd1 : pk_d1 = vs.delayed.set d0 u0)
    (ha_eq : vs'.arena = ((vs.arena.set i0 v0).set i1 v1).set i2 v2)
    (hd_eq : vs'.delayed = ((vs.delayed.set d0 u0).set d1 u1).set d2 u2)
    (hm : (array (t := i32) ctx.arenaPtr pk_a3 ⋆ array (t := i32) ctx.delPtr pk_d3 ⋆
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.arena, .delayed])) vs ⋆
        R)) m') :
    (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs' ⋆ R) m' := by
  subst ha3 ha2 ha1 hd3 hd2 hd1
  rw [← ha_eq, ← hd_eq] at hm
  rw [ArrSet.carve [.arena, .delayed] (by decide) propSearchArrs_nodup (by decide)]
  have hrem := ArrSet.congr_vals (h := h) (as := propSearchArrs.filter (· ∉ [.arena, .delayed]))
    fun a ha => hpres a (of_decide_eq_true (List.mem_filter.mp ha).2)
  rw [hrem]
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.ptr,
    ArrayFieldTag.elemTy, ArrVals.get]
  rw [← har, ← hdel]
  framecalc

public theorem arrSet_carve_wstk {hMem h : FullHdr} {ctx : PropStaticCtx} {vs : ArrVals}
    {wstkPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hwstk : wstkPtr = h.watch_stk)
    (hm : (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs ⋆ R) m) :
    (array (t := i32) wstkPtr vs.watch_stk ⋆
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk])) vs ⋆ R)) m := by
  rw [ArrSet.carve [.watch_stk] (by decide) propSearchArrs_nodup (by decide)] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.ptr,
    ArrayFieldTag.elemTy, ArrVals.get] at hm
  rw [← hwstk] at hm
  framecalc

public theorem pack_wstk2_only {hMem h : FullHdr} {ctx : PropStaticCtx} (vs vs' : ArrVals)
    {wstkPtr : BitVec 64} {R : Mem 64 → Prop} {m' : Mem 64} {pk2 pk1 : List (BitVec 32)}
    (hwstk : wstkPtr = h.watch_stk)
    (hpres : ∀ a, a ∉ [.watch_stk] → vs'.get a = vs.get a)
    {q0 q1 : Nat} {w0 cref : BitVec 32}
    (hp2 : pk2 = pk1.set q1 cref) (hp1 : pk1 = vs.watch_stk.set q0 w0)
    (hws_eq : vs'.watch_stk = (vs.watch_stk.set q0 w0).set q1 cref)
    (hm : (array (t := i32) wstkPtr pk2 ⋆
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk])) vs ⋆ R)) m') :
    (Eq (hMem.At ctx.hp) ⋆ ArrSet h propSearchArrs vs' ⋆ R) m' := by
  subst hp2 hp1; rw [← hws_eq] at hm
  rw [ArrSet.carve [.watch_stk] (by decide) propSearchArrs_nodup (by decide)]
  have hrem := ArrSet.congr_vals (h := h) (as := propSearchArrs.filter (· ∉ [.watch_stk]))
    fun a ha => hpres a (of_decide_eq_true (List.mem_filter.mp ha).2)
  rw [hrem]
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.ptr,
    ArrayFieldTag.elemTy, ArrVals.get]
  rw [← hwstk]
  framecalc

public theorem pack_wstk2_arr {hMem h : FullHdr} {ctx : PropStaticCtx} (vs vs' : ArrVals)
    {wstkPtr : BitVec 64} {R : Mem 64 → Prop} {m' : Mem 64} {pk2 pk1 : List (BitVec 32)}
    (hwstk : wstkPtr = h.watch_stk)
    (hpres : ∀ a, a ∉ [.watch_stk] → vs'.get a = vs.get a)
    {q0 q1 : Nat} {w0 cref : BitVec 32}
    (hp2 : pk2 = pk1.set q1 cref) (hp1 : pk1 = vs.watch_stk.set q0 w0)
    (hws_eq : vs'.watch_stk = (vs.watch_stk.set q0 w0).set q1 cref)
    (hm : (array (t := i32) wstkPtr pk2 ⋆
      (Eq (hMem.At ctx.hp) ⋆ ArrSet h (propSearchArrs.filter (· ∉ [.watch_stk])) vs ⋆ R)) m') :
    (ArrSet h propSearchArrs vs' ⋆ (Eq (hMem.At ctx.hp) ⋆ R)) m' := by
  have hp := pack_wstk2_only vs vs' hwstk hpres hp2 hp1 hws_eq hm
  framecalc

public theorem arrSet_carve_ar_lvl {ctx : PropStaticCtx} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (har : ctx.arenaPtr = h.arena) (hlvl : ctx.lvlPtr = h.level)
    (hm : (ArrSet h propSearchArrs vs ⋆ R) m) :
    (array (t := i32) ctx.arenaPtr vs.arena ⋆ array (t := i32) ctx.lvlPtr vs.level ⋆
      (ArrSet h (propSearchArrs.filter (· ∉ [.arena, .level])) vs ⋆ R)) m := by
  rw [ArrSet.carve [.arena, .level] (by decide) propSearchArrs_nodup (by decide)] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.ptr,
    ArrayFieldTag.elemTy, ArrVals.get] at hm
  rw [← har, ← hlvl] at hm
  framecalc

public theorem arrSet_pack_ar_lvl {ctx : PropStaticCtx} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (har : ctx.arenaPtr = h.arena) (hlvl : ctx.lvlPtr = h.level)
    (hm : (array (t := i32) ctx.arenaPtr vs.arena ⋆ array (t := i32) ctx.lvlPtr vs.level ⋆
      (ArrSet h (propSearchArrs.filter (· ∉ [.arena, .level])) vs ⋆ R)) m) :
    (ArrSet h propSearchArrs vs ⋆ R) m := by
  rw [ArrSet.carve [.arena, .level] (by decide) propSearchArrs_nodup (by decide)]
  simp only [ArrSet.cons, ArrSet.nil, arrAtom_eq_array, ArrayFieldTag.ptr,
    ArrayFieldTag.elemTy, ArrVals.get]
  rw [← har, ← hlvl]
  framecalc

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
