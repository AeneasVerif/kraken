/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_tier_match
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_collect
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# WP Soundness Proof for `kissat_vivify_collect` (`Proofs.Vivify.kissat_vivify_collect`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify

/-! ## 1. Array Carving / Merging Helpers for `vivCollectArrs` -/

private theorem vivSimplifyArrs_sub_collect : vivSimplifyArrs ⊆ vivCollectArrs := by decide

private abbrev collectRestTr : List ArrayFieldTag :=
  vivCollectArrs.filter (· ∉ [ArrayFieldTag.tarjan_reach])

private abbrev collectRestAr : List ArrayFieldTag :=
  vivCollectArrs.filter (· ∉ [ArrayFieldTag.arena])

private abbrev collectRestRr : List ArrayFieldTag :=
  vivCollectArrs.filter (· ∉ [ArrayFieldTag.red_refs])

private abbrev collectRestArTr : List ArrayFieldTag :=
  vivCollectArrs.filter (· ∉ [ArrayFieldTag.arena, .tarjan_reach])

private abbrev collectRestArRr : List ArrayFieldTag :=
  vivCollectArrs.filter (· ∉ [ArrayFieldTag.arena, .red_refs])

private theorem collect_sub_tr (h : FullHdr) (vs : ArrVals) :
    ArrSet h [ArrayFieldTag.tarjan_reach] vs =
      array (t := i32) h.tarjan_reach vs.tarjan_reach := by
  simp only [ArrSet, List.map, ArrSet.sepL, arrset_simp, sep_emp]

private theorem collect_sub_ar (h : FullHdr) (vs : ArrVals) :
    ArrSet h [ArrayFieldTag.arena] vs = array (t := i32) h.arena vs.arena := by
  simp only [ArrSet, List.map, ArrSet.sepL, arrset_simp, sep_emp]

private theorem collect_sub_rr (h : FullHdr) (vs : ArrVals) :
    ArrSet h [ArrayFieldTag.red_refs] vs = array (t := i32) h.red_refs vs.red_refs := by
  simp only [ArrSet, List.map, ArrSet.sepL, arrset_simp, sep_emp]

private theorem collect_sub_ar_tr (h : FullHdr) (vs : ArrVals) :
    ArrSet h [ArrayFieldTag.arena, .tarjan_reach] vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach) := by
  simp only [ArrSet, List.map, ArrSet.sepL, arrset_simp, sep_emp]

private theorem collect_sub_ar_rr (h : FullHdr) (vs : ArrVals) :
    ArrSet h [ArrayFieldTag.arena, .red_refs] vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.red_refs vs.red_refs) := by
  simp only [ArrSet, List.map, ArrSet.sepL, arrset_simp, sep_emp]

private theorem collect_carve_tr {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      ArrSet h collectRestTr vs ⋆ R) m := by
  rw [ArrSet.carve [ArrayFieldTag.tarjan_reach] (by decide) vivCollectArrs_nodup (by decide),
    collect_sub_tr] at hm
  framecalc using hm

private theorem collect_merge_tr {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {tr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tarjan_reach tr' ⋆
      ArrSet h collectRestTr vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs { vs with tarjan_reach := tr' } ⋆ R) m := by
  have hr : ArrSet h collectRestTr vs =
      ArrSet h collectRestTr { vs with tarjan_reach := tr' } :=
    (ArrSet.congr_vals fun a ha => by
      simp only [collectRestTr, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at ha
      cases a <;> first | rfl | exact absurd ha.2 (by simp)).symm
  rw [hr] at hm
  rw [ArrSet.carve [ArrayFieldTag.tarjan_reach] (by decide) vivCollectArrs_nodup (by decide),
    collect_sub_tr]
  framecalc using hm

private theorem collect_carve_ar {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ ArrSet h collectRestAr vs ⋆ R) m := by
  rw [ArrSet.carve [ArrayFieldTag.arena] (by decide) vivCollectArrs_nodup (by decide),
    collect_sub_ar] at hm
  framecalc using hm

private theorem collect_merge_ar {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      ArrSet h collectRestAr vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs vs ⋆ R) m := by
  rw [ArrSet.carve [ArrayFieldTag.arena] (by decide) vivCollectArrs_nodup (by decide),
    collect_sub_ar]
  framecalc using hm

private theorem collect_carve_rr {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.red_refs vs.red_refs ⋆
      ArrSet h collectRestRr vs ⋆ R) m := by
  rw [ArrSet.carve [ArrayFieldTag.red_refs] (by decide) vivCollectArrs_nodup (by decide),
    collect_sub_rr] at hm
  framecalc using hm

private theorem collect_merge_rr {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {rr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.red_refs rr' ⋆
      ArrSet h collectRestRr vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs { vs with red_refs := rr' } ⋆ R) m := by
  have hr : ArrSet h collectRestRr vs =
      ArrSet h collectRestRr { vs with red_refs := rr' } :=
    (ArrSet.congr_vals fun a ha => by
      simp only [collectRestRr, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at ha
      cases a <;> first | rfl | exact absurd ha.2 (by simp)).symm
  rw [hr] at hm
  rw [ArrSet.carve [ArrayFieldTag.red_refs] (by decide) vivCollectArrs_nodup (by decide),
    collect_sub_rr]
  framecalc using hm

private theorem collect_carve_ar_tr {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      ArrSet h collectRestArTr vs ⋆ R) m := by
  rw [ArrSet.carve [ArrayFieldTag.arena, .tarjan_reach] (by decide) vivCollectArrs_nodup
    (by decide), collect_sub_ar_tr] at hm
  framecalc using hm

private theorem collect_merge_ar_tr {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {tr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.tarjan_reach tr' ⋆
      ArrSet h collectRestArTr vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs { vs with tarjan_reach := tr' } ⋆ R) m := by
  have hr : ArrSet h collectRestArTr vs =
      ArrSet h collectRestArTr { vs with tarjan_reach := tr' } :=
    (ArrSet.congr_vals fun a ha => by
      simp only [collectRestArTr, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at ha
      cases a <;> first | rfl | exact absurd ha.2 (by simp)).symm
  rw [hr] at hm
  rw [ArrSet.carve [ArrayFieldTag.arena, .tarjan_reach] (by decide) vivCollectArrs_nodup
    (by decide), collect_sub_ar_tr]
  framecalc using hm

private theorem collect_carve_ar_rr {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆
      ArrSet h collectRestArRr vs ⋆ R) m := by
  rw [ArrSet.carve [ArrayFieldTag.arena, .red_refs] (by decide) vivCollectArrs_nodup
    (by decide), collect_sub_ar_rr] at hm
  framecalc using hm

private theorem collect_merge_ar_rr {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar' ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆
      ArrSet h collectRestArRr vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs { vs with arena := ar' } ⋆ R) m := by
  have hr : ArrSet h collectRestArRr vs =
      ArrSet h collectRestArRr { vs with arena := ar' } :=
    (ArrSet.congr_vals fun a ha => by
      simp only [collectRestArRr, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at ha
      cases a <;> first | rfl | exact absurd ha.2 (by simp)).symm
  rw [hr] at hm
  rw [ArrSet.carve [ArrayFieldTag.arena, .red_refs] (by decide) vivCollectArrs_nodup
    (by decide), collect_sub_ar_rr]
  framecalc using hm

/-! ## 2. Bitwise & State Invariant Helpers -/

private theorem collect_pres_from_bit20 (x : BitVec 32) :
    let v := x ||| 1048576#32
    (v &&& 0x00080000#32) = (x &&& 0x00080000#32) ∧
    (v &&& 0x00800000#32) = (x &&& 0x00800000#32) ∧
    (v &&& 0x00400000#32) = (x &&& 0x00400000#32) ∧
    (v &&& 0x00200000#32) = (x &&& 0x00200000#32) ∧
    (v &&& 0x0007FFFF#32) = (x &&& 0x0007FFFF#32) :=
  ⟨(viv_bv32_bit_disj x 0x00080000#32 1048576#32 (by decide)).1,
   (viv_bv32_bit_disj x 0x00800000#32 1048576#32 (by decide)).1,
   (viv_bv32_bit_disj x 0x00400000#32 1048576#32 (by decide)).1,
   (viv_bv32_bit_disj x 0x00200000#32 1048576#32 (by decide)).1,
   (viv_bv32_bit_disj x 0x0007FFFF#32 1048576#32 (by decide)).1⟩

private structure CollectInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (h : FullHdr) (vs : ArrVals) (bn : BitVec 64) : Prop where
  cfg : h0.CfgEq h
  bounds : DenseHdrBounds h
  lens : ArrLensOk h vivCollectArrs vs
  core : CoreWitnessInv F0 F_cur h vs
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  lvl0 : h.cur_level = 0#64
  dm0 : h.dense_mode = 0#64
  cv : h.cur_vars = h0.cur_vars
  alen : h.arena_len = h0.arena_len
  fred : h.first_reducible = h0.first_reducible
  prob : h.probing = h0.probing
  fuel : h.fuel = h0.fuel
  tl : h.tmp_len = h0.tmp_len
  mcl : h.min_clr_len = h0.min_clr_len
  extl : h.extend_len = h0.extend_len
  bn_le : bn.toNat ≤ h0.red_cap.toNat
  bin_pres : BinOnlyWatchesInv F_cur h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk →
    BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk
  rr_mem : ∀ k < bn.toNat,
    (vs.red_refs[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat
  refs : arenaClauseRefs vs.arena h.arena_len.toNat =
    arenaClauseRefs vs0.arena h0.arena_len.toNat
  unowned : ∀ a, a ∉ vivCollectArrs → vs a = vs0 a
  gu23 : vs.glue_used[23]? = vs0.glue_used[23]?

private theorem CollectInv.update_tarjan {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {bn : BitVec 64}
    (hi : CollectInv F0 F_cur h0 vs0 h vs bn) {tr' : List (BitVec 32)}
    (htr : tr'.length = 2 * h.max_vars.toNat) :
    CollectInv F0 F_cur h0 vs0 h { vs with tarjan_reach := tr' } bn :=
  { hi with
    lens := fun a ha => by
      cases a <;> first | exact htr | exact hi.lens _ ha
    core := Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h)
      (vs' := { vs with tarjan_reach := tr' }) hi.core hi.lvl0 rfl hi.lvl0 rfl
      (fun hinc => hi.core.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl
      hi.core.arena hi.core.watches hi.core.srch_ok
    unowned := fun a ha => by
      have hne : ({ vs with tarjan_reach := tr' } : ArrVals) a = vs a := by
        cases a <;> first | exact absurd (by decide) ha | rfl
      exact hne.trans (hi.unowned a ha) }

private theorem CollectInv.push_rr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {bn p : BitVec 64}
    (hi : CollectInv F0 F_cur h0 vs0 h vs bn)
    (hrc : h0.red_cap.toNat < 2 * dimacsBound)
    (hbn_lt : bn.toNat < h0.red_cap.toNat)
    (hp_lt : p.toNat < 2 ^ 32)
    (hp_mem : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    CollectInv F0 F_cur h0 vs0 h
      { vs with red_refs := vs.red_refs.set bn.toNat (p.truncate 32) } (bn + 1#64) := by
  have hrc_eq : h.red_cap = h0.red_cap := congrArg FullHdrCfg.red_cap hi.cfg
  have hrr_len : vs.red_refs.length = h0.red_cap.toNat := by
    rw [← hrc_eq]; exact hi.lens .red_refs (by decide)
  have hbn1 : (bn + 1#64).toNat = bn.toNat + 1 := by
    unfold dimacsBound at hrc; wnf_omega
  have hp32 : (p.truncate 32).toNat = p.toNat := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt hp_lt
  refine
    { hi with
      lens := fun a ha => by
        cases a <;> first
          | (show (vs.red_refs.set bn.toNat (p.truncate 32)).length = h.red_cap.toNat
             rw [List.length_set]; exact hi.lens .red_refs ha)
          | exact hi.lens _ ha
      core := Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h)
        (vs' := { vs with red_refs := vs.red_refs.set bn.toNat (p.truncate 32) })
        hi.core hi.lvl0 rfl hi.lvl0 rfl (fun hinc => hi.core.inconsistent_sound hinc)
        rfl rfl rfl rfl rfl rfl hi.core.arena hi.core.watches hi.core.srch_ok
      bn_le := by rw [hbn1]; omega
      rr_mem := fun k hk => by
        rw [hbn1] at hk
        by_cases hkb : k = bn.toNat
        · subst hkb
          show ((vs.red_refs.set bn.toNat (p.truncate 32))[bn.toNat]?.getD 0#32).toNat ∈ _
          rw [List.getElem?_set_self (by omega), Option.getD_some, hp32]
          exact hp_mem
        · show ((vs.red_refs.set bn.toNat (p.truncate 32))[k]?.getD 0#32).toNat ∈ _
          rw [List.getElem?_set_ne (Ne.symm hkb)]
          exact hi.rr_mem k (by omega)
      unowned := fun a ha => by
        have hne : ({ vs with red_refs := vs.red_refs.set bn.toNat (p.truncate 32) } : ArrVals) a =
            vs a := by
          cases a <;> first | exact absurd (by decide) ha | rfl
        exact hne.trans (hi.unowned a ha) }

private theorem CollectInv.of_simplify {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h h' : FullHdr} {vs0 vs vs' : ArrVals} {bn : BitVec 64}
    (hi : CollectInv F0 F_cur h0 vs0 h vs bn)
    (hcfg : h.CfgEq h') (hb' : DenseHdrBounds h') (hlen' : ArrLensOk h' vivSimplifyArrs vs')
    (hcw' : CoreWitnessInv F0 F_cur h' vs') (hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena)
    (hl0' : h'.cur_level = 0#64) (hdm' : h'.dense_mode = 0#64)
    (hcv' : h'.cur_vars = h.cur_vars) (hal' : h'.arena_len = h.arena_len)
    (hfr' : h'.first_reducible = h.first_reducible)
    (hpr' : h'.probing = h.probing) (hfl' : h'.fuel = h.fuel)
    (htl' : h'.tmp_len = h.tmp_len) (hmcl' : h'.min_clr_len = h.min_clr_len)
    (hext' : h'.extend_len = h.extend_len)
    (hbin' : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk →
      BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk)
    (hrefs' : arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs.arena h.arena_len.toNat)
    (hun' : ∀ a, a ∉ vivSimplifyArrs → vs' a = vs a)
    (hgu' : vs'.glue_used[23]? = vs.glue_used[23]?) :
    CollectInv F0 F_cur h0 vs0 h' vs' bn :=
  have hrr_eq : vs'.red_refs = vs.red_refs := hun' .red_refs (by decide)
  { cfg := FullHdr.CfgEq.trans hi.cfg hcfg
    bounds := hb'
    lens := viv_arrLensOk_merge hcfg hi.lens hlen' hun'
    core := hcw'
    nodup := hnd'
    lvl0 := hl0'
    dm0 := hdm'
    cv := hcv'.trans hi.cv
    alen := hal'.trans hi.alen
    fred := hfr'.trans hi.fred
    prob := hpr'.trans hi.prob
    fuel := hfl'.trans hi.fuel
    tl := htl'.trans hi.tl
    mcl := hmcl'.trans hi.mcl
    extl := hext'.trans hi.extl
    bn_le := hi.bn_le
    bin_pres := fun hb0 => hbin' (hi.bin_pres hb0)
    rr_mem := fun k hk => by rw [hrefs', hrr_eq]; exact hi.rr_mem k hk
    refs := hrefs'.trans hi.refs
    unowned := fun a ha =>
      (hun' a (fun hs => ha (vivSimplifyArrs_sub_collect hs))).trans (hi.unowned a ha)
    gu23 := hgu'.trans hi.gu23 }

private theorem CollectInv.set_viv {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {bn : BitVec 64} {cref : Nat}
    (hi : CollectInv F0 F_cur h0 vs0 h vs bn)
    (hcref_mem : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcr_len : cref < vs.arena.length) :
    CollectInv F0 F_cur h0 vs0 h
      { vs with arena := vs.arena.set cref ((vs.arena[cref]'hcr_len) ||| 1048576#32) } bn := by
  let hdr := vs.arena[cref]'hcr_len
  let v := hdr ||| 1048576#32
  let ar' := vs.arena.set cref v
  have hbits := collect_pres_from_bit20 hdr
  have hhdr_eq : arenaHdr vs.arena cref = hdr := by
    show vs.arena[cref]?.getD 0#32 = hdr
    rw [List.getElem?_eq_getElem hcr_len, Option.getD_some]
  have hal_len : h.arena_len.toNat ≤ vs.arena.length := by
    have har_l : vs.arena.length = h.arena_cap.toNat := hi.lens .arena (by decide)
    rw [har_l]; exact hi.bounds.arena_len_le
  have hu := viv_arena_hdr_update_viv_pres (v := v) hal_len hi.core.arena hi.nodup
    hcref_mem hcr_len
    (by rw [hhdr_eq]; exact hbits.1) (by rw [hhdr_eq]; exact hbits.2.1)
    (by rw [hhdr_eq]; exact hbits.2.2.1) (by rw [hhdr_eq]; exact hbits.2.2.2.1)
    (by rw [hhdr_eq]; exact hbits.2.2.2.2)
  have hmw' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode ar' vs.watch_vec vs.watch_stk :=
    viv_modeWatchesInv_with_refs hi.core.watches hi.dm0 hu.2.2.1
  have hsrch' : arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' := fun r hr hng => by
    have hr0 : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by rw [← hu.2.2.1]; exact hr
    have hp := hu.2.2.2 r hr0
    have hng0 : arenaClauseGarb vs.arena r = false := by rw [← hp.1]; exact hng
    have hs0 := hi.core.srch_ok r hr0 hng0
    have h1 := hp.2.2.2.2.2.2.2
    have h2 := hp.2.1
    unfold arenaClauseSize at h2
    dsimp only [ar'] at h1 h2 ⊢
    rw [h1, h2]
    exact hs0
  have hcw' := Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h)
    (vs' := { vs with arena := ar' }) hi.core hi.lvl0 rfl hi.lvl0 rfl
    (fun hinc => hi.core.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl
    hu.1 hmw' hsrch'
  exact
    { hi with
      lens := fun a ha => by
        cases a <;> first
          | (show ar'.length = h.arena_cap.toNat
             simp only [ar', List.length_set]; exact hi.lens .arena ha)
          | exact hi.lens _ ha
      core := hcw'
      nodup := hu.2.1
      rr_mem := fun k hk => by show _ ∈ arenaClauseRefs ar' _; rw [hu.2.2.1]; exact hi.rr_mem k hk
      refs := hu.2.2.1.trans hi.refs
      unowned := fun a ha => by
        have hne : ({ vs with arena := ar' } : ArrVals) a = vs a := by
          cases a <;> first | exact absurd (by decide) ha | rfl
        exact hne.trans (hi.unowned a ha) }

private abbrev CollectPost (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (bn' : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    h0.CfgEq h' → DenseHdrBounds h' → ArrLensOk h' vivCollectArrs vs' →
    CoreWitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    h'.cur_level = 0#64 → h'.dense_mode = 0#64 → h'.cur_vars = h0.cur_vars →
    h'.arena_len = h0.arena_len → h'.first_reducible = h0.first_reducible →
    h'.probing = h0.probing → h'.fuel = h0.fuel →
    h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
    h'.extend_len = h0.extend_len → bn'.toNat ≤ h0.red_cap.toNat →
    (BinOnlyWatchesInv F_cur h0.cur_vars.toNat h0.wlen.toNat vs0.watch_vec vs0.watch_stk →
      BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk) →
    (h'.inconsistent ≠ 0#64 → F0.Unsat) →
    (h'.inconsistent = 0#64 → h'.oom = 0#64 →
      ∀ k < bn'.toNat,
        (vs'.red_refs[k]?.getD 0#32).toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
    arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat →
    (∀ a, a ∉ vivCollectArrs → vs' a = vs0 a) →
    vs'.glue_used[23]? = vs0.glue_used[23]? →
    (Eq (h'.At hp) ⋆ ArrSet h' vivCollectArrs vs' ⋆ R) m' → Q (bn', ()) m'

private theorem CollectInv.to_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {bn : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hi : CollectInv F0 F_cur h0 vs0 h vs bn)
    (hQ : CollectPost F0 F_cur hp h0 vs0 R Q)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs vs ⋆ R) m) :
    Q (bn, ()) m :=
  hQ bn h vs m hi.cfg hi.bounds hi.lens hi.core hi.nodup hi.lvl0 hi.dm0 hi.cv hi.alen hi.fred
    hi.prob hi.fuel hi.tl hi.mcl hi.extl hi.bn_le hi.bin_pres
    (fun hinc => hi.core.ext_sound.2 (hi.core.inconsistent_sound hinc))
    (fun _ _ => hi.rr_mem) hi.refs hi.unowned hi.gu23 hm

private theorem CollectInv.set_inconsistent_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {bn : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hi : CollectInv F0 F_cur h0 vs0 h vs bn)
    (huns_cur : (cnfOfClauses F_cur).Unsat)
    (hQ : CollectPost F0 F_cur hp h0 vs0 R Q)
    (hm : (Eq ((h.set_inconsistent 1#64).At hp) ⋆ ArrSet h vivCollectArrs vs ⋆ R) m) :
    Q (0#64, ()) m := by
  let h' := h.set_inconsistent 1#64
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hb' : DenseHdrBounds h' :=
    ⟨hi.bounds.max_vars_lt, hi.bounds.arena_cap_lt, hi.bounds.wcap_lt, hi.bounds.cur_vars_le,
      hi.bounds.arena_len_le, hi.bounds.wlen_le, hi.bounds.trail_end_le, hi.bounds.propagated_le⟩
  have hcw' := Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h') (vs' := vs)
    hi.core hi.lvl0 (by cases h; rfl) (by cases h; exact hi.lvl0) (by cases h; rfl)
    (fun _ => huns_cur) (by cases h; rfl) rfl rfl rfl rfl rfl
    (by cases h; exact hi.core.arena) (by cases h; exact hi.core.watches)
    (by cases h; exact hi.core.srch_ok)
  rw [ArrSet.congr_hdr hcfg] at hm
  exact hQ 0#64 h' vs m (FullHdr.CfgEq.trans hi.cfg hcfg) hb'
    (viv_arrLensOk_of_cfgEq hcfg hi.lens) hcw' (by cases h; exact hi.nodup)
    (by cases h; exact hi.lvl0) (by cases h; exact hi.dm0) (by cases h; exact hi.cv)
    (by cases h; exact hi.alen) (by cases h; exact hi.fred) (by cases h; exact hi.prob)
    (by cases h; exact hi.fuel)
    (by cases h; exact hi.tl) (by cases h; exact hi.mcl) (by cases h; exact hi.extl)
    (Nat.zero_le _) (by cases h; exact hi.bin_pres)
    (fun _ => hi.core.ext_sound.2 huns_cur)
    (fun hinc => by
      have h1 : (1#64 : BitVec 64) = 0#64 := by cases h; exact hinc
      exact absurd h1 (by decide))
    (by cases h; exact hi.refs) hi.unowned hi.gu23 hm

private theorem CollectInv.set_oom_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {bn : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m : Mem 64}
    (hi : CollectInv F0 F_cur h0 vs0 h vs bn)
    (hQ : CollectPost F0 F_cur hp h0 vs0 R Q)
    (hm : (Eq ((h.set_oom 1#64).At hp) ⋆ ArrSet h vivCollectArrs vs ⋆ R) m) :
    Q (0#64, ()) m := by
  let h' := h.set_oom 1#64
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hb' : DenseHdrBounds h' :=
    ⟨hi.bounds.max_vars_lt, hi.bounds.arena_cap_lt, hi.bounds.wcap_lt, hi.bounds.cur_vars_le,
      hi.bounds.arena_len_le, hi.bounds.wlen_le, hi.bounds.trail_end_le, hi.bounds.propagated_le⟩
  have hcw' := Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h') (vs' := vs)
    hi.core hi.lvl0 (by cases h; rfl) (by cases h; exact hi.lvl0) (by cases h; rfl)
    (fun hinc => hi.core.inconsistent_sound (by cases h; exact hinc)) (by cases h; rfl)
    rfl rfl rfl rfl rfl (by cases h; exact hi.core.arena) (by cases h; exact hi.core.watches)
    (by cases h; exact hi.core.srch_ok)
  rw [ArrSet.congr_hdr hcfg] at hm
  exact hQ 0#64 h' vs m (FullHdr.CfgEq.trans hi.cfg hcfg) hb'
    (viv_arrLensOk_of_cfgEq hcfg hi.lens) hcw' (by cases h; exact hi.nodup)
    (by cases h; exact hi.lvl0) (by cases h; exact hi.dm0) (by cases h; exact hi.cv)
    (by cases h; exact hi.alen) (by cases h; exact hi.fred) (by cases h; exact hi.prob)
    (by cases h; exact hi.fuel)
    (by cases h; exact hi.tl) (by cases h; exact hi.mcl) (by cases h; exact hi.extl)
    (Nat.zero_le _) (by cases h; exact hi.bin_pres)
    (fun hinc => hcw'.ext_sound.2 (hcw'.inconsistent_sound hinc))
    (fun _ hoom => by
      have h1 : (1#64 : BitVec 64) = 0#64 := by cases h; exact hoom
      exact absurd h1 (by decide))
    (by cases h; exact hi.refs) hi.unowned hi.gu23 hm

/-! ## 3. Factored Loop Helpers (`count_loop` and `mark_viv`) -/

private noncomputable abbrev cLet
    {ts qs rs : List Ty} (op : OpCode ts qs) (args : Tup (Arg Val) ts)
    (k : Tup Val qs → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := ts, code := op, args := args } k

private noncomputable abbrev collectCountLoopExpr
    (pAr pTr p nlits : Val i64) (sz_c : Val i32)
    (Jret : Cont []) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]])
    (fun Ju => Blocks.cons (fun u =>
      cLet (OpCode.cmp CmpOp.ult i32 Ty.bool rfl) (Arg.var u.1, Arg.var sz_c, ()) fun cnd =>
      Expr.jnz (Arg.var cnd.1)
        (cLet (OpCode.add i64) (Arg.var p, Arg.imm 3#64, ()) fun a1 =>
         cLet (OpCode.zext 32 64) (Arg.var u.1, ()) fun u64 =>
         cLet (OpCode.add i64) (Arg.var a1.1, Arg.var u64.1, ()) fun idx =>
         cLet (OpCode.mul i64) (Arg.var idx.1, Arg.imm 4#64, ()) fun off =>
         cLet (OpCode.add i64) (Arg.var pAr, Arg.var off.1, ()) fun ptr =>
         Expr.load i32 (Arg.var ptr.1) fun lit =>
         Expr.group (sig := [[]])
           (fun _Jn => Blocks.cons (fun _ =>
             cLet (OpCode.add i32) (Arg.var u.1, Arg.imm 1#32, ()) fun nu =>
             Expr.jump Ju.1 (Arg.var nu.1, ())) Blocks.nil)
           (fun Jn =>
             cLet (OpCode.zext 32 64) (Arg.var lit, ()) fun l64 =>
             cLet (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var l64.1, Arg.var nlits, ())
               fun clt =>
             Expr.jnz (Arg.var clt.1)
               (cLet (OpCode.zext 32 64) (Arg.var lit, ()) fun l64b =>
                cLet (OpCode.mul i64) (Arg.var l64b.1, Arg.imm 4#64, ()) fun o1 =>
                cLet (OpCode.add i64) (Arg.var pTr, Arg.var o1.1, ()) fun p1 =>
                Expr.load i32 (Arg.var p1.1) fun cnt =>
                cLet (OpCode.cmp CmpOp.ult i32 Ty.bool rfl)
                  (Arg.var cnt, Arg.imm 4294967295#32, ()) fun cmax =>
                Expr.jnz (Arg.var cmax.1)
                  (cLet (OpCode.zext 32 64) (Arg.var lit, ()) fun l64c =>
                   cLet (OpCode.mul i64) (Arg.var l64c.1, Arg.imm 4#64, ()) fun o2 =>
                   cLet (OpCode.add i64) (Arg.var pTr, Arg.var o2.1, ()) fun p2 =>
                   cLet (OpCode.zext 32 64) (Arg.var lit, ()) fun l64d =>
                   cLet (OpCode.mul i64) (Arg.var l64d.1, Arg.imm 4#64, ()) fun o3 =>
                   cLet (OpCode.add i64) (Arg.var pTr, Arg.var o3.1, ()) fun p3 =>
                   Expr.load i32 (Arg.var p3.1) fun cur =>
                   cLet (OpCode.add i32) (Arg.var cur, Arg.imm 1#32, ()) fun nxt =>
                   @Expr.store Val Cont [i64] i32 (Arg.var nxt.1) (Arg.var p2.1)
                     (Expr.jump Jn.1 ()))
                  (Expr.jump Jn.1 ()))
               (Expr.jump Jn.1 ())))
        (Expr.jump Jret ())) Blocks.nil)
    (fun Ju => Expr.jump Ju.1 (Arg.imm 0#32, ()))

private theorem collect_count_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {pAr pTr p nlits : BitVec 64} {sz_c : BitVec 32} {ar tr0 : List (BitVec 32)}
    {F : Mem 64 → Prop} {m : Mem 64} {Jret : Cont []}
    (hlim : nlits.toNat ≤ tr0.length) (_htr_lt : tr0.length < 2 ^ 30)
    (har_bd : p.toNat + 3 + sz_c.toNat ≤ ar.length) (_har_lt : ar.length < 2 ^ 30)
    (hm : (array (t := i32) pAr ar ⋆ array (t := i32) pTr tr0 ⋆ F) m)
    (hJret : ∀ (tr : List (BitVec 32)) (m' : Mem 64), tr.length = tr0.length →
      (array (t := i32) pAr ar ⋆ array (t := i32) pTr tr ⋆ F) m' → Jret () m') :
    wp Γ Q X (collectCountLoopExpr pAr pTr p nlits sz_c Jret) m := by
  let Inv : BitVec 32 × List (BitVec 32) → Mem 64 → Prop := fun (u, tr) mk =>
    u.toNat ≤ sz_c.toNat ∧ tr.length = tr0.length ∧
    (array (t := i32) pAr ar ⋆ array (t := i32) pTr tr ⋆ F) mk
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
    (fun (u, _) => sz_c.toNat - u.toNat) Inv ?_ ?_
  · intro _ hLu
    sym => fsteps_nogrp; ftactic => exact hLu (0#32, tr0) m ⟨Nat.zero_le _, rfl, hm⟩
  · intro _ ⟨u, tr⟩ mk ⟨hu_le, htr_l, hmk⟩ hLu
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hu_lt : u.toNat < sz_c.toNat := by grind (instances := 0)
          have har_u : p.toNat + 3 + u.toNat < ar.length := by omega
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (ts := [])
              (fun () mn => ∃ trn, trn.length = tr0.length ∧
                (array (t := i32) pAr ar ⋆ array (t := i32) pTr trn ⋆ F) mn) ?_ ?_
            · intro _ ⟨⟩ mn ⟨trn, htrn_l, hmn⟩
              rw [Blocks.get_here]
              sym => fsteps_nogrp; ftactic =>
                exact hLu (u + 1#32, trn) mn (by grind (instances := 0))
                  ⟨by grind (instances := 0), htrn_l, hmn⟩
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hl_tr : (ar[p.toNat + 3 + u.toNat]'har_u).toNat < tr.length := by
                      have : (ar[p.toNat + 3 + u.toNat]'har_u).toNat < nlits.toNat := by
                        grind (instances := 0)
                      omega
                    sym => fsteps_nogrp; ftactic =>
                      exact ⟨tr.set (ar[p.toNat + 3 + u.toNat]'har_u).toNat
                          ((tr[(ar[p.toNat + 3 + u.toNat]'har_u).toNat]'hl_tr) + 1#32),
                        by simp [htr_l], by framecalc⟩
                · ftactic => exact ⟨tr, htr_l, hmk⟩
                · ftactic => exact ⟨tr, htr_l, hmk⟩
      · ftactic => exact hJret tr mk htr_l hmk

private noncomputable abbrev collectMarkVivExpr
    (pAr pRr bn : Val i64) (any_prio : Val .bool) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.var bn, ())) Blocks.nil)
    fun Js =>
    Expr.jnz (Arg.var any_prio) (Expr.jump Js.1 ())
      (Expr.group (sig := [[i64]])
        (fun Js1 => Blocks.cons (fun k =>
          cLet (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var k.1, Arg.var bn, ()) fun cnd =>
          Expr.jnz (Arg.var cnd.1)
            (cLet (OpCode.mul i64) (Arg.var k.1, Arg.imm 4#64, ()) fun o1 =>
             cLet (OpCode.add i64) (Arg.var pRr, Arg.var o1.1, ()) fun p1 =>
             Expr.load i32 (Arg.var p1.1) fun cr =>
             cLet (OpCode.zext 32 64) (Arg.var cr, ()) fun cr64 =>
             cLet (OpCode.mul i64) (Arg.var cr64.1, Arg.imm 4#64, ()) fun o2 =>
             cLet (OpCode.add i64) (Arg.var pAr, Arg.var o2.1, ()) fun p2 =>
             cLet (OpCode.zext 32 64) (Arg.var cr, ()) fun cr64b =>
             cLet (OpCode.mul i64) (Arg.var cr64b.1, Arg.imm 4#64, ()) fun o3 =>
             cLet (OpCode.add i64) (Arg.var pAr, Arg.var o3.1, ()) fun p3 =>
             Expr.load i32 (Arg.var p3.1) fun cur =>
             cLet (OpCode.or i32) (Arg.var cur, Arg.imm 1048576#32, ()) fun nxt =>
             @Expr.store Val Cont [i64] i32 (Arg.var nxt.1) (Arg.var p2.1)
               (cLet (OpCode.add i64) (Arg.var k.1, Arg.imm 1#64, ()) fun nk =>
                Expr.jump Js1.1 (Arg.var nk.1, ())))
            (Expr.jump Js.1 ())) Blocks.nil)
        (fun Js1 => Expr.jump Js1.1 (Arg.imm 0#64, ())))

private theorem collect_mark_viv_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp bn : BitVec 64} {any_prio : Bool}
    {h0 h1 : FullHdr} {vs0 vs1 : ArrVals} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hinv1 : CollectInv F0 F_cur h0 vs0 h1 vs1 bn)
    (hQ : CollectPost F0 F_cur hp h0 vs0 R Q)
    (hm1 : (Eq (h1.At hp) ⋆ ArrSet h1 vivCollectArrs vs1 ⋆ R) m1) :
    wp Γ Q X (collectMarkVivExpr h0.arena h0.red_refs bn any_prio) m1 := by
  refine wp_join_group (ts := [])
    (fun () m_ret => ∃ vs_r, CollectInv F0 F_cur h0 vs0 h1 vs_r bn ∧
      (Eq (h1.At hp) ⋆ ArrSet h1 vivCollectArrs vs_r ⋆ R) m_ret) ?_ ?_
  · intro _ ⟨⟩ m_ret ⟨vs_r, hinv_r, hm_ret⟩
    rw [Blocks.get_here]
    sym => fsteps_nogrp; ftactic => exact hinv_r.to_post hQ hm_ret
  · intro _ _
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨vs1, hinv1, hm1⟩
      · ftactic =>
          let Inv3 : BitVec 64 × ArrVals → Mem 64 → Prop := fun (k, vs3) m3 =>
            k.toNat ≤ bn.toNat ∧ CollectInv F0 F_cur h0 vs0 h1 vs3 bn ∧
            (Eq (h1.At hp) ⋆ ArrSet h1 vivCollectArrs vs3 ⋆ R) m3
          refine wp_while_state1 (α := BitVec 64 × ArrVals)
            (fun st => st.1) (fun (k, _) => bn.toNat - k.toNat) Inv3 ?_ ?_
          · intro _ hLoop3
            sym => fsteps_nogrp; ftactic => exact hLoop3 (0#64, vs1) m1 ⟨Nat.zero_le _, hinv1, hm1⟩
          · intro _ ⟨k, vs3⟩ m3 ⟨hk_le, hinv3, hm3⟩ hLoop3
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hk_lt : k.toNat < bn.toNat := by grind (instances := 0)
                  have hrc1 : h1.red_cap = h0.red_cap := congrArg FullHdrCfg.red_cap hinv3.cfg
                  have hrr3_len : vs3.red_refs.length = h0.red_cap.toNat := by
                    rw [← hrc1]; exact hinv3.lens .red_refs (by decide)
                  have hk_rr : k.toNat < vs3.red_refs.length := by have := hinv3.bn_le; omega
                  have hcref_mem0 := hinv3.rr_mem k.toNat hk_lt
                  rw [List.getElem?_eq_getElem hk_rr, Option.getD_some] at hcref_mem0
                  have hwf3 := hinv3.core.arena.refs_wf _ hcref_mem0
                  have har3_len : vs3.arena.length = h1.arena_cap.toNat :=
                    hinv3.lens .arena (by decide)
                  have hcr_len : (vs3.red_refs[k.toNat]'hk_rr).toNat < vs3.arena.length := by
                    have := hinv3.bounds.arena_len_le; omega
                  have har1_ptr : h1.arena = h0.arena := congrArg FullHdrCfg.arena hinv3.cfg
                  have hrr1_ptr : h1.red_refs = h0.red_refs :=
                    congrArg FullHdrCfg.red_refs hinv3.cfg
                  have hm3_ar := collect_carve_ar_rr hm3
                  rw [har1_ptr, hrr1_ptr] at hm3_ar
                  clear hm3
                  sym => fsteps_nogrp; ftactic =>
                    rename_i m_s pk hpk _ hm_s
                    have hinv3' := hinv3.set_viv hcref_mem0 hcr_len
                    let ar3' := vs3.arena.set (vs3.red_refs[k.toNat]'hk_rr).toNat
                      ((vs3.arena[(vs3.red_refs[k.toNat]'hk_rr).toNat]'hcr_len) ||| 1048576#32)
                    have hm3' : (Eq (h1.At hp) ⋆ ArrSet h1 vivCollectArrs
                        { vs3 with arena := ar3' } ⋆ R) m_s :=
                      collect_merge_ar_rr
                        (by dsimp only [ar3']; rw [har1_ptr, hrr1_ptr, ← hpk]; framecalc using hm_s)
                    exact hLoop3 (k + 1#64, _) m_s (by grind (instances := 0))
                      ⟨by grind (instances := 0), hinv3', hm3'⟩
              · ftactic => exact ⟨vs3, hinv3, hm3⟩

/-! ## 4. WP Soundness Proof for `kissat_vivify_collect` -/

/-- WP soundness proof for `kissat_vivify_collect` against `vivCollectSpec`. -/
public theorem kissat_vivify_collect_wp (Γ : Env)
    (hMatch : Γ.Has "kissat_vivify_tier_match" vivTierMatchSpec)
    (hNext : Γ.Has "kissat_arena_next" Arena.arenaNextSpec)
    (hSimp : Γ.Has "kissat_vivify_simplify" vivSimplifySpec) :
    ∀ a m Q X, vivCollectSpec a m Q X →
      Func.wp Γ kissat_vivify_collect_body a m Q X := by
  rintro ⟨hp, tier_mode, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, vs0, R, hb0, hcb0, hlen0, hcw0, hnd0, hdm0, hl0, hm0, hQ⟩
  have hMatchArr := vivTierMatchArrSetSpec_of_spec vivCollectArrs hMatch
  have hNextArr := arenaNextArrSetSpec_of_spec vivCollectArrs_nodup
    (by decide : .arena ∈ vivCollectArrs) hNext
  have hmv0 := hb0.max_vars_lt
  have hac0 := hb0.arena_cap_lt
  have hrc0 := hcb0.red_cap_lt
  have hcv0 := hb0.cur_vars_le
  have hnlits : (h0.cur_vars <<< (1#64 : BitVec 64)).toNat = 2 * h0.cur_vars.toNat := by
    have hs : (h0.cur_vars <<< (1#64 : BitVec 64)) = h0.cur_vars <<< (1 : Nat) := rfl
    rw [hs, BitVec.toNat_shiftLeft]
    simp only [Nat.shiftLeft_eq]
    unfold dimacsBound at hmv0
    have hlt : h0.cur_vars.toNat * 2 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  have htr0_len : vs0.tarjan_reach.length = 2 * h0.max_vars.toNat :=
    hlen0 .tarjan_reach (by decide)
  have hinv0 : CollectInv F0 F_cur h0 vs0 h0 vs0 0#64 :=
    ⟨FullHdr.CfgEq.refl h0, hb0, hlen0, hcw0, hnd0, hl0, hdm0, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, Nat.zero_le _, fun h => h, fun _ hk => absurd hk (Nat.not_lt_zero _), rfl,
      fun _ _ => rfl, rfl⟩
  let InvZero : BitVec 64 × List (BitVec 32) → Mem 64 → Prop := fun (l, tr) mz =>
    l.toNat ≤ 2 * h0.cur_vars.toNat ∧ tr.length = 2 * h0.max_vars.toNat ∧
    (Eq (h0.At hp) ⋆ array (t := i32) h0.tarjan_reach tr ⋆ ArrSet h0 collectRestTr vs0 ⋆ R) mz
  let Inv1 : BitVec 64 × Bool × BitVec 64 × FullHdr × ArrVals → Mem 64 → Prop :=
    fun (bn, _, pass, h, vs) m1 => pass.toNat ≤ 2 ∧ CollectInv F0 F_cur h0 vs0 h vs bn ∧
      (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs vs ⋆ R) m1
  let Inv2 : BitVec 64 × Bool × BitVec 64 × FullHdr × ArrVals → Mem 64 → Prop :=
    fun (bn, _, p, h, vs) m2 =>
      (p.toNat = h.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
      CollectInv F0 F_cur h0 vs0 h vs bn ∧ (Eq (h.At hp) ⋆ ArrSet h vivCollectArrs vs ⋆ R) m2
  unfold Func.wp kissat_vivify_collect_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_state1 (α := BitVec 64 × List (BitVec 32))
      (fun st => st.1) (fun (l, _) => 2 * h0.cur_vars.toNat - l.toNat) InvZero ?_ ?_
    · intro _ hLoopZ
      sym => fsteps_nogrp; ftactic =>
        exact hLoopZ (0#64, vs0.tarjan_reach) m ⟨Nat.zero_le _, htr0_len, collect_carve_tr hm0⟩
    · intro _ ⟨l, tr⟩ mz ⟨hl_le, htr_l, hmz⟩ hLoopZ
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i pk hpk _ hm_z
            have hl_lt : l.toNat < 2 * h0.cur_vars.toNat := by assumption
            have hl1 : (l + 1#64).toNat = l.toNat + 1 := by unfold dimacsBound at hmv0; wnf_omega
            refine hLoopZ (l + 1#64, tr.set l.toNat 0#32) _ (by dsimp only; rw [hl1]; omega)
              ⟨by rw [hl1]; omega, by simp [htr_l], ?_⟩
            rw [← hpk]; framecalc using hm_z
        · ftactic =>
            have hinvZ := hinv0.update_tarjan htr_l
            have hmZ := collect_merge_tr hmz
            refine wp_while_state (ts := [i64, .bool, i64])
              (fun (bn, ap, pass, _, _) => (bn, ap, pass, ()))
              (fun (_, _, pass, _, _) => 2 - pass.toNat) Inv1 ?_ ?_
            · intro _ hLoop1
              sym => fsteps_nogrp; ftactic =>
                exact hLoop1 (0#64, false, 0#64, h0, { vs0 with tarjan_reach := tr }) mz
                  ⟨by decide, hinvZ, hmZ⟩
            · intro _ ⟨bn, any_prio, pass, h1, vs1⟩ m1 ⟨hpass_le, hinv1, hm1⟩ hLoop1
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hpass_lt : pass.toNat < 2 := by wnf_omega
                    refine wp_while_state (ts := [i64, .bool, i64])
                      (fun (bn', ap', p, _, _) => (bn', ap', p, ()))
                      (fun (_, _, p, h, _) => h.arena_len.toNat - p.toNat) Inv2 ?_ ?_
                    · intro _ hLoop2
                      sym => fsteps_nogrp; ftactic =>
                        refine hLoop2 (bn, any_prio, 0#64, h1, vs1) m1 ⟨?_, hinv1, hm1⟩
                        by_cases h0a : h1.arena_len.toNat = 0
                        · exact Or.inl (by simp [h0a])
                        · exact Or.inr (Dense.arenaClauseRefs_zero_mem hinv1.core.arena
                            (Nat.pos_of_ne_zero h0a))
                    · intro _ ⟨bn2, ap2, p, h2, vs2⟩ m2 ⟨hp_in, hinv2, hm2⟩ hLoop2
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hp_lt : p.toNat < h2.arena_len.toNat := by wnf_omega
                            have hp_mem : p.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat :=
                              hp_in.resolve_left (by omega)
                            have hwf2 := hinv2.core.arena.refs_wf p.toNat hp_mem
                            have har2_len : vs2.arena.length = h2.arena_cap.toNat :=
                              hinv2.lens .arena (by decide)
                            have hac2 : h2.arena_cap = h0.arena_cap :=
                              congrArg FullHdrCfg.arena_cap hinv2.cfg
                            have har2_ptr : h2.arena = h0.arena :=
                              congrArg FullHdrCfg.arena hinv2.cfg
                            have hp_len : p.toNat < vs2.arena.length := by
                              have := hinv2.bounds.arena_len_le; omega
                            have hp_lt32 : p.toNat < 2 ^ 32 := by
                              have := hinv2.bounds.arena_len_le; rw [hac2] at this
                              unfold dimacsBound at hac0; omega
                            have hp32 : (p.truncate 32).toNat = p.toNat := by
                              simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
                              exact Nat.mod_eq_of_lt hp_lt32
                            have hm2_a := collect_carve_ar hm2
                            rw [har2_ptr] at hm2_a
                            clear hm2
                            sym => fsteps_nogrp; ftactic =>
                              have hm2' := collect_merge_ar
                                (by rw [← har2_ptr] at hm2_a; exact hm2_a)
                              clear hm2_a
                              have hok2 : ArenaOk h2 vs2.arena :=
                                ⟨hinv2.bounds.arena_len_le, har2_len, by
                                  rw [hac2]; unfold dimacsBound at hac0; omega⟩
                              refine wp_call_of_spec _ _
                                (hNextArr (hp, p.truncate 32, ()) m2 _ X
                                  ⟨h2, vs2, R, hok2, hm2', ?_⟩)
                              dsimp only [Arg.val]
                              have hnxt_b := Dense.arenaNextOff_bounds (ar := vs2.arena)
                                (alen := h2.arena_len.toNat) (cref := p.toNat) hwf2.1
                              have hnxt_lt32 :
                                  arenaNextOff vs2.arena h2.arena_len.toNat p.toNat < 2 ^ 32 := by
                                have := hinv2.bounds.arena_len_le; rw [hac2] at this
                                unfold dimacsBound at hac0; omega
                              have hnxt_mem :=
                                Dense.arenaClauseRefs_next_mem hinv2.core.arena hp_mem
                              let np := (BitVec.ofNat 32
                                (arenaNextOff vs2.arena h2.arena_len.toNat
                                  (p.truncate 32).toNat)).setWidth 64
                              have hnp_eq : np.toNat =
                                  arenaNextOff vs2.arena h2.arena_len.toNat p.toNat := by
                                dsimp only [np]
                                rw [hp32, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt hnxt_lt32]
                                exact Nat.mod_eq_of_lt (Nat.lt_trans hnxt_lt32 (by decide))
                              let hdr := vs2.arena[p.toNat]'hp_len
                              let JoinP : Tup Val [i64, .bool] → Mem 64 → Prop :=
                                fun (bn3, _, ()) m3 => ∃ h3 vs3,
                                  CollectInv F0 F_cur h0 vs0 h3 vs3 bn3 ∧
                                  arenaClauseRefs vs3.arena h3.arena_len.toNat =
                                    arenaClauseRefs vs2.arena h2.arena_len.toNat ∧
                                  (Eq (h3.At hp) ⋆ ArrSet h3 vivCollectArrs vs3 ⋆ R) m3
                              sym => fsteps_nogrp; ftactic =>
                                refine wp_join_group (ts := [i64, .bool]) JoinP ?_ ?_
                                · intro _ ⟨bn3, ap3, ⟨⟩⟩ m3 ⟨h3, vs3, hi3, hr3, hm3⟩
                                  rw [Blocks.get_here]; dsimp only
                                  refine hLoop2 (bn3, ap3, np, h3, vs3) m3
                                    (by dsimp only; rw [hi3.alen, ← hinv2.alen, hnp_eq]; omega)
                                    ⟨by rw [hr3, hi3.alen, ← hinv2.alen]
                                        rcases hnxt_mem with hdone | hmore
                                        · exact Or.inl (hnp_eq.trans hdone)
                                        · exact Or.inr (hnp_eq ▸ hmore),
                                      hi3, hm3⟩
                                · intro _ hJinner
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hg0 : (hdr &&& 524288#32) = 0#32 := by assumption
                                        have hng2 : arenaClauseGarb vs2.arena p.toNat = false := by
                                          unfold arenaClauseGarb arenaHdr
                                          rw [List.getElem?_eq_getElem hp_len, Option.getD_some]
                                          simp only [bne_eq_false_iff_eq]; exact hg0
                                        refine wp_join_group (ts := [])
                                          (fun () mc => ∃ tr_c,
                                            tr_c.length = 2 * h2.max_vars.toNat ∧
                                            (Eq (h2.At hp) ⋆ ArrSet h2 vivCollectArrs
                                              { vs2 with tarjan_reach := tr_c } ⋆ R) mc) ?_ ?_
                                        · intro _ ⟨⟩ mc ⟨tr_c, htr_c, hm_cnt⟩
                                          rw [Blocks.get_here]
                                          let vs2c := { vs2 with tarjan_reach := tr_c }
                                          have hinv2c := hinv2.update_tarjan htr_c
                                          refine wp_join_group (ts := [i32])
                                            (fun _ mw => mw = mc) ?_ ?_
                                          · intro _ ⟨_, ⟨⟩⟩ mw hmw
                                            subst mw; rw [Blocks.get_here]
                                            refine wp_join_group (ts := [i64, .bool]) JoinP ?_ ?_
                                            · intro _ a m3 hm3
                                              rw [Blocks.get_here]
                                              exact hJinner a m3 hm3
                                            · intro _ hJwant
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    refine wp_call_of_spec _ _
                                                      (hMatchArr (hp, hdr, tier_mode, ()) mc _ X
                                                        ⟨h2, vs2c, R, hm_cnt, fun _ => ?_⟩)
                                                    dsimp only
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          have hsub := vivSimplifyArrs_sub_collect
                                                          refine wp_call_of_spec _ _
                                                            (hSimp (hp, p.truncate 32, ()) mc _ X
                                                              ⟨F0, F_cur, h2, vs2c,
                                                                ArrSet h2 (vivCollectArrs.filter
                                                                  (· ∉ vivSimplifyArrs)) vs2c ⋆ R,
                                                                hinv2c.bounds,
                                                                viv_arrLensOk_subset hsub
                                                                  hinv2c.lens,
                                                                hinv2c.core, hinv2c.nodup,
                                                                hinv2c.dm0, hinv2c.lvl0,
                                                                by show (p.truncate 32).toNat ∈ _
                                                                   rw [hp32]; exact hp_mem,
                                                                by show arenaClauseGarb vs2.arena
                                                                     (p.truncate 32).toNat = _
                                                                   rw [hp32]; exact hng2,
                                                                viv_carve hsub vivCollectArrs_nodup
                                                                  vivSimplifyArrs_nodup hm_cnt,
                                                                fun sr h3 vs3 m3 hcfg23 hb3 hlen3
                                                                  hcw3 hnd3 hl3 hdm3 hcv3 hal3 hfr3
                                                                  hpr3 hfl3 htl3 hmcl3 hext3 _ _
                                                                  hbin3 hrefs3 hun3 hgu3 _ h20_3 _
                                                                  hm3 => ?_⟩)
                                                          have hm3' := viv_merge hsub
                                                            vivCollectArrs_nodup
                                                            vivSimplifyArrs_nodup hcfg23 hun3 hm3
                                                          have hinv3 := hinv2c.of_simplify hcfg23
                                                            hb3 hlen3 hcw3 hnd3 hl3 hdm3 hcv3 hal3
                                                            hfr3 hpr3 hfl3 htl3 hmcl3 hext3 hbin3
                                                            hrefs3 hun3 hgu3
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic =>
                                                                have hs20 : sr = 20#64 := by
                                                                  assumption
                                                                exact hinv3.set_inconsistent_post
                                                                  (hcw3.inconsistent_sound
                                                                    (h20_3 hs20).2) hQ
                                                                  (by framecalc)
                                                            · ftactic =>
                                                                exact hinv3.set_oom_post hQ
                                                                  (by framecalc)
                                                            · ftactic =>
                                                                refine wp_join_group
                                                                  (ts := [i64, .bool])
                                                                  (fun (bn4, _, ()) m4 => ∃ vs4,
                                                                    CollectInv F0 F_cur h0 vs0 h3
                                                                      vs4 bn4 ∧
                                                                    arenaClauseRefs vs4.arena
                                                                      h3.arena_len.toNat =
                                                                      arenaClauseRefs vs2.arena
                                                                        h2.arena_len.toNat ∧
                                                                    (Eq (h3.At hp) ⋆ ArrSet h3
                                                                      vivCollectArrs vs4 ⋆ R) m4)
                                                                  ?_ ?_
                                                                · intro _ ⟨bn4, ap4, ⟨⟩⟩ m4
                                                                    ⟨vs4, hi4, hr4, hm4⟩
                                                                  rw [Blocks.get_here]; dsimp only
                                                                  exact hJwant (bn4, ap4, ()) m4
                                                                    ⟨h3, vs4, hi4, hr4, hm4⟩
                                                                · intro _ hJpush
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    · ftactic =>
                                                                        have hbn2_lt : bn2.toNat <
                                                                            h0.red_cap.toNat := by
                                                                          wnf_omega
                                                                        have hrr3_ptr :
                                                                            h3.red_refs =
                                                                              h0.red_refs :=
                                                                          congrArg
                                                                            FullHdrCfg.red_refs
                                                                            hinv3.cfg
                                                                        have hrc3 : h3.red_cap =
                                                                            h0.red_cap :=
                                                                          congrArg
                                                                            FullHdrCfg.red_cap
                                                                            hinv3.cfg
                                                                        have hrr3_len :
                                                                            vs3.red_refs.length =
                                                                              h0.red_cap.toNat := by
                                                                          rw [← hrc3]
                                                                          exact hinv3.lens .red_refs
                                                                            (by decide)
                                                                        have hm3_r :=
                                                                          collect_carve_rr hm3'
                                                                        rw [hrr3_ptr] at hm3_r
                                                                        clear hm3'
                                                                        sym =>
                                                                          fsteps_nogrp
                                                                          ftactic =>
                                                                            rename_i m_r pk hpk _
                                                                              hm_r
                                                                            have hinv4 :=
                                                                              hinv3.push_rr hrc0
                                                                                hbn2_lt hp_lt32
                                                                                (by rw [hrefs3]
                                                                                    exact hp_mem)
                                                                            let vs4 := { vs3 with
                                                                              red_refs :=
                                                                                vs3.red_refs.set
                                                                                  bn2.toNat
                                                                                  (p.truncate 32) }
                                                                            have hm4_r :
                                                                                (Eq (h3.At hp) ⋆
                                                                                  ArrSet h3
                                                                                    vivCollectArrs
                                                                                    vs4 ⋆ R) m_r :=
                                                                              collect_merge_rr
                                                                                (by rw [hrr3_ptr,
                                                                                      ← hpk]
                                                                                    framecalc using
                                                                                      hm_r)
                                                                            refine wp_join_group
                                                                              (ts := [.bool])
                                                                              (fun _ m4 =>
                                                                                (Eq (h3.At hp) ⋆
                                                                                  ArrSet h3
                                                                                    vivCollectArrs
                                                                                    vs4 ⋆ R) m4)
                                                                              ?_ ?_
                                                                            · intro _ ⟨ap4, ⟨⟩⟩ m4
                                                                                hm4
                                                                              rw [Blocks.get_here]
                                                                              dsimp only
                                                                              exact hJpush
                                                                                (bn2 + 1#64, ap4,
                                                                                  ())
                                                                                m4 ⟨vs4, hinv4,
                                                                                  hrefs3, hm4⟩
                                                                            · intro _ _
                                                                              sym =>
                                                                                fsteps_nogrp
                                                                                · ftactic =>
                                                                                    exact hm4_r
                                                                                · ftactic =>
                                                                                    exact hm4_r
                                                                    · ftactic =>
                                                                        exact ⟨vs3, hinv3, hrefs3,
                                                                          hm3'⟩
                                                                    · ftactic =>
                                                                        exact ⟨vs3, hinv3, hrefs3,
                                                                          hm3'⟩
                                                      · ftactic =>
                                                          exact ⟨h2, vs2c, hinv2c, rfl, hm_cnt⟩
                                                · ftactic => exact ⟨h2, vs2c, hinv2c, rfl, hm_cnt⟩
                                          · intro _ _
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => rfl
                                              · ftactic => rfl
                                        · intro _ hJcnt
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have htr2_ptr : h2.tarjan_reach =
                                                    h0.tarjan_reach :=
                                                  congrArg FullHdrCfg.tarjan_reach hinv2.cfg
                                                have htr2_len : vs2.tarjan_reach.length =
                                                    2 * h2.max_vars.toNat :=
                                                  hinv2.lens .tarjan_reach (by decide)
                                                have hm2_at := collect_carve_ar_tr hm2'
                                                rw [har2_ptr, htr2_ptr] at hm2_at
                                                clear hm2'
                                                have hp2_len : p.toNat + 2 < vs2.arena.length := by
                                                  have := hinv2.bounds.arena_len_le; omega
                                                have hsz_c_eq :
                                                    (vs2.arena[p.toNat + 2]'hp2_len).toNat =
                                                      arenaClauseSize vs2.arena p.toNat := by
                                                  unfold arenaClauseSize
                                                  rw [List.getElem?_eq_getElem hp2_len,
                                                    Option.getD_some]
                                                sym => fsteps_nogrp; ftactic =>
                                                  have hmv2 : h2.max_vars = h0.max_vars :=
                                                    congrArg FullHdrCfg.max_vars hinv2.cfg
                                                  have hbd_c : p.toNat + 3 +
                                                      (vs2.arena[p.toNat + 2]'hp2_len).toNat ≤
                                                        vs2.arena.length := by
                                                    have := hinv2.bounds.arena_len_le; omega
                                                  refine collect_count_loop_wp
                                                    (ar := vs2.arena) (tr0 := vs2.tarjan_reach)
                                                    (F := Eq (h2.At hp) ⋆
                                                      ArrSet h2 collectRestArTr vs2 ⋆ R)
                                                    (by change (h0.cur_vars <<< 1#64).toNat ≤ _
                                                        rw [hnlits, htr2_len, hmv2]; omega)
                                                    (by rw [htr2_len, hmv2]
                                                        unfold dimacsBound at hmv0; omega)
                                                    hbd_c
                                                    (by rw [har2_len, hac2]
                                                        unfold dimacsBound at hac0; omega)
                                                    (by framecalc using hm2_at)
                                                    (fun tr_k m_k htrk_l hmk => ?_)
                                                  exact hJcnt () m_k ⟨tr_k, htrk_l.trans htr2_len,
                                                    collect_merge_ar_tr
                                                      (by rw [har2_ptr, htr2_ptr]
                                                          framecalc using hmk)⟩
                                            · ftactic =>
                                                have hvs_id : { vs2 with
                                                    tarjan_reach := vs2.tarjan_reach } = vs2 := by
                                                  cases vs2; rfl
                                                exact ⟨vs2.tarjan_reach,
                                                  hinv2.lens .tarjan_reach (by decide),
                                                  by rw [hvs_id]; exact hm2'⟩
                                    · ftactic => exact ⟨h2, vs2, hinv2, rfl, hm2'⟩
                        · ftactic =>
                            have hpass1 : (pass + 1#64).toNat = pass.toNat + 1 := by wnf_omega
                            exact hLoop1 (bn2, ap2, pass + 1#64, h2, vs2) m2
                              (by dsimp only; rw [hpass1]; omega)
                              ⟨by rw [hpass1]; omega, hinv2, hm2⟩
                · ftactic => exact collect_mark_viv_wp hinv1 hQ hm1

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
