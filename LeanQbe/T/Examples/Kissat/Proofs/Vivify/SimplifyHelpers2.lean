/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_impl
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-!
# Branch Postcondition & Compaction Helpers for `kissat_vivify_simplify`
(`Proofs.Vivify.SimplifyHelpers2`)

Provides:
1. `ArrSet` carve/merge helper for `[.arena, .values] ⊆ vivSimplifyArrs`.
2. Pure `vivSimpKept` compaction list specification, step lemmas, and level-0 entailment.
3. Branch postcondition builders (`early_sat`, `nsz0`, `nsz1`, `nsz2`, `shrink`).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`framecalc.check = true`, `framecalc.canonAddr = true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. `ArrSet` Carve / Merge for Simplify -/

public abbrev vivSimpRemArrs : List ArrayFieldTag :=
  vivSimplifyArrs.filter (· ∉ [.arena, .values])

public theorem viv_simplify_carve_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h vivSimplifyArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
       ArrSet h vivSimpRemArrs vs) := by
  rw [ArrSet.carve (h := h) (as := vivSimplifyArrs) (vs := vs) [.arena, .values]
    (by decide) vivSimplifyArrs_nodup (by decide)]
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

public theorem viv_simplify_merge_of_carved {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ ArrSet h vivSimpRemArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h vivSimplifyArrs vs ⋆ R) m := by
  rw [viv_simplify_carve_eq]
  simpa only [sep_assoc] using hm

public theorem viv_simplify_carve_mem {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivSimplifyArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i8) h.values vs.values ⋆ ArrSet h vivSimpRemArrs vs ⋆ R) m := by
  rw [viv_simplify_carve_eq] at hm
  simpa only [sep_assoc] using hm

/-! ## 2. Pure Compaction Sequence `vivSimpKept` -/

@[expose] public def vivSimpKept (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (cref i : Nat) : List (BitVec 32) :=
  ((List.range i).map (fun j => ar[cref + 3 + j]?.getD 0#32)).filter
    fun lit => decide (vals[lit.toNat]?.getD 0#8 = 0#8)

public theorem vivSimpKept_zero (ar : List (BitVec 32)) (vals : List (BitVec 8)) (cref : Nat) :
    vivSimpKept ar vals cref 0 = [] := rfl

public theorem vivSimpKept_succ (ar : List (BitVec 32)) (vals : List (BitVec 8)) (cref i : Nat) :
    vivSimpKept ar vals cref (i + 1) =
      if vals[(ar[cref + 3 + i]?.getD 0#32).toNat]?.getD 0#8 = 0#8
      then vivSimpKept ar vals cref i ++ [ar[cref + 3 + i]?.getD 0#32]
      else vivSimpKept ar vals cref i := by
  unfold vivSimpKept
  rw [List.range_succ, List.map_append, List.filter_append]
  simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
    decide_eq_true_eq]
  split <;> simp

public theorem vivSimpKept_length_le (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (cref i : Nat) :
    (vivSimpKept ar vals cref i).length ≤ i := by
  unfold vivSimpKept
  have h1 := List.length_filter_le (fun lit => decide (vals[lit.toNat]?.getD 0#8 = 0#8))
    ((List.range i).map fun j => ar[cref + 3 + j]?.getD 0#32)
  rw [List.length_map, List.length_range] at h1
  exact h1

public theorem viv_slice_eq_range_map {ar : List (BitVec 32)} {cref sz : Nat}
    (hsz : arenaClauseSize ar cref = sz) (hbd : cref + 3 + sz ≤ ar.length) :
    arenaClauseLits ar cref =
      ((List.range sz).map fun j => ar[cref + 3 + j]?.getD 0#32).map BitVec.toNat := by
  unfold arenaClauseLits
  rw [hsz]
  refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
  simp only [List.length_map, List.length_take, List.length_drop] at hj
  have hj_lt : j < sz := by omega
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem viv_filter_map_toNat (vals : List (BitVec 8)) (xs : List (BitVec 32)) :
    (xs.filter fun lit => decide (vals[lit.toNat]?.getD 0#8 = 0#8)).map BitVec.toNat =
      (xs.map BitVec.toNat).filter fun q => decide (vals[q]?.getD 0#8 = 0#8) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons]
    cases decide (vals[x.toNat]?.getD 0#8 = 0#8) <;> simp [ih]

public theorem vivSimpKept_props {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {cref : Nat}
    (hcw : CoreWitnessInv F0 F_cur h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hl0 : h.cur_level = 0#64) (hal : h.arena_len.toNat ≤ vs.arena.length)
    (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hgarb : arenaClauseGarb vs.arena cref = false)
    (hne1 : ∀ j < arenaClauseSize vs.arena cref,
      vs.values[(vs.arena[cref + 3 + j]?.getD 0#32).toNat]?.getD 0#8 ≠ 1#8) :
    let kept := vivSimpKept vs.arena vs.values cref (arenaClauseSize vs.arena cref)
    (cnfOfClauses F_cur).EntailsClause (cnfClause (kept.map BitVec.toNat)) ∧
      ((kept.map BitVec.toNat).map (· / 2)).Nodup ∧
      (∀ q ∈ kept.map BitVec.toNat, q < 2 * h.cur_vars.toNat) ∧
      (∀ lit ∈ kept, lit.toNat < 2 * h.cur_vars.toNat) ∧
      (kept = [] → (cnfOfClauses F_cur).Unsat ∧ F0.Unsat) := by
  intro kept
  have hwf := hcw.arena.refs_wf cref href
  have hbd : cref + 3 + arenaClauseSize vs.arena cref ≤ vs.arena.length := by
    have := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1; omega
  have hslice := viv_slice_eq_range_map (ar := vs.arena) (cref := cref) rfl hbd
  have hmap : kept.map BitVec.toNat =
      (arenaClauseLits vs.arena cref).filter fun q =>
        decide (vs.values[q]?.getD 0#8 = 0#8) := by
    dsimp only [kept, vivSimpKept]
    rw [viv_filter_map_toNat, ← hslice]
  have hlt_all : ∀ q ∈ arenaClauseLits vs.arena cref, q < 2 * h.cur_vars.toNat :=
    fun q hq => hcw.arena.lits_lt cref href hgarb q hq
  have hne1_all : ∀ q ∈ arenaClauseLits vs.arena cref, vs.values[q]?.getD 0#8 ≠ 1#8 := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := (arenaClauseLits_mem_iff hbd).mp hq
    exact hne1 j hj
  have hent := viv_entails_filtered_lvl0 hcw hl0 (arenaClauseLits vs.arena cref)
    (hcw.arena.entails cref href hgarb) hlt_all hne1_all
  have hbeq : (fun (q : Nat) => vs.values[q]?.getD 0#8 == 0#8) =
      (fun (q : Nat) => decide (vs.values[q]?.getD 0#8 = 0#8)) := by
    funext q; by_cases hv : vs.values[q]?.getD 0#8 = 0#8 <;> simp [hv]
  rw [hbeq, ← hmap] at hent
  have hsub : (kept.map BitVec.toNat).Sublist (arenaClauseLits vs.arena cref) := by
    rw [hmap]; exact List.filter_sublist
  have hnodup_k := viv_sublist_vars_nodup hsub (hnd cref href hgarb)
  have hlt_k : ∀ q ∈ kept.map BitVec.toNat, q < 2 * h.cur_vars.toNat :=
    fun q hq => hlt_all q (hsub.mem hq)
  have hlt_bv : ∀ lit ∈ kept, lit.toNat < 2 * h.cur_vars.toNat :=
    fun lit hl => hlt_k lit.toNat (List.mem_map.mpr ⟨lit, hl, rfl⟩)
  have hnil : kept = [] → (cnfOfClauses F_cur).Unsat ∧ F0.Unsat := by
    intro h0
    rw [h0, List.map_nil] at hent
    exact viv_unsat_of_entails_nil hcw hent
  exact ⟨hent, hnodup_k, hlt_k, hlt_bv, hnil⟩

/-! ## 3. Branch Postcondition Builders for Simplify -/

public theorem viv_clauseTrailOk_set_meta_arena {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hcl : h'.cur_level = h.cur_level)
    (hte : h'.trail_end = h.trail_end) (hinc : h'.inconsistent = h.inconsistent)
    (ar : List (BitVec 32)) :
    ClauseTrailOk F0 F_cur h' { vs with arena := ar } :=
  { ext_sound := by rw [hcv]; exact ht.ext_sound
    inconsistent_sound := by rw [hinc]; exact ht.inconsistent_sound
    cur_level_le := by rw [hcl, hte]; exact ht.cur_level_le
    trail_lits_lt := by rw [hte, hcv]; exact ht.trail_lits_lt
    trail_vars_nodup := by rw [hte]; exact ht.trail_vars_nodup
    vals_domain := by rw [hcv]; exact ht.vals_domain
    vals_true_iff := by rw [hcv, hte]; exact ht.vals_true_iff
    vals_false_iff := by rw [hcv, hte]; exact ht.vals_false_iff
    lvl_le := by rw [hte, hcl]; exact ht.lvl_le
    dec_earliest := by rw [hte]; exact ht.dec_earliest
    levels_inhabited := by rw [hcl, hte]; exact ht.levels_inhabited
    level0_sound := by rw [hte]; exact ht.level0_sound
    trail_pos_inv := by rw [hte]; exact ht.trail_pos_inv
    level0_rsn_none := by rw [hte]; exact ht.level0_rsn_none
    frame_trail_lt := by rw [hcl, hte]; exact ht.frame_trail_lt
    frame_trail_mono := by rw [hcl]; exact ht.frame_trail_mono
    frame_trail_before_lt := by rw [hcl]; exact ht.frame_trail_before_lt }

public theorem viv_simplify_early_sat_post
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h_unw : FullHdr} {vs0 vs_unw : ArrVals}
    {cref : BitVec 32} {hp : BitVec 64} {R : Mem 64 → Prop} {Q : Post [i64]}
    {ag' ni nr : BitVec 64} {m' : Mem 64}
    (hb0 : DenseHdrBounds h_unw) (hlen0 : ArrLensOk h_unw vivSimplifyArrs vs_unw)
    (hcw0 : CoreWitnessInv F0 F_cur h_unw vs_unw)
    (hnd0 : ArenaVarsNodup h_unw.arena_len.toNat vs_unw.arena)
    (hcfg0 : h0.CfgEq h_unw) (hl0 : h_unw.cur_level = 0#64) (hdm : h_unw.dense_mode = 0#64)
    (hcv_eq : h_unw.cur_vars = h0.cur_vars) (hal_eq : h_unw.arena_len = h0.arena_len)
    (hpr_eq : h_unw.probing = h0.probing) (hfl_eq : h_unw.fuel = h0.fuel)
    (htl_eq : h_unw.tmp_len = h0.tmp_len) (hmcl_eq : h_unw.min_clr_len = h0.min_clr_len)
    (hext_eq : h_unw.extend_len = h0.extend_len) (hoom_unw : h_unw.oom = 0#64)
    (hdw_unw : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h_unw vs_unw)
    (hrefs_eq : arenaClauseRefs vs_unw.arena h_unw.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun_eq : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs_unw.get a = vs0.get a)
    (href : cref.toNat ∈ arenaClauseRefs vs_unw.arena h_unw.arena_len.toNat)
    (hQ : ∀ r h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m')
    (hm' : (Eq (FullHdr.At (((h_unw.set_arena_garbage ag').set_num_irred ni).set_num_redundant nr)
        hp) ⋆
      ArrSet (((h_unw.set_arena_garbage ag').set_num_irred ni).set_num_redundant nr)
        vivSimplifyArrs
        { vs_unw with
          arena := vs_unw.arena.set cref.toNat (arenaHdr vs_unw.arena cref.toNat ||| 524288#32) } ⋆
      R) m') :
    Q (1#64, PUnit.unit) m' := by
  let h' := ((h_unw.set_arena_garbage ag').set_num_irred ni).set_num_redundant nr
  let ar' := vs_unw.arena.set cref.toNat (arenaHdr vs_unw.arena cref.toNat ||| 524288#32)
  let vs' := { vs_unw with arena := ar' }
  have har_len0 : vs_unw.arena.length = h_unw.arena_cap.toNat := hlen0 .arena (by decide)
  have hal_len : h_unw.arena_len.toNat ≤ vs_unw.arena.length := by
    have := hb0.arena_len_le; omega
  have hmg := arenaClausesInv_markGarb hal_len hcw0.arena href
  have hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena :=
    Forward.arenaVarsNodup_markGarb hal_len hcw0.arena hnd0 href
  have hmw' := viv_modeWatchesInv_with_refs hcw0.watches hdm hmg.1
  have hcfg' : h0.CfgEq h' := hcfg0.trans (by rfl)
  have hb' : DenseHdrBounds h' :=
    viv_denseHdrBounds_of_same hb0 rfl rfl rfl rfl rfl rfl rfl rfl
  have hcap' : h'.arena_cap = h_unw.arena_cap := rfl
  have har'_len : ar'.length = h'.arena_cap.toNat := by
    rw [hcap']; simp only [ar', List.length_set, har_len0]
  have hlen' : ArrLensOk h' vivSimplifyArrs vs' :=
    viv_arrLensOk_set_arena (viv_arrLensOk_set_meta hlen0 (by rfl)) har'_len
  have hcw' := Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h') (vs' := vs')
    hcw0 hl0 rfl hl0 rfl (fun hinc => hcw0.inconsistent_sound hinc)
    rfl rfl rfl rfl rfl rfl hmg.2.1 hmw'
    (Dense.arenaLargeSrchOk_disj_upd hcw0.arena href hcw0.srch_ok hmg.1
      (fun q hq => List.getElem?_set_ne (by rcases hq with h1 | h1 <;> omega))
      (fun hng_c => by
        exfalso
        have hcr_len : cref.toNat < vs_unw.arena.length := by
          have := (hcw0.arena.refs_wf cref.toNat href).1; omega
        have h19 : ((arenaHdr vs_unw.arena cref.toNat ||| 524288#32) &&&
            0x00080000#32) ≠ 0#32 := fun h0 => by
          have hg := congrArg (·.getLsbD 19) h0
          simp at hg
        dsimp only [vs', ar'] at hng_c
        rw [List.getElem?_set_self hcr_len, Option.getD_some] at hng_c
        simp only [bne_eq_false_iff_eq] at hng_c
        exact absurd hng_c h19))
  have hdw' : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h' vs' := by
    intro hdw0
    have hcr_len : cref.toNat < vs_unw.arena.length := by
      have := (hcw0.arena.refs_wf cref.toNat href).1; omega
    have h19 : ((arenaHdr vs_unw.arena cref.toNat ||| 524288#32) &&& 0x00080000#32) ≠ 0#32 :=
      fun h0 => by have hg := congrArg (·.getLsbD 19) h0; simp at hg
    have hgarb_c : arenaClauseGarb ar' cref.toNat = true := by
      unfold arenaClauseGarb arenaHdr; dsimp only [ar']
      rw [List.getElem?_set_self hcr_len, Option.getD_some]; exact bne_iff_ne.mpr h19
    refine viv_denseWatchLargeOk_markGarb_gen (hdw_unw hdw0) rfl rfl rfl
      (fun _ => hoom_unw) hmg.1 (fun _ _ => List.Sublist.refl _) hgarb_c (fun r hr hne => ?_)
    have hwf_r := hcw0.arena.refs_wf r hr
    have hwf_c := hcw0.arena.refs_wf cref.toNat href
    have hdisj := Forward.arenaRefs_disjoint hr href hne
    have hno_r := hwf_r.2.2.1
    have hno_c := hwf_c.2.2.1
    have hsz_r : 2 ≤ arenaClauseSize vs_unw.arena r := by have := hwf_r.2.1; omega
    have hsz_c : 2 ≤ arenaClauseSize vs_unw.arena cref.toNat := by have := hwf_c.2.1; omega
    refine ⟨?_, ?_, ?_⟩
    · unfold arenaClauseGarb arenaHdr; dsimp only [vs', ar']; rw [List.getElem?_set_ne hne.symm]
    · dsimp only [vs', ar']; rw [List.getElem?_set_ne (by rcases hdisj with h | h; omega; omega)]
    · dsimp only [vs', ar']; rw [List.getElem?_set_ne (by rcases hdisj with h | h; omega; omega)]
  exact hQ 1#64 h' vs' m' hcfg' hb' hlen' hcw' hnd' hl0 hdm hcv_eq hal_eq hpr_eq hfl_eq
    htl_eq hmcl_eq hext_eq (fun h00 => False.elim (by cases h00)) hdw'
    (hmg.1.trans hrefs_eq)
    (fun a ha => by
      have : vs'.get a = vs_unw.get a := by
        cases a <;> first | exact False.elim (ha (by decide)) | rfl
      rw [this]; exact hun_eq a ha)
    (Or.inr (Or.inl rfl)) (fun h20 => False.elim (by cases h20))
    (fun h00 => False.elim (by cases h00)) hm'

public theorem viv_simplify_nsz0_post
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {cref : BitVec 32} {hp : BitVec 64} {R : Mem 64 → Prop} {Q : Post [i64]}
    {arL : List (BitVec 32)} {m' : Mem 64}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2)
    (hnd2 : ArenaVarsNodup h2.arena_len.toNat vs2.arena)
    (hcfg2 : h0.CfgEq h2) (hl2 : h2.cur_level = 0#64) (hdm : h2.dense_mode = 0#64)
    (hcv_eq : h2.cur_vars = h0.cur_vars) (hal_eq : h2.arena_len = h0.arena_len)
    (hpr_eq : h2.probing = h0.probing) (hfl_eq : h2.fuel = h0.fuel)
    (htl_eq : h2.tmp_len = h0.tmp_len) (hmcl_eq : h2.min_clr_len = h0.min_clr_len)
    (hext_eq : h2.extend_len = h0.extend_len) (hoom2 : h2.oom = 0#64)
    (hdw2 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs2)
    (hrefs_eq : arenaClauseRefs vs2.arena h2.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun_eq : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
    (har_len : arL.length = vs2.arena.length)
    (hout : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + 0 ≤ q → arL[q]? = vs2.arena[q]?)
    (hunsat : (cnfOfClauses F_cur).Unsat ∧ F0.Unsat)
    (hQ : ∀ r h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m')
    (hm' : (Eq ((h2.set_inconsistent 1#64).At hp) ⋆
      ArrSet (h2.set_inconsistent 1#64) vivSimplifyArrs { vs2 with arena := arL } ⋆ R) m') :
    Q (20#64, PUnit.unit) m' := by
  have har_eq : arL = vs2.arena := by
    apply List.ext_getElem har_len
    intro q hq _
    have hq_o := hout q (by omega)
    rw [List.getElem?_eq_getElem hq, List.getElem?_eq_getElem (by omega)] at hq_o
    exact Option.some.inj hq_o
  subst arL
  have hvs_eq : { vs2 with arena := vs2.arena } = vs2 := by cases vs2; rfl
  rw [hvs_eq] at hm'
  let h' := h2.set_inconsistent 1#64
  have hb' : DenseHdrBounds h' :=
    viv_denseHdrBounds_of_same hb2 rfl rfl rfl rfl rfl rfl rfl rfl
  have hlen' : ArrLensOk h' vivSimplifyArrs vs2 :=
    viv_arrLensOk_set_meta hlen2 (by rfl)
  have hcw' := Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h') (vs' := vs2)
    hcw2 hl2 rfl hl2 rfl (fun _ => hunsat.1) rfl rfl rfl rfl rfl rfl hcw2.arena hcw2.watches
    hcw2.srch_ok
  have hdw' : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h' vs2 := fun hdw0 hdm' l hl => by
    have ⟨hnd, hall⟩ := hdw2 hdw0 hdm l hl
    exact ⟨hnd, fun pr hmem =>
      ⟨(hall pr hmem).1, (hall pr hmem).2.1, fun _ hng => (hall pr hmem).2.2 hoom2 hng⟩⟩
  exact hQ 20#64 h' vs2 m' (hcfg2.trans (by rfl)) hb' hlen' hcw' hnd2 hl2 hdm
    hcv_eq hal_eq hpr_eq hfl_eq htl_eq hmcl_eq hext_eq
    (fun h00 => False.elim (by cases h00)) hdw' hrefs_eq hun_eq
    (Or.inr (Or.inr (Or.inr rfl))) (fun _ => hunsat.2)
    (fun h00 => False.elim (by cases h00)) hm'

public theorem viv_simplify_nsz1_or_2_arena
    {F_cur : List (List Nat)} {h2 : FullHdr} {vs2 : ArrVals} {cref : Nat}
    {arL : List (BitVec 32)}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (ha2 : ArenaClausesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat vs2.arena)
    (hnd2 : ArenaVarsNodup h2.arena_len.toNat vs2.arena)
    (href : cref ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (har_len : arL.length = vs2.arena.length)
    (hout : ∀ q, q < cref + 3 ∨ cref + 3 + arenaClauseSize vs2.arena cref ≤ q →
      arL[q]? = vs2.arena[q]?) :
    let ar_g := arL.set cref (arenaHdr vs2.arena cref ||| 524288#32)
    arenaClauseRefs ar_g h2.arena_len.toNat = arenaClauseRefs vs2.arena h2.arena_len.toNat ∧
      ArenaClausesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat ar_g ∧
      ArenaVarsNodup h2.arena_len.toNat ar_g ∧
      ar_g.length = h2.arena_cap.toNat := by
  intro ar_g
  have har_len0 : vs2.arena.length = h2.arena_cap.toNat := hlen2 .arena (by decide)
  have hal_len : h2.arena_len.toNat ≤ vs2.arena.length := by
    have := hb2.arena_len_le; omega
  have hmg := viv_arena_compact_mark_garb hal_len ha2 hnd2 href har_len hout
  have har_cap : ar_g.length = h2.arena_cap.toNat := by
    simp [ar_g, har_len, har_len0]
  exact ⟨hmg.1, hmg.2.1, hmg.2.2.1, har_cap⟩

public theorem viv_simplify_nsz1_or_2_srch
    {F_cur : List (List Nat)} {h2 : FullHdr} {vs2 : ArrVals} {cref : Nat}
    {arL : List (BitVec 32)}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (ha2 : ArenaClausesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat vs2.arena)
    (hnd2 : ArenaVarsNodup h2.arena_len.toNat vs2.arena)
    (hsrch2 : arenaLargeSrchOk (arenaClauseRefs vs2.arena h2.arena_len.toNat) vs2.arena)
    (href : cref ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (har_len : arL.length = vs2.arena.length)
    (hout : ∀ q, q < cref + 3 ∨ cref + 3 + arenaClauseSize vs2.arena cref ≤ q →
      arL[q]? = vs2.arena[q]?) :
    let ar_g := arL.set cref (arenaHdr vs2.arena cref ||| 524288#32)
    arenaLargeSrchOk (arenaClauseRefs ar_g h2.arena_len.toNat) ar_g := by
  intro ar_g
  have har_len0 : vs2.arena.length = h2.arena_cap.toNat := hlen2 .arena (by decide)
  have hal_len : h2.arena_len.toNat ≤ vs2.arena.length := by have := hb2.arena_len_le; omega
  have hwf := ha2.refs_wf cref href
  have hcr_len : cref < arL.length := by omega
  have hrefs : arenaClauseRefs ar_g h2.arena_len.toNat =
      arenaClauseRefs vs2.arena h2.arena_len.toNat :=
    (viv_arena_compact_mark_garb hal_len ha2 hnd2 href har_len hout).1
  refine Dense.arenaLargeSrchOk_disj_upd ha2 href hsrch2 hrefs (fun q hq => by
      dsimp only [ar_g]
      have hne : q ≠ cref := by rcases hq with h | h <;> omega
      rw [List.getElem?_set_ne (Ne.symm hne)]
      exact hout q (by rcases hq with h | h; exact .inl (by omega); exact .inr h))
    (fun hng_c => by
      exfalso
      have h19 : ((arenaHdr vs2.arena cref ||| 524288#32) &&& 0x00080000#32) ≠ 0#32 := fun h0 => by
        have hg := congrArg (·.getLsbD 19) h0
        simp at hg
      dsimp only [ar_g] at hng_c
      rw [List.getElem?_set_self hcr_len, Option.getD_some] at hng_c
      simp only [bne_eq_false_iff_eq] at hng_c
      exact absurd hng_c h19)

public theorem viv_simplify_nsz1_cw_garb
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h2 : FullHdr} {vs2 : ArrVals}
    {ar_g : List (BitVec 32)} {ag' ni nr : BitVec 64}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2) (hl2 : h2.cur_level = 0#64) (hdm : h2.dense_mode = 0#64)
    (hmg_ar : arenaClauseRefs ar_g h2.arena_len.toNat =
      arenaClauseRefs vs2.arena h2.arena_len.toNat ∧
      ArenaClausesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat ar_g ∧
      ArenaVarsNodup h2.arena_len.toNat ar_g ∧
      ar_g.length = h2.arena_cap.toNat)
    (hsrch_g : arenaLargeSrchOk (arenaClauseRefs ar_g h2.arena_len.toNat) ar_g) :
    let h' := ((h2.set_arena_garbage ag').set_num_irred ni).set_num_redundant nr
    let vs' := { vs2 with arena := ar_g }
    DenseHdrBounds h' ∧ ArrLensOk h' vivSimplifyArrs vs' ∧
      CoreWitnessInv F0 F_cur h' vs' ∧ ArenaVarsNodup h'.arena_len.toNat vs'.arena := by
  intro h' vs'
  have hb' : DenseHdrBounds h' :=
    viv_denseHdrBounds_of_same hb2 rfl rfl rfl rfl rfl rfl rfl rfl
  have hlen' : ArrLensOk h' vivSimplifyArrs vs' :=
    viv_arrLensOk_set_arena (viv_arrLensOk_set_meta hlen2 (by rfl)) hmg_ar.2.2.2
  have hmw' := viv_modeWatchesInv_with_refs hcw2.watches hdm hmg_ar.1
  have hcw' := Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h') (vs' := vs')
    hcw2 hl2 rfl hl2 rfl (fun hinc => hcw2.inconsistent_sound hinc)
    rfl rfl rfl rfl rfl rfl hmg_ar.2.1 hmw' hsrch_g
  exact ⟨hb', hlen', hcw', hmg_ar.2.2.1⟩

public theorem viv_simplify_nsz2_cw_garb
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 h3 : FullHdr}
    {vs0 vs2 vs3 : ArrVals} {cref : BitVec 32} {hp : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {r : BitVec 64} {arL ar_g : List (BitVec 32)}
    {ag' ni nr : BitVec 64} {m' : Mem 64}
    (hb3 : DenseHdrBounds h3) (hlen3 : ArrLensOk h3 vivSimplifyArrs vs3)
    (hct3 : ClauseTrailOk F0 F_cur h3 vs3) (hl3 : h3.cur_level = 0#64) (hdm : h3.dense_mode = 0#64)
    (hmw3 : ModeWatchesInv F_cur h3.cur_vars.toNat h3.arena_len.toNat h3.wlen.toNat
      h3.dense_mode vs2.arena vs3.watch_vec vs3.watch_stk)
    (hcfg02 : h0.CfgEq h2) (hcfg23 : h2.CfgEq h3) (hcap32 : h3.arena_cap = h2.arena_cap)
    (hcv3 : h3.cur_vars = h0.cur_vars) (hal3 : h3.arena_len = h0.arena_len)
    (hpr3 : h3.probing = h0.probing) (hfl3 : h3.fuel = h0.fuel)
    (htl3 : h3.tmp_len = h0.tmp_len) (hmcl3 : h3.min_clr_len = h0.min_clr_len)
    (hext3 : h3.extend_len = h0.extend_len)
    (hdw3 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h3 vs3)
    (habs3 : DenseWatchLargeOk h0 vs0 → ∀ l < 2 * h3.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs vs3.watch_stk (watchOff vs3.watch_vec l)
        (watchSize vs3.watch_vec l), pr.2 ≠ cref)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hrefs0 : arenaClauseRefs vs2.arena h2.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun2 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
    (hun3 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs3.get a = vs2.get a)
    (har3_eq : vs3.arena = arL)
    (har_g_eq : ar_g = arL.set cref.toNat (arenaHdr vs2.arena cref.toNat ||| 524288#32))
    (hrefs_L : arenaClauseRefs arL h2.arena_len.toNat =
      arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (ha2 : ArenaClausesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat vs2.arena)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hmg_ar : arenaClauseRefs ar_g h2.arena_len.toNat =
      arenaClauseRefs vs2.arena h2.arena_len.toNat ∧
      ArenaClausesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat ar_g ∧
      ArenaVarsNodup h2.arena_len.toNat ar_g ∧
      ar_g.length = h2.arena_cap.toNat)
    (hsrch_g : arenaLargeSrchOk (arenaClauseRefs ar_g h2.arena_len.toNat) ar_g)
    (hr : r = 1#64 ∨ r = 2#64 ∨ r = 20#64)
    (hr20 : r = 20#64 → F0.Unsat)
    (hQ : ∀ ret h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q ret h' vs' m')
    (hm' : (Eq (FullHdr.At (((h3.set_arena_garbage ag').set_num_irred ni).set_num_redundant nr)
        hp) ⋆
      ArrSet (((h3.set_arena_garbage ag').set_num_irred ni).set_num_redundant nr)
        vivSimplifyArrs { vs3 with arena := ar_g } ⋆ R) m') :
    Q (r, PUnit.unit) m' := by
  let h4 := ((h3.set_arena_garbage ag').set_num_irred ni).set_num_redundant nr
  let vs' := { vs3 with arena := ar_g }
  have hcfg34 : h3.CfgEq h4 := by rfl
  have hcfg' : h0.CfgEq h4 := (hcfg02.trans hcfg23).trans hcfg34
  have hb4 : DenseHdrBounds h4 :=
    viv_denseHdrBounds_of_same hb3 rfl rfl rfl rfl rfl rfl rfl rfl
  have hcap42 : h4.arena_cap = h2.arena_cap := hcap32
  have hlen' : ArrLensOk h4 vivSimplifyArrs vs' :=
    viv_arrLensOk_set_arena (viv_arrLensOk_set_meta hlen3 hcfg34)
      (by rw [hcap42]; exact hmg_ar.2.2.2)
  have har_len_eq : h4.arena_len.toNat = h2.arena_len.toNat := by
    change h3.arena_len.toNat = h2.arena_len.toNat
    rw [hal3, hal2]
  have hcv_eq : h4.cur_vars.toNat = h2.cur_vars.toNat := by
    change h3.cur_vars.toNat = h2.cur_vars.toNat
    rw [hcv3, hcv2]
  have ha4 : ArenaClausesInv F_cur h4.cur_vars.toNat h4.arena_len.toNat ar_g := by
    rw [hcv_eq, har_len_eq]; exact hmg_ar.2.1
  have hnd4 : ArenaVarsNodup h4.arena_len.toNat ar_g := by
    rw [har_len_eq]; exact hmg_ar.2.2.1
  have hmw4 := viv_modeWatchesInv_with_refs hmw3 hdm (by
    change arenaClauseRefs ar_g h3.arena_len.toNat = arenaClauseRefs vs2.arena h3.arena_len.toNat
    have heq : h3.arena_len.toNat = h2.arena_len.toNat := by rw [hal3, hal2]
    rw [heq]; exact hmg_ar.1)
  have hl4 : h4.cur_level = 0#64 := hl3
  have hct4 := viv_clauseTrailOk_set_meta_arena (h' := h4) hct3 rfl rfl rfl rfl ar_g
  have hcw4 := Forward.coreWitnessInv_of_clauseTrailOk_lvl0 (h := h4) (vs := vs')
    hct4 hl4 ha4 hmw4 (har_len_eq ▸ hsrch_g)
  have hrefs_fin : arenaClauseRefs vs'.arena h4.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    calc arenaClauseRefs vs'.arena h4.arena_len.toNat
        = arenaClauseRefs ar_g h2.arena_len.toNat := by
          change arenaClauseRefs ar_g h3.arena_len.toNat = _; rw [hal3, hal2]
      _ = arenaClauseRefs vs2.arena h2.arena_len.toNat := hmg_ar.1
      _ = arenaClauseRefs vs0.arena h0.arena_len.toNat := hrefs0
  have hdw4 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h4 vs' := by
    intro hdw0
    have hrefs32 : arenaClauseRefs vs'.arena h3.arena_len.toNat =
        arenaClauseRefs vs3.arena h3.arena_len.toNat := by
      have har3_len_nat : h3.arena_len.toNat = h2.arena_len.toNat := by
        change h3.arena_len.toNat = h2.arena_len.toNat; rw [hal3, hal2]
      change arenaClauseRefs ar_g h3.arena_len.toNat = arenaClauseRefs vs3.arena h3.arena_len.toNat
      rw [har3_len_nat, har3_eq, hmg_ar.1, hrefs_L]
    have hdw3' : DenseWatchLargeOk h3 vs' :=
      viv_denseWatchLargeOk_of_abs_upd (hdw3 hdw0) rfl rfl hrefs32 (habs3 hdw0)
        fun r hr hne => by
          have har3_len_nat : h3.arena_len.toNat = h2.arena_len.toNat := by
            change h3.arena_len.toNat = h2.arena_len.toNat; rw [hal3, hal2]
          have hr2 : r ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat := by
            rwa [← hrefs_L, ← har3_eq, ← har3_len_nat]
          have hwf_r := ha2.refs_wf r hr2
          have hwf_c := ha2.refs_wf cref.toNat href2
          have hdisj := Forward.arenaRefs_disjoint hr2 href2 hne
          have hno_r := hwf_r.2.2.1
          have hno_c := hwf_c.2.2.1
          have hsz_r : 2 ≤ arenaClauseSize vs2.arena r := by have := hwf_r.2.1; omega
          have hsz_c : 2 ≤ arenaClauseSize vs2.arena cref.toNat := by have := hwf_c.2.1; omega
          have har_g_eq' : ar_g = vs3.arena.set cref.toNat
              (arenaHdr vs2.arena cref.toNat ||| 524288#32) := by
            rw [har_g_eq, har3_eq]
          refine ⟨?_, ?_, ?_⟩
          · unfold arenaClauseGarb arenaHdr; dsimp only [vs']
            rw [har_g_eq', List.getElem?_set_ne hne.symm]
          · dsimp only [vs']
            rw [har_g_eq', List.getElem?_set_ne (by rcases hdisj with h | h; omega; omega)]
          · dsimp only [vs']
            rw [har_g_eq', List.getElem?_set_ne (by rcases hdisj with h | h; omega; omega)]
    exact hdw3'
  exact hQ r h4 vs' m' hcfg' hb4 hlen' hcw4 hnd4 hl3 hdm hcv3 hal3 hpr3 hfl3
    htl3 hmcl3 hext3 (fun h00 => by rcases hr with rfl | rfl | rfl <;> cases h00) hdw4 hrefs_fin
    (fun a ha => by
      have : vs'.get a = vs3.get a := by
        cases a <;> first | exact False.elim (ha (by decide)) | rfl
      rw [this, hun3 a ha, hun2 a ha])
    (by rcases hr with rfl | rfl | rfl <;> simp) hr20
    (fun h00 => by rcases hr with rfl | rfl | rfl <;> cases h00) hm'

public theorem viv_simplify_shrink_cw
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h2 : FullHdr} {vs2 : ArrVals}
    {cref nsz : Nat} {arL ar_final : List (BitVec 32)} {nhdr : BitVec 32}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2) (hnd2 : ArenaVarsNodup h2.arena_len.toNat vs2.arena)
    (hl2 : h2.cur_level = 0#64) (hdm : h2.dense_mode = 0#64)
    (href : cref ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hgarb : arenaClauseGarb vs2.arena cref = false)
    (hnsz3 : 3 ≤ nsz) (hnsz_lt : nsz < arenaClauseSize vs2.arena cref)
    (harL_len : arL.length = vs2.arena.length)
    (houtL : ∀ q, q < cref + 3 ∨ cref + 3 + nsz ≤ q → arL[q]? = vs2.arena[q]?)
    (harf_eq : ar_final = (if arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
      then ((arL.set (cref + 2) (BitVec.ofNat 32 nsz)).set (cref + 1) 2#32).set
        (cref + 3 + arenaClauseSize vs2.arena cref - 1) 4294967295#32
      else (arL.set (cref + 2) (BitVec.ofNat 32 nsz)).set (cref + 1) 2#32).set cref nhdr)
    (hbits : let mid := if arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
               then arenaHdr vs2.arena cref ||| 8388608#32 else arenaHdr vs2.arena cref
             nhdr &&& 524288#32 = mid &&& 524288#32 ∧
               nhdr &&& 8388608#32 = mid &&& 8388608#32 ∧
               nhdr &&& 4194304#32 = mid &&& 4194304#32 ∧
               nhdr &&& 2097152#32 = mid &&& 2097152#32 ∧
               nhdr &&& 16777216#32 = mid &&& 16777216#32)
    (hlits_lt : ∀ l ∈ arenaClauseLits ar_final cref, l < 2 * h2.cur_vars.toNat)
    (hlits_nd : (List.map (· / 2) (arenaClauseLits ar_final cref)).Nodup)
    (hlits_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar_final cref))) :
    let vs' := { vs2 with arena := ar_final }
    ArrLensOk h2 vivSimplifyArrs vs' ∧
      CoreWitnessInv F0 F_cur h2 vs' ∧
      ArenaVarsNodup h2.arena_len.toNat ar_final ∧
      arenaClauseRefs ar_final h2.arena_len.toNat = arenaClauseRefs vs2.arena h2.arena_len.toNat ∧
      cref ∈ arenaClauseRefs ar_final h2.arena_len.toNat ∧
      arenaClauseGarb ar_final cref = false := by
  intro vs'
  have hwf := hcw2.arena.refs_wf cref href
  have har2_cap : vs2.arena.length = h2.arena_cap.toNat := hlen2 .arena (by decide)
  have hal_len : h2.arena_len.toNat ≤ vs2.arena.length := by
    have := hb2.arena_len_le; omega
  have hal_bd : h2.arena_len.toNat < 2 ^ 32 := by
    have := hb2.arena_len_le; have := hb2.arena_cap_lt; unfold dimacsBound at *; omega
  have hnxt_le : cref + 3 + arenaClauseSize vs2.arena cref ≤ vs2.arena.length := by
    have := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1; omega
  let ar_pre := if arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
    then ((arL.set (cref + 2) (BitVec.ofNat 32 nsz)).set (cref + 1) 2#32).set
      (cref + 3 + arenaClauseSize vs2.arena cref - 1) 4294967295#32
    else (arL.set (cref + 2) (BitVec.ofNat 32 nsz)).set (cref + 1) 2#32
  have hpre_len : ar_pre.length = vs2.arena.length := by
    dsimp only [ar_pre]
    by_cases h0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]; simp only [List.length_set, harL_len]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]; simp only [List.length_set, harL_len]
  have hlen' : ar_final.length = vs2.arena.length := by
    rw [harf_eq]
    by_cases h0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]; simp only [List.length_set, harL_len]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]; simp only [List.length_set, harL_len]
  have hcref_lt : cref < ar_pre.length := by omega
  have hhdr_eq : ar_final[cref]? = some nhdr := by
    rw [harf_eq, List.getElem?_set_self hcref_lt]
  have hsz' : ar_final[cref + 2]? = some (BitVec.ofNat 32 nsz) := by
    rw [harf_eq, List.getElem?_set_ne (by omega)]
    split
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by simp [harL_len]; omega)]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [harL_len]; omega)]
  have horig_ne : ∀ i, cref + 3 + nsz ≤ i → i < cref + 3 + arenaClauseSize vs2.arena cref →
      vs2.arena[i]?.getD 4294967295#32 ≠ 4294967295#32 := by
    intro i hi1 hi2 heq
    have hlt_cv : (vs2.arena[i]?.getD 0#32).toNat < 2 * h2.cur_vars.toNat := by
      have hj : i - (cref + 3) < arenaClauseSize vs2.arena cref := by omega
      have hmem : (vs2.arena[i]?.getD 0#32).toNat ∈ arenaClauseLits vs2.arena cref := by
        refine (arenaClauseLits_mem_iff hnxt_le).mpr ⟨i - (cref + 3), hj, ?_⟩
        have : cref + 3 + (i - (cref + 3)) = i := by omega
        rw [this]
      exact hcw2.arena.lits_lt cref href hgarb _ hmem
    have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
    have hi_lt : i < vs2.arena.length := by omega
    rw [List.getElem?_eq_getElem hi_lt, Option.getD_some] at heq hlt_cv
    rw [heq, hff] at hlt_cv
    have := hb2.cur_vars_le; have := hb2.max_vars_lt; unfold dimacsBound at *; omega
  have hshrk0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32 →
      ar_final[cref + 3 + arenaClauseSize vs2.arena cref - 1]? = some 4294967295#32 ∧
      ∀ i, cref + 3 + nsz ≤ i → i < cref + 3 + arenaClauseSize vs2.arena cref - 1 →
        ar_final[i]?.getD 4294967295#32 ≠ 4294967295#32 := by
    intro h0
    rw [harf_eq]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    refine ⟨?_, fun i hi1 hi2 => ?_⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [harL_len]; omega)]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), houtL i (Or.inr hi1)]
      exact horig_ne i hi1 (by omega)
  have hshrk1 : arenaHdr vs2.arena cref &&& 8388608#32 ≠ 0#32 →
      ∀ i, cref + 3 + nsz ≤ i → i < cref + 3 + arenaClauseSize vs2.arena cref →
        ar_final[i]?.getD 4294967295#32 ≠ 4294967295#32 := by
    intro h1 i hi1 hi2
    rw [harf_eq]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), houtL i (Or.inr hi1)]
    exact horig_ne i hi1 hi2
  have hout : ∀ i, i < cref ∨ cref + 3 + arenaClauseSize vs2.arena cref ≤ i →
      ar_final[i]? = vs2.arena[i]? := by
    intro i hi
    rw [harf_eq]
    rw [List.getElem?_set_ne (by omega)]
    split
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]
      exact houtL i (by omega)
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact houtL i (by omega)
  have hinv := viv_shrink_glue_inv hal_len hal_bd hlen' hcw2.arena hnd2 href hnsz3 hnsz_lt
    nhdr hhdr_eq hbits hsz' hshrk0 hshrk1 hout hlits_lt hlits_nd hlits_ent
  have hmw' := viv_modeWatchesInv_with_refs hcw2.watches hdm hinv.2.2
  have hsrch' : arenaLargeSrchOk (arenaClauseRefs ar_final h2.arena_len.toNat) ar_final := by
    have hsrch_c : ar_final[cref + 1]? = some 2#32 := by
      rw [harf_eq, List.getElem?_set_ne (by omega)]
      split
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [harL_len]; omega)]
      · rw [List.getElem?_set_self (by simp [harL_len]; omega)]
    have hnsz32 : nsz < 2 ^ 32 := by
      have : (vs2.arena[cref + 2]?.getD 0#32).toNat < 2 ^ 32 :=
        (vs2.arena[cref + 2]?.getD 0#32).isLt
      unfold arenaClauseSize at hnsz_lt; omega
    exact Dense.arenaLargeSrchOk_disj_upd hcw2.arena href hcw2.srch_ok hinv.2.2
      (fun q hq => hout q (by rcases hq with h | h <;> omega))
      (fun _ => by
        rw [hsrch_c, hsz', Option.getD_some, Option.getD_some,
          show (2#32 : BitVec 32).toNat = 2 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnsz32]
        omega)
  have hcw' := Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h2) (vs' := vs')
    hcw2 hl2 rfl hl2 rfl (fun hinc => hcw2.inconsistent_sound hinc)
    rfl rfl rfl rfl rfl rfl hinv.1 hmw' hsrch'
  have hlen_vs' : ArrLensOk h2 vivSimplifyArrs vs' :=
    viv_arrLensOk_set_arena hlen2 (by rw [hlen', har2_cap])
  have href' : cref ∈ arenaClauseRefs ar_final h2.arena_len.toNat := by
    rw [hinv.2.2]; exact href
  have hgarb' : arenaClauseGarb ar_final cref = false := by
    unfold arenaClauseGarb arenaHdr
    rw [hhdr_eq, Option.getD_some]
    have hmid_g : (if arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
        then arenaHdr vs2.arena cref ||| 8388608#32 else arenaHdr vs2.arena cref) &&&
        524288#32 = 0#32 := by
      have hg0 : arenaHdr vs2.arena cref &&& 524288#32 = 0#32 := by
        unfold arenaClauseGarb at hgarb; simpa using hgarb
      split
      · rw [(viv_bv32_bit_disj _ 524288#32 8388608#32 (by decide)).1, hg0]
      · exact hg0
    rw [hbits.1, hmid_g]
    rfl
  exact ⟨hlen_vs', hcw', hinv.2.1, hinv.2.2, href', hgarb'⟩

public theorem viv_simplify_shrink_post
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 h_end : FullHdr}
    {vs0 vs2 vs_end : ArrVals} {cref : BitVec 32} {hp : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {r : BitVec 64} {m' : Mem 64}
    (hb_end : DenseHdrBounds h_end) (hlen_end : ArrLensOk h_end vivSimplifyArrs vs_end)
    (hcw_end : CoreWitnessInv F0 F_cur h_end vs_end)
    (hnd_end : ArenaVarsNodup h_end.arena_len.toNat vs_end.arena)
    (hcfg02 : h0.CfgEq h2) (hcfg2e : h2.CfgEq h_end)
    (hl_end : h_end.cur_level = 0#64) (hdm_end : h_end.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len)
    (hcve : h_end.cur_vars = h2.cur_vars) (hale : h_end.arena_len = h2.arena_len)
    (hpre : h_end.probing = h2.probing) (hfle : h_end.fuel = h2.fuel)
    (htle : h_end.tmp_len = h2.tmp_len) (hmcle : h_end.min_clr_len = h2.min_clr_len)
    (hexte : h_end.extend_len = h2.extend_len)
    (hoom0 : r = 0#64 → h_end.oom = 0#64)
    (hdwe : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h_end vs_end)
    (hrefs_eq : arenaClauseRefs vs_end.arena h_end.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun2 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
    (hune : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs_end.get a = vs2.get a)
    (hr : r = 0#64 ∨ r = 2#64)
    (hr0 : r = 0#64 → cref.toNat ∈ arenaClauseRefs vs_end.arena h_end.arena_len.toNat ∧
      arenaClauseGarb vs_end.arena cref.toNat = false)
    (hQ : ∀ ret h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q ret h' vs' m')
    (hm' : (Eq (h_end.At hp) ⋆ ArrSet h_end vivSimplifyArrs vs_end ⋆ R) m') :
    Q (r, PUnit.unit) m' := by
  exact hQ r h_end vs_end m' (hcfg02.trans hcfg2e) hb_end hlen_end hcw_end hnd_end
    hl_end hdm_end (hcve.trans hcv2) (hale.trans hal2) (hpre.trans hpr2) (hfle.trans hfl2)
    (htle.trans htl2) (hmcle.trans hmcl2) (hexte.trans hext2) hoom0 hdwe
    hrefs_eq (fun a ha => (hune a ha).trans (hun2 a ha))
    (by rcases hr with rfl | rfl <;> simp)
    (fun h20 => by rcases hr with rfl | rfl <;> cases h20)
    hr0 hm'

/-! ## 4. Shared WP Helper Lifts for `kissat_vivify_simplify` -/

public theorem viv_arrVals_set_watches_ne (vs : ArrVals) (wv ws : List (BitVec 32))
    {a : ArrayFieldTag} (ha : a ∉ vivSimplifyArrs) :
    ({ vs with watch_vec := wv, watch_stk := ws } : ArrVals).get a = vs.get a := by
  have h1 : a ≠ .watch_vec := fun h => ha (h ▸ by decide)
  have h2 : a ≠ .watch_stk := fun h => ha (h ▸ by decide)
  cases a <;> first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | rfl

public theorem viv_unwatch_two_wp {Γ : Env}
    (hUnwatch : Γ.Has "kissat_unwatch_large" unwatchLargeSpec)
    {hp : BitVec 64} {cref : BitVec 32} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} {R : Mem 64 → Prop} {m0 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    {after : Tup Val [] → Expr Val Cont [i64]}
    (hb0 : DenseHdrBounds h0) (hlen0 : ArrLensOk h0 vivSimplifyArrs vs0)
    (ha0 : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena)
    (hmw0 : ModeWatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      h0.dense_mode vs0.arena vs0.watch_vec vs0.watch_stk)
    (hdm0 : h0.dense_mode = 0#64) (hoom0 : h0.oom = 0#64)
    (href0 : cref.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hgarb0 : arenaClauseGarb vs0.arena cref.toNat = false)
    (hcref3 : cref.toNat + 3 < vs0.arena.length)
    (hcref4 : cref.toNat + 4 < vs0.arena.length)
    (hcref_bd : cref.toNat + 4 < 2 * dimacsBound)
    (hm0c : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena vs0.arena ⋆
      array (t := i8) h0.values vs0.values ⋆ ArrSet h0 vivSimpRemArrs vs0 ⋆ R) m0)
    (hK : ∀ wus2 wv2 ws2 m2,
      h0.CfgEq (h0.set_wusable wus2) →
      DenseHdrBounds (h0.set_wusable wus2) →
      ArrLensOk (h0.set_wusable wus2) vivSimplifyArrs
        { vs0 with watch_vec := wv2, watch_stk := ws2 } →
      ModeWatchesInv F_cur (h0.set_wusable wus2).cur_vars.toNat
        (h0.set_wusable wus2).arena_len.toNat (h0.set_wusable wus2).wlen.toNat
        (h0.set_wusable wus2).dense_mode
        { vs0 with watch_vec := wv2, watch_stk := ws2 }.arena wv2 ws2 →
      (DenseWatchLargeOk h0 vs0 →
        DenseWatchLargeOk (h0.set_wusable wus2) { vs0 with watch_vec := wv2, watch_stk := ws2 } ∧
        ∀ l < 2 * (h0.set_wusable wus2).cur_vars.toNat,
          ∀ pr ∈ arenaWatchLargePairs ws2 (watchOff wv2 l) (watchSize wv2 l), pr.2 ≠ cref) →
      (Eq ((h0.set_wusable wus2).At hp) ⋆
        ArrSet (h0.set_wusable wus2) vivSimplifyArrs
          { vs0 with watch_vec := wv2, watch_stk := ws2 } ⋆ R) m2 →
      wp Γ Q X (after PUnit.unit) m2) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
        (Arg.var hp, Arg.var (vs0.arena[cref.toNat + 3]'hcref3), Arg.var cref, PUnit.unit)
        fun _ =>
        Expr.let_
          { sig := [Ty.bits 32], code := OpCode.zext 32 64,
            args := (Arg.var cref, PUnit.unit) } fun p =>
        Expr.let_
          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
            args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
        Expr.let_
          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
            args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
        Expr.let_
          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
            args := (Arg.var h0.arena, Arg.var p.fst, PUnit.unit) } fun p =>
        Expr.load (Ty.bits 32) (Arg.var p.fst) fun ld =>
        Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_unwatch_large"
          (Arg.var hp, Arg.var ld, Arg.var cref, PUnit.unit) after) m0 := by
  have hm_m := viv_simplify_merge_of_carved hm0c
  have hwf0 := ha0.refs_wf cref.toNat href0
  have hbd_ar : cref.toNat + 3 + arenaClauseSize vs0.arena cref.toNat ≤ vs0.arena.length := by
    have := hb0.arena_len_le
    have har0_len : vs0.arena.length = h0.arena_cap.toNat := hlen0 .arena (by decide)
    exact Nat.le_trans hwf0.2.2.1 (Nat.le_trans hwf0.2.2.2.1 (by omega))
  have hl0_lt : (vs0.arena[cref.toNat + 3]'hcref3).toNat < 2 * h0.cur_vars.toNat := by
    refine ha0.lits_lt cref.toNat href0 hgarb0 _
      ((arenaClauseLits_mem_iff hbd_ar).mpr ⟨0, by omega, ?_⟩)
    rw [List.getElem?_eq_getElem hcref3]; rfl
  have hl1_lt : (vs0.arena[cref.toNat + 4]'hcref4).toNat < 2 * h0.cur_vars.toNat := by
    refine ha0.lits_lt cref.toNat href0 hgarb0 _
      ((arenaClauseLits_mem_iff hbd_ar).mpr ⟨1, by omega, ?_⟩)
    rw [List.getElem?_eq_getElem hcref4]; rfl
  have hal30 : h0.arena_len.toNat < 2 ^ 30 := by
    have := hb0.arena_len_le; have := hb0.arena_cap_lt; unfold dimacsBound at *; omega
  have hcr30 : (cref &&& 0xC0000000#32) = 0#32 :=
    viv_bv32_bit30_31_zero_of_lt (by unfold dimacsBound at hcref_bd; omega)
  have hwat0 : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk := by
    simpa [ModeWatchesInv, hdm0] using hmw0
  refine viv_unwatch_one_wp hUnwatch vivSimplifyArrs_nodup (by decide)
    hb0 hlen0 hmw0 hm_m ?_
  intro wus1 wv1 ws1 m1 _ hb1 hlen1 hmw1 hsub1_fn habs1_fn hm1
  have hcref_idx4 : ((BitVec.setWidth 64 cref + 4#64) * 4#64).toNat / 4 = cref.toNat + 4 := by
    unfold dimacsBound at *; grind (instances := 0)
  have hm1c := viv_simplify_carve_mem hm1
  clear hm1
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm1m := viv_simplify_merge_of_carved hm1c
      clear hm1c
      refine viv_unwatch_one_wp hUnwatch vivSimplifyArrs_nodup (by decide)
        hb1 hlen1 hmw1 hm1m ?_
      intro wus2 wv2 ws2 m2 _ hb2 hlen2 hmw2 hsub2_fn habs2_fn hm2
      have hdw_abs : DenseWatchLargeOk h0 vs0 →
          DenseWatchLargeOk (h0.set_wusable wus2) { vs0 with watch_vec := wv2, watch_stk := ws2 } ∧
          ∀ l < 2 * (h0.set_wusable wus2).cur_vars.toNat,
            ∀ pr ∈ arenaWatchLargePairs ws2 (watchOff wv2 l) (watchSize wv2 l), pr.2 ≠ cref := by
        intro hdw0
        have hsub1 := hsub1_fn hdm0 F_cur h0.arena_len.toNat vs0.arena hal30 hwat0
        have habs1 := habs1_fn hl0_lt hcr30 hdm0 F_cur h0.arena_len.toNat vs0.arena hal30 hwat0
          (hdw0 hdm0 _ hl0_lt).1
        have hwat1 : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
            vs0.arena wv1 ws1 := by
          change ModeWatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
            h0.dense_mode vs0.arena wv1 ws1 at hmw1
          simp only [ModeWatchesInv, hdm0, ↓reduceIte] at hmw1; exact hmw1
        have hsub2 := hsub2_fn hdm0 F_cur h0.arena_len.toNat vs0.arena hal30 hwat1
        have hnd1 : ((arenaWatchLargePairs ws1 (watchOff wv1
            (vs0.arena[cref.toNat + 4]'hcref4).toNat)
            (watchSize wv1 (vs0.arena[cref.toNat + 4]'hcref4).toNat)).map (·.2.toNat)).Nodup :=
          ((hsub1 _ hl1_lt).map _).nodup (hdw0 hdm0 _ hl1_lt).1
        have habs2 := habs2_fn hl1_lt hcr30 hdm0 F_cur h0.arena_len.toNat vs0.arena hal30 hwat1 hnd1
        exact viv_denseWatchLargeOk_unwatch_two (h2 := h0.set_wusable wus2)
          (vs2 := { vs0 with watch_vec := wv2, watch_stk := ws2 })
          hdw0 hdm0 hoom0 hgarb0 hl0_lt hl1_lt
          (by rw [List.getElem?_eq_getElem hcref3]; rfl)
          (by rw [List.getElem?_eq_getElem hcref4]; rfl)
          hsub1 habs1 hsub2 habs2 rfl rfl rfl hdm0
      exact hK wus2 wv2 ws2 m2 rfl hb2 hlen2 hmw2 hdw_abs hm2

public theorem viv_simplify_nsz1_wp {Γ : Env}
    (hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h3 : FullHdr} {vs0 vs3 : ArrVals}
    {cref hdr0 : BitVec 32} {hp : BitVec 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64}
    (hb3 : DenseHdrBounds h3) (hlen3 : ArrLensOk h3 vivSimplifyArrs vs3)
    (hcw3 : CoreWitnessInv F0 F_cur h3 vs3) (hnd3 : ArenaVarsNodup h3.arena_len.toNat vs3.arena)
    (hcfg03 : h0.CfgEq h3) (hl3 : h3.cur_level = 0#64) (hdm3 : h3.dense_mode = 0#64)
    (hcv3 : h3.cur_vars = h0.cur_vars) (hal3 : h3.arena_len = h0.arena_len)
    (hpr3 : h3.probing = h0.probing) (hfl3 : h3.fuel = h0.fuel)
    (htl3 : h3.tmp_len = h0.tmp_len) (hmcl3 : h3.min_clr_len = h0.min_clr_len)
    (hext3 : h3.extend_len = h0.extend_len)
    (hdw3 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h3 vs3)
    (hrefs3 : arenaClauseRefs vs3.arena h3.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun3 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs3.get a = vs0.get a)
    (hcref3_lt : cref.toNat + 3 < vs3.arena.length)
    (hcref3_bd : cref.toNat + 3 < 2 * dimacsBound)
    (hlit_lt : (vs3.arena[cref.toNat + 3]'hcref3_lt).toNat < 2 * h3.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs3.arena[cref.toNat + 3]'hcref3_lt).toNat]))
    (hQ : ∀ r h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m')
    {ar_ptr : BitVec 64} (har_ptr : h3.arena = ar_ptr)
    (hm : (Eq (h3.At hp) ⋆ ArrSet h3 vivSimplifyArrs vs3 ⋆ R) m) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          Expr.group (sig := [[i64]])
            (fun _ => Blocks.cons (fun p => Expr.ret (Arg.var p.fst, PUnit.unit))
              Blocks.nil) fun Js =>
          Expr.let_
            { sig := [Ty.bits 32], code := OpCode.zext 32 64,
              args := (Arg.var cref, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var p.fst, Arg.imm 3, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
              args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
          Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
          Expr.load (Ty.bits 32) (Arg.var p.fst) fun ld =>
          Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "kissat_assign_unit"
            (Arg.var hp, Arg.var ld, PUnit.unit) fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, PUnit.unit))
            (Expr.jump Js.fst (Arg.imm 20, PUnit.unit))) Blocks.nil)
        fun Js => vivDecrRedIrredExpr hp hdr0 Js.fst) m := by
  rw [← har_ptr]
  refine wp_join_group (ts := []) (fun _ m_f => ∃ ni nr : BitVec 64,
    (Eq (FullHdr.At ((h3.set_num_irred ni).set_num_redundant nr) hp) ⋆
      ArrSet ((h3.set_num_irred ni).set_num_redundant nr) vivSimplifyArrs vs3 ⋆ R) m_f) ?_ ?_
  · intro _ _ m_f ⟨ni, nr, hm_f⟩
    rw [Blocks.get_here]
    let h4 := (h3.set_num_irred ni).set_num_redundant nr
    have hcfg34 : h3.CfgEq h4 := by rfl
    have hb4 : DenseHdrBounds h4 := viv_denseHdrBounds_of_same hb3 rfl rfl rfl rfl rfl rfl rfl rfl
    have hlen4 : ArrLensOk h4 vivSimplifyArrs vs3 := viv_arrLensOk_set_meta hlen3 hcfg34
    have hmw4 := viv_modeWatchesInv_with_refs hcw3.watches hdm3 rfl
    have hcw4 := Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h4) (vs' := vs3)
      hcw3 hl3 rfl hl3 rfl (fun hinc => hcw3.inconsistent_sound hinc)
      rfl rfl rfl rfl rfl rfl hcw3.arena hmw4 hcw3.srch_ok
    have hidx3 : ((BitVec.setWidth 64 cref + 3#64) * 4#64).toNat / 4 = cref.toNat + 3 := by
      unfold dimacsBound at *; grind (instances := 0)
    change (Eq (h4.At hp) ⋆ ArrSet h4 vivSimplifyArrs vs3 ⋆ R) m_f at hm_f
    have hm_fc := viv_simplify_carve_mem hm_f
    clear hm_f
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [i64]) (fun (r, ()) m5 => ∃ h5 vs5,
          h4.CfgEq h5 ∧ DenseHdrBounds h5 ∧ ArrLensOk h5 vivSimplifyArrs vs5 ∧
          CoreWitnessInv F0 F_cur h5 vs5 ∧ h5.cur_level = 0#64 ∧
          h5.dense_mode = h4.dense_mode ∧ h5.cur_vars = h4.cur_vars ∧
          h5.arena_len = h4.arena_len ∧ h5.probing = h4.probing ∧ h5.fuel = h4.fuel ∧
          h5.tmp_len = h4.tmp_len ∧ h5.min_clr_len = h4.min_clr_len ∧
          h5.extend_len = h4.extend_len ∧
          (DenseWatchLargeOk h4 vs3 → DenseWatchLargeOk h5 vs5) ∧
          vs5.arena = vs3.arena ∧ (∀ a, a ∉ vivSimplifyArrs → vs5.get a = vs3.get a) ∧
          (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat) ∧
          (Eq (h5.At hp) ⋆ ArrSet h5 vivSimplifyArrs vs5 ⋆ R) m5) ?_ ?_
        · intro _ (r, ()) m5 ⟨h5, vs5, hcfg45, hb5, hlen5, hcw5, hl5, hdm5, hcv5, hal5,
            hpr5, hfl5, htl5, hmcl5, hext5, hdw5, har5, hun5, hr, hr20, hm5⟩
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              have hnd5 : ArenaVarsNodup h5.arena_len.toNat vs5.arena := by
                rw [har5, hal5]; exact hnd3
              have hrefs5 : arenaClauseRefs vs5.arena h5.arena_len.toNat =
                  arenaClauseRefs vs0.arena h0.arena_len.toNat := by
                rw [har5, hal5, show h4.arena_len = h3.arena_len from rfl]; exact hrefs3
              exact hQ r h5 vs5 m5 ((hcfg45.trans hcfg34).trans hcfg03) hb5 hlen5 hcw5 hnd5
                hl5 (hdm5.trans hdm3) (hcv5.trans hcv3) (hal5.trans hal3) (hpr5.trans hpr3)
                (hfl5.trans hfl3) (htl5.trans htl3) (hmcl5.trans hmcl3) (hext5.trans hext3)
                (fun h00 => by rcases hr with rfl | rfl <;> cases h00)
                (fun hdw0 => hdw5 (hdw3 hdw0))
                hrefs5 (fun a ha => (hun5 a ha).trans (hun3 a ha))
                (by rcases hr with rfl | rfl <;> simp) hr20
                (fun h00 => by rcases hr with rfl | rfl <;> cases h00) hm5
        · intro Js2 hJs2
          dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              have hm4 := viv_simplify_merge_of_carved hm_fc
              clear hm_fc
              refine viv_assign_unit_call_wp hUnit vivSimplifyArrs_nodup (by decide)
                hb4 hlen4 hcw4 hl3 hlit_lt hent hm4 ?_
              intro ok h5 vs5 m5 hcfg45 hb5 hlen5 hcw5 hl5 hdm5 hcv5 hal5 hpr5 hfl5
                htl5 hmcl5 hext5 _ hdw5 har5 hun5 hfail hm5
              cases ok
              · sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact ⟨h5, vs5, hcfg45, hb5, hlen5, hcw5, hl5, hdm5,
                      hcv5, hal5, hpr5, hfl5, htl5, hmcl5, hext5, hdw5, har5, hun5, Or.inr rfl,
                      fun _ => (hfail rfl).1, hm5⟩
              · sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact ⟨h5, vs5, hcfg45, hb5, hlen5, hcw5, hl5, hdm5,
                      hcv5, hal5, hpr5, hfl5, htl5, hmcl5, hext5, hdw5, har5, hun5, Or.inl rfl,
                      fun h20 => False.elim (by cases h20), hm5⟩
  · intro Js hJs
    rw [sep_assoc] at hm
    change (Eq (FullHdr.At h3 hp) ⋆ (ArrSet h3 vivSimplifyArrs vs3 ⋆ R)) m at hm
    exact viv_decr_red_irred_wp (h := h3) (R := ArrSet h3 vivSimplifyArrs vs3 ⋆ R) hm
      fun ni nr m_f _ _ hm_f => by
        rw [← sep_assoc] at hm_f
        rw [ArrSet.congr_hdr (h := h3)
          (h' := (h3.set_num_irred ni).set_num_redundant nr) rfl] at hm_f
        exact hJs PUnit.unit m_f ⟨ni, nr, hm_f⟩

public theorem viv_simplify_shrink_push_wp {Γ : Env}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h3 : FullHdr} {vs0 vs3 : ArrVals}
    {cref l0 l1 : BitVec 32} {hp : BitVec 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64}
    (hb3 : DenseHdrBounds h3) (hlen3 : ArrLensOk h3 vivSimplifyArrs vs3)
    (hcw3 : CoreWitnessInv F0 F_cur h3 vs3) (hnd3 : ArenaVarsNodup h3.arena_len.toNat vs3.arena)
    (hcfg03 : h0.CfgEq h3) (hl3 : h3.cur_level = 0#64) (hdm3 : h3.dense_mode = 0#64)
    (hcv3 : h3.cur_vars = h0.cur_vars) (hal3 : h3.arena_len = h0.arena_len)
    (hpr3 : h3.probing = h0.probing) (hfl3 : h3.fuel = h0.fuel)
    (htl3 : h3.tmp_len = h0.tmp_len) (hmcl3 : h3.min_clr_len = h0.min_clr_len)
    (hext3 : h3.extend_len = h0.extend_len)
    (hdw3 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h3 vs3)
    (hoom3 : h3.oom = 0#64)
    (habs3 : DenseWatchLargeOk h0 vs0 → ∀ l < 2 * h3.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs vs3.watch_stk (watchOff vs3.watch_vec l)
        (watchSize vs3.watch_vec l), pr.2 ≠ cref)
    (hl0_lt : l0.toNat < 2 * h3.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h3.cur_vars.toNat)
    (hl0_slot : (vs3.arena[cref.toNat + 3]?.getD 0#32).toNat = l0.toNat)
    (hl1_slot : (vs3.arena[cref.toNat + 4]?.getD 0#32).toNat = l1.toNat)
    (hne_lits : l0 ≠ l1)
    (hrefs3 : arenaClauseRefs vs3.arena h3.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun3 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs3.get a = vs0.get a)
    (hcref_ne : cref ≠ 0xFFFFFFFF#32) (hcref_lt : cref.toNat < 0x80000000)
    (href3 : cref.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat)
    (hgarb3 : arenaClauseGarb vs3.arena cref.toNat = false)
    (hQ : ∀ r h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m')
    (hm : (Eq (h3.At hp) ⋆ ArrSet h3 vivSimplifyArrs vs3 ⋆ R) m) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var hp, Arg.imm 760, PUnit.unit) } fun p =>
          Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
            (Expr.ret (Arg.imm 2, PUnit.unit))) Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.and (Ty.bits 32),
            args := (Arg.var l1, Arg.imm 2147483647, PUnit.unit) } fun p =>
        Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
          (Arg.var hp, Arg.var l0, Arg.var p.fst, Arg.var cref, Arg.imm 2, PUnit.unit) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_
            { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.and (Ty.bits 32),
              args := (Arg.var l0, Arg.imm 2147483647, PUnit.unit) } fun p =>
           Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
             (Arg.var hp, Arg.var l1, Arg.var p.fst, Arg.var cref, Arg.imm 2, PUnit.unit)
             fun p =>
           Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, PUnit.unit))
             (Expr.jump Js.fst PUnit.unit))
          (Expr.jump Js.fst PUnit.unit)) m := by
  have hw3 : WatchesInv F_cur h3.cur_vars.toNat h3.arena_len.toNat h3.wlen.toNat
      vs3.arena vs3.watch_vec vs3.watch_stk := by
    have := hcw3.watches; unfold ModeWatchesInv at this; simpa [hdm3] using this
  refine wp_join_group (ts := []) (fun _ m_o => ∃ h_o vs_o,
    h3.CfgEq h_o ∧ DenseHdrBounds h_o ∧ ArrLensOk h_o vivSimplifyArrs vs_o ∧
    CoreWitnessInv F0 F_cur h_o vs_o ∧ ArenaVarsNodup h_o.arena_len.toNat vs_o.arena ∧
    h_o.cur_level = 0#64 ∧ h_o.dense_mode = 0#64 ∧
    h_o.cur_vars = h3.cur_vars ∧ h_o.arena_len = h3.arena_len ∧
    h_o.probing = h3.probing ∧ h_o.fuel = h3.fuel ∧
    h_o.tmp_len = h3.tmp_len ∧ h_o.min_clr_len = h3.min_clr_len ∧ h_o.extend_len = h3.extend_len ∧
    (DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk (h_o.set_oom 1#64) vs_o) ∧
    arenaClauseRefs vs_o.arena h_o.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
    (∀ a, a ∉ vivSimplifyArrs → vs_o.get a = vs3.get a) ∧
    (Eq (h_o.At hp) ⋆ ArrSet h_o vivSimplifyArrs vs_o ⋆ R) m_o) ?_ ?_
  · intro _ _ m_o ⟨h_o, vs_o, hcfg_o, hb_o, hlen_o, hcw_o, hnd_o, hl_o, hdm_o,
      hcv_o, hal_o, hpr_o, hfl_o, htl_o, hmcl_o, hext_o, hdw_o, hrefs_o, hun_o, hm_o⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i m_fin hm_fin
        let h_fin := h_o.set_oom 1#64
        have hcfg_fin : h3.CfgEq h_fin := hcfg_o.trans (by rfl)
        have hb_fin : DenseHdrBounds h_fin :=
          viv_denseHdrBounds_of_same hb_o rfl rfl rfl rfl rfl rfl rfl rfl
        have hlen_fin := viv_arrLensOk_set_meta hlen_o (show h_o.CfgEq h_fin from rfl)
        have hmw_fin := viv_modeWatchesInv_with_refs hcw_o.watches hdm_o rfl
        have hcw_fin := Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h_fin) (vs' := vs_o)
          hcw_o hl_o rfl hl_o rfl (fun hinc => hcw_o.inconsistent_sound hinc)
          rfl rfl rfl rfl rfl rfl hcw_o.arena hmw_fin hcw_o.srch_ok
        rw [ArrSet.congr_hdr (h := h_o) (h' := h_fin) rfl, ← sep_assoc] at hm_fin
        change (Eq (h_fin.At hp) ⋆ ArrSet h_fin vivSimplifyArrs vs_o ⋆ R) m_fin at hm_fin
        exact viv_simplify_shrink_post (h0 := h0) (h2 := h3) (h_end := h_fin)
          (vs0 := vs0) (vs2 := vs3) (vs_end := vs_o) (r := 2#64)
          hb_fin hlen_fin hcw_fin hnd_o hcfg03 hcfg_fin hl_o hdm_o
          hcv3 hal3 hpr3 hfl3 htl3 hmcl3 hext3
          hcv_o hal_o hpr_o hfl_o htl_o hmcl_o hext_o
          (fun h00 => False.elim (by cases h00)) hdw_o
          hrefs_o hun3 hun_o (Or.inr rfl)
          (fun h00 => False.elim (by cases h00)) hQ hm_fin
  · intro Js hJs
    have hm_j : (Eq (h3.At hp) ⋆ ArrSet h3 vivSimplifyArrs vs3 ⋆ R) m := hm
    sym =>
      fsteps_nogrp
      ftactic =>
        refine viv_push_watch_one_wp hPush vivSimplifyArrs_nodup (by decide)
          hb3 hlen3 (by grind (instances := 0)) (by grind (instances := 0))
          hcref_ne hcref_lt href3 hw3 hm_j ?_
        intro ok1 wlen1 wus1 wv1 ws1 wso1 m1 hcfg34 hb4 hlen4 hw4 hpw1 hm4
        let h4 := (h3.set_wlen wlen1).set_wusable wus1
        let vs4 := { vs3 with watch_vec := wv1, watch_stk := ws1, wsort := wso1 }
        have hdm4 : h4.dense_mode = 0#64 := hdm3
        have hoom4 : h4.oom = 0#64 := hoom3
        have hmw4 : ModeWatchesInv F_cur h4.cur_vars.toNat h4.arena_len.toNat h4.wlen.toNat
            h4.dense_mode vs4.arena wv1 ws1 := by
          unfold ModeWatchesInv; rw [ite_eq_left_of_eq_true _ _ (eq_true hdm4)]; exact hw4
        have hcw4 := Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h4) (vs' := vs4)
          hcw3 hl3 rfl hl3 rfl (fun hinc => hcw3.inconsistent_sound hinc)
          rfl rfl rfl rfl rfl rfl hcw3.arena hmw4 hcw3.srch_ok
        have hun4 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs4.get a = vs3.get a :=
          fun a ha => by
            have h1 : a ≠ .watch_vec := fun h => ha (h ▸ by decide)
            have h2 : a ≠ .watch_stk := fun h => ha (h ▸ by decide)
            have h3_ : a ≠ .wsort := fun h => ha (h ▸ by decide)
            cases a <;> first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) |
              exact False.elim (h3_ rfl) | rfl
        have hw0_1_lt : (l1 &&& 0x7FFFFFFF#32).toNat < 2 * h3.cur_vars.toNat :=
          Nat.lt_of_le_of_lt (by rw [BitVec.toNat_and]; exact Nat.and_le_left) hl1_lt
        have hw0_1_f : ((l1 &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
          rw [BitVec.and_assoc,
            show (0x7FFFFFFF#32 &&& 0x80000000#32 : BitVec 32) = 0#32 from rfl, BitVec.and_zero]
        cases ok1
        · have hpw1_f : Dense.PushWatchPost h3 vs3.watch_vec vs3.watch_stk l0
              (l1 &&& 0x7FFFFFFF#32) cref 2#32 false h4.wlen vs4.watch_vec vs4.watch_stk
              vs4.wsort :=
            hpw1
          have hdw_o1 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk (h4.set_oom 1#64) vs4 := by
            intro hdw0
            exact viv_denseWatchLargeOk_push_one_oom
              (habs3 hdw0 l0.toNat hl0_lt) (hdw3 hdw0) hdm3 href3 rfl hl0_lt hw0_1_lt hw0_1_f
              hw3 hpw1_f rfl rfl hdm4
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ⟨h4, vs4, hcfg34, hb4, hlen4, hcw4, hnd3, hl3, hdm3,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdw_o1, hrefs3, hun4, hm4⟩
        · have hpw1_t : Dense.PushWatchPost h3 vs3.watch_vec vs3.watch_stk l0
              (l1 &&& 0x7FFFFFFF#32) cref 2#32 true h4.wlen vs4.watch_vec vs4.watch_stk vs4.wsort :=
            hpw1
          sym =>
            fsteps_nogrp
            ftactic =>
              refine viv_push_watch_one_wp hPush vivSimplifyArrs_nodup (by decide)
                hb4 hlen4 (by grind (instances := 0)) (by grind (instances := 0))
                hcref_ne hcref_lt href3 hw4 hm4 ?_
              intro ok2 wlen2 wus2 wv2 ws2 wso2 m2 hcfg45 hb5 hlen5 hw5 hpw2 hm5
              let h5 := (h4.set_wlen wlen2).set_wusable wus2
              let vs5 := { vs4 with watch_vec := wv2, watch_stk := ws2, wsort := wso2 }
              have hdm5 : h5.dense_mode = 0#64 := hdm3
              have hoom5 : h5.oom = 0#64 := hoom4
              have hmw5 : ModeWatchesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat h5.wlen.toNat
                  h5.dense_mode vs5.arena wv2 ws2 := by
                unfold ModeWatchesInv; rw [ite_eq_left_of_eq_true _ _ (eq_true hdm5)]; exact hw5
              have hcw5 := Forward.coreWitnessInv_update_arena_watches_lvl0 (h' := h5) (vs' := vs5)
                hcw4 hl3 rfl hl3 rfl (fun hinc => hcw4.inconsistent_sound hinc)
                rfl rfl rfl rfl rfl rfl hcw4.arena hmw5 hcw4.srch_ok
              have hun5 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs5.get a = vs3.get a :=
                fun a ha => by
                  have := hun4 a ha
                  have h1 : a ≠ .watch_vec := fun h => ha (h ▸ by decide)
                  have h2 : a ≠ .watch_stk := fun h => ha (h ▸ by decide)
                  have h3_ : a ≠ .wsort := fun h => ha (h ▸ by decide)
                  have heq : vs5.get a = vs4.get a := by
                    cases a <;> first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) |
                      exact False.elim (h3_ rfl) | rfl
                  exact heq.trans this
              have hw0_2_lt : (l0 &&& 0x7FFFFFFF#32).toNat < 2 * h4.cur_vars.toNat :=
                Nat.lt_of_le_of_lt (by rw [BitVec.toNat_and]; exact Nat.and_le_left) hl0_lt
              have hw0_2_f : ((l0 &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
                rw [BitVec.and_assoc,
                  show (0x7FFFFFFF#32 &&& 0x80000000#32 : BitVec 32) = 0#32 from rfl,
                  BitVec.and_zero]
              cases ok2
              · have hpw2_f : Dense.PushWatchPost h4 vs4.watch_vec vs4.watch_stk l1
                    (l0 &&& 0x7FFFFFFF#32) cref 2#32 false h5.wlen vs5.watch_vec vs5.watch_stk
                    vs5.wsort :=
                  hpw2
                have hdw_o2 :
                    DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk (h5.set_oom 1#64) vs5 := by
                  intro hdw0
                  have hdw4' : DenseWatchLargeOk h4 vs4 := viv_denseWatchLargeOk_push_one_ok
                    (habs3 hdw0 l0.toNat hl0_lt) (hdw3 hdw0) hdm3 hdm4 rfl rfl hoom3 hoom4 rfl rfl
                    href3 hl0_lt hw0_1_lt hw0_1_f (Or.inl hl0_slot) hw3 hpw1_t
                  have habs4 : ∀ pr ∈ arenaWatchLargePairs vs4.watch_stk
                      (watchOff vs4.watch_vec l1.toNat) (watchSize vs4.watch_vec l1.toNat),
                      pr.2 ≠ cref := by
                    intro pr hmem
                    obtain ⟨_, _, _, _, _, hoth, _, _⟩ := hpw1_t
                    have hne : l1.toNat ≠ l0.toNat :=
                      fun h => hne_lits (BitVec.eq_of_toNat_eq h).symm
                    obtain ⟨hsz, hpre⟩ := hoth l1.toNat hl1_lt hne
                    have hmem0 : pr ∈ arenaWatchLargePairs vs3.watch_stk
                        (watchOff vs3.watch_vec l1.toNat) (watchSize vs3.watch_vec l1.toNat) := by
                      rwa [hsz, arenaWatchLargePairs_congr_slice hpre] at hmem
                    exact habs3 hdw0 l1.toNat hl1_lt pr hmem0
                  exact viv_denseWatchLargeOk_push_one_oom habs4 hdw4' hdm4 href3 rfl
                    hl1_lt hw0_2_lt hw0_2_f hw4 hpw2_f rfl rfl hdm5
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact ⟨h5, vs5, hcfg34.trans hcfg45, hb5, hlen5, hcw5,
                      hnd3, hl3, hdm3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdw_o2, hrefs3, hun5, hm5⟩
              · have hpw2_t : Dense.PushWatchPost h4 vs4.watch_vec vs4.watch_stk l1
                    (l0 &&& 0x7FFFFFFF#32) cref 2#32 true h5.wlen vs5.watch_vec vs5.watch_stk
                    vs5.wsort :=
                  hpw2
                have hdw_ok2 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h5 vs5 := fun hdw0 =>
                  viv_denseWatchLargeOk_push_two_ok (h0 := h3) (h1 := h4) (h2 := h5)
                    (vs0 := vs3) (vs1 := vs4) (vs2 := vs5)
                    (habs3 hdw0) (hdw3 hdw0) hdm3 hoom3 href3 hgarb3
                    (fun _ _ _ => rfl) rfl rfl hl0_lt hl1_lt hl0_slot hl1_slot hne_lits hw3 hpw1_t
                    rfl rfl hdm4 hoom4 hw4 hpw2_t rfl rfl hdm5 hoom5
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact viv_simplify_shrink_post (r := 0#64) hb5 hlen5 hcw5 hnd3 hcfg03
                      (hcfg34.trans hcfg45) hl3 hdm3 hcv3 hal3 hpr3 hfl3 htl3 hmcl3 hext3
                      rfl rfl rfl rfl rfl rfl rfl (fun _ => hoom5) hdw_ok2
                      hrefs3 hun3 hun5 (Or.inl rfl)
                      (fun _ => ⟨href3, hgarb3⟩) hQ hm5

public theorem viv_simplify_early_sat_wp {Γ : Env}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {cref hdr0 old_sz_bv : BitVec 32} {hp : BitVec 64} {R : Mem 64 → Prop} {Q : Post [i64]}
    {X : XPost} {m2 : Mem 64}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hcfg02 : h0.CfgEq h2) (hl2 : h2.cur_level = 0#64) (hdm2 : h2.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len) (hoom2 : h2.oom = 0#64)
    (hdw2 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs2)
    (har2 : vs2.arena = vs0.arena)
    (hun2 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hcref_lt : cref.toNat < vs2.arena.length)
    (hcref_bd : cref.toNat < 2 * dimacsBound)
    (hhdr0 : hdr0 = vs2.arena[cref.toNat]'hcref_lt)
    (hQ : ∀ r h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m')
    {ar_ptr : BitVec 64} (har_ptr : h2.arena = ar_ptr)
    (hm2 : (Eq (h2.At hp) ⋆ ArrSet h2 vivSimplifyArrs vs2 ⋆ R) m2) :
    wp Γ Q X
      (Expr.let_
        { sig := [Ty.bits 32], code := OpCode.zext 32 64,
          args := (Arg.var cref, PUnit.unit) } fun p =>
        Expr.let_
          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
            args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
        Expr.let_
          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
            args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
        Expr.let_
          { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.or (Ty.bits 32),
            args := (Arg.var hdr0, Arg.imm 524288, PUnit.unit) } fun p_1 =>
        Expr.store (Arg.var p_1.fst) (Arg.var p.fst)
          (Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var hp, Arg.imm 472, PUnit.unit) } fun p =>
           Expr.load (Ty.bits 64) (Arg.var p.fst) fun ld =>
           Expr.let_
             { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
               args := (Arg.var ld, Arg.imm 3, PUnit.unit) } fun p =>
           Expr.let_
             { sig := [Ty.bits 32], code := OpCode.zext 32 64,
               args := (Arg.var old_sz_bv, PUnit.unit) } fun p_2 =>
           Expr.let_
             { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
               args := (Arg.var p.fst, Arg.var p_2.fst, PUnit.unit) } fun p =>
           Expr.let_
             { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
               args := (Arg.var hp, Arg.imm 472, PUnit.unit) } fun p_3 =>
           Expr.store (Arg.var p.fst) (Arg.var p_3.fst)
             (Expr.group
               (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm 1, PUnit.unit)) Blocks.nil)
               fun Js => vivDecrRedIrredExpr hp hdr0 Js.fst))) m2 := by
  rw [← har_ptr]
  have hcref_idx0 : ((BitVec.setWidth 64 cref) * 4#64).toNat / 4 = cref.toNat := by
    unfold dimacsBound at *; grind (instances := 0)
  have hm2c := viv_simplify_carve_mem hm2
  clear hm2
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 pk pk_h hpk_len hm1 m_es hm_es
      clear hm1 hpk_len
      let ag' := h2.arena_garbage + 3#64 + BitVec.setWidth 64 old_sz_bv
      refine wp_join_group (ts := []) (fun _ m_f =>
        ∃ ni nr, (Eq (FullHdr.At (((h2.set_arena_garbage ag').set_num_irred
          ni).set_num_redundant nr) hp) ⋆
          array (t := i32) h2.arena pk ⋆ array (t := i8) h2.values vs2.values ⋆
          ArrSet h2 vivSimpRemArrs vs2 ⋆ R) m_f) ?_ ?_
      · intro _ _ m_f ⟨ni, nr, hm_f⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            have hvs_rem : ArrSet h2 vivSimpRemArrs vs2 =
                ArrSet (((h2.set_arena_garbage ag').set_num_irred ni).set_num_redundant nr)
                  vivSimpRemArrs
                  { vs2 with
                    arena := vs2.arena.set cref.toNat
                      (arenaHdr vs2.arena cref.toNat ||| 524288#32) } := by
              rw [ArrSet.congr_hdr (h := h2) (h' := ((h2.set_arena_garbage
                ag').set_num_irred ni).set_num_redundant nr) rfl]
              refine ArrSet.congr_vals fun a ha => ?_
              have hne : a ≠ .arena := by
                intro heq; subst heq; simp [vivSimpRemArrs] at ha
              cases a <;> first | exact False.elim (hne rfl) | rfl
            have hhdr_eq : arenaHdr vs2.arena cref.toNat = hdr0 := by
              rw [hhdr0]; unfold arenaHdr
              rw [List.getElem?_eq_getElem hcref_lt, Option.getD_some]
            rw [pk_h] at hm_f
            have hm_fin : (Eq (FullHdr.At (((h2.set_arena_garbage ag').set_num_irred
                ni).set_num_redundant nr) hp) ⋆
                ArrSet (((h2.set_arena_garbage ag').set_num_irred
                  ni).set_num_redundant nr) vivSimplifyArrs
                  { vs2 with
                    arena := vs2.arena.set cref.toNat
                      (arenaHdr vs2.arena cref.toNat ||| 524288#32) } ⋆
                R) m_f := by
              apply viv_simplify_merge_of_carved
              rw [← hhdr_eq, hvs_rem] at hm_f
              exact hm_f
            have hrefs2 : arenaClauseRefs vs2.arena h2.arena_len.toNat =
                arenaClauseRefs vs0.arena h0.arena_len.toNat := by
              rw [har2, hal2]
            exact viv_simplify_early_sat_post (h0 := h0) (vs0 := vs0)
              (hp := hp) (R := R) hb2 hlen2 hcw2 (by rw [har2, hal2]; exact hnd0) hcfg02
              hl2 hdm2 hcv2 hal2 hpr2 hfl2 htl2 hmcl2 hext2 hoom2 hdw2 hrefs2 hun2 href2 hQ hm_fin
      · intro Js hJs
        exact viv_decr_red_irred_wp hm_es fun ni nr m_f _ _ hm_f => by
          rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm_f
          exact hJs PUnit.unit m_f ⟨ni, nr, hm_f⟩

public theorem viv_simplify_nsz2_wp {Γ : Env}
    (hBin : Γ.Has "kissat_new_binary_clause_impl" Spec.Clause.addBinSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {cref l0 l1 hdr0 old_sz_bv : BitVec 32} {hp : BitVec 64} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {arL : List (BitVec 32)} {m : Mem 64}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivSimplifyArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2) (hnd2 : ArenaVarsNodup h2.arena_len.toNat vs2.arena)
    (hcfg02 : h0.CfgEq h2) (hl2 : h2.cur_level = 0#64) (hdm2 : h2.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len)
    (hdw2 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs2)
    (habs2 : DenseWatchLargeOk h0 vs0 → ∀ l < 2 * h2.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
        (watchSize vs2.watch_vec l), pr.2 ≠ cref)
    (hrefs2 : arenaClauseRefs vs2.arena h2.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun2 : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs2.get a = vs0.get a)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hcref_lt : cref.toNat < vs2.arena.length) (hcref_bd : cref.toNat < 2 * dimacsBound)
    (hhdr0 : hdr0 = vs2.arena[cref.toNat]'hcref_lt)
    (harL_len : arL.length = vs2.arena.length)
    (houtL : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + arenaClauseSize vs2.arena cref.toNat ≤ q →
      arL[q]? = vs2.arena[q]?)
    (hl0_lt : l0.toNat < 2 * h2.cur_vars.toNat) (hl1_lt : l1.toNat < 2 * h2.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]))
    (hQ : ∀ r h' vs' m', VivSimpPostCond F0 F_cur h0 vs0 cref hp R Q r h' vs' m')
    {ar_ptr : BitVec 64} (har_ptr : h2.arena = ar_ptr)
    (hm : (Eq (h2.At hp) ⋆ array (t := i32) h2.arena arL ⋆
      array (t := i8) h2.values vs2.values ⋆ ArrSet h2 vivSimpRemArrs vs2 ⋆ R) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause_impl"
        (Arg.var hp, Arg.var l0, Arg.var l1, PUnit.unit) fun p =>
        Expr.let_
          { sig := [Ty.bits 32], code := OpCode.zext 32 64,
            args := (Arg.var cref, PUnit.unit) } fun p_1 =>
        Expr.let_
          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
            args := (Arg.var p_1.fst, Arg.imm 4, PUnit.unit) } fun p_2 =>
        Expr.let_
          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
            args := (Arg.var ar_ptr, Arg.var p_2.fst, PUnit.unit) } fun p_3 =>
        Expr.let_
          { sig := [Ty.bits 32, Ty.bits 32], code := OpCode.or (Ty.bits 32),
            args := (Arg.var hdr0, Arg.imm 524288, PUnit.unit) } fun p_4 =>
        Expr.store (Arg.var p_4.fst) (Arg.var p_3.fst)
          (Expr.let_
            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
              args := (Arg.var hp, Arg.imm 472, PUnit.unit) } fun p_5 =>
           Expr.load (Ty.bits 64) (Arg.var p_5.fst) fun ld =>
           Expr.let_
             { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
               args := (Arg.var ld, Arg.imm 3, PUnit.unit) } fun p_6 =>
           Expr.let_
             { sig := [Ty.bits 32], code := OpCode.zext 32 64,
               args := (Arg.var old_sz_bv, PUnit.unit) } fun p_7 =>
           Expr.let_
             { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
               args := (Arg.var p_6.fst, Arg.var p_7.fst, PUnit.unit) } fun p_8 =>
           Expr.let_
             { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
               args := (Arg.var hp, Arg.imm 472, PUnit.unit) } fun p_9 =>
           Expr.store (Arg.var p_8.fst) (Arg.var p_9.fst)
             (Expr.group
               (fun _ => Blocks.cons (fun _ =>
                 Expr.let_
                   { sig := [Ty.bits 64, Ty.bits 64],
                     code := OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool (by decide),
                     args := (Arg.var p.fst, Arg.imm 20, PUnit.unit) } fun p_11 =>
                 Expr.jnz (Arg.var p_11.fst) (Expr.ret (Arg.imm 20, PUnit.unit))
                   (Expr.let_
                     { sig := [Ty.bits 64, Ty.bits 64],
                       code := OpCode.cmp CmpOp.eq (Ty.bits 64) Ty.bool (by decide),
                       args := (Arg.var p.fst, Arg.imm 2, PUnit.unit) } fun p =>
                    Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 2, PUnit.unit))
                      (Expr.ret (Arg.imm 1, PUnit.unit))))
                 Blocks.nil)
               fun Js => vivDecrRedIrredExpr hp hdr0 Js.fst))) m := by
  rw [← har_ptr]
  let vsL := { vs2 with arena := arL }
  have hvsL_rem : ArrSet h2 vivSimpRemArrs vs2 = ArrSet h2 vivSimpRemArrs vsL :=
    ArrSet.congr_vals fun a ha => by
      have hne : a ≠ .arena := fun h => by subst h; simp [vivSimpRemArrs] at ha
      cases a <;> first | exact False.elim (hne rfl) | rfl
  have hmL : (Eq (h2.At hp) ⋆ ArrSet h2 vivSimplifyArrs vsL ⋆ R) m := by
    apply viv_simplify_merge_of_carved
    rwa [← hvsL_rem]
  have hlenL : ArrLensOk h2 vivSimplifyArrs vsL :=
    viv_arrLensOk_set_arena hlen2 (by rw [harL_len]; exact hlen2 .arena (by decide))
  have hctL := viv_clauseTrailOk_set_meta_arena (h' := h2)
    (Forward.coreWitnessInv_to_clauseTrailOk hcw2) rfl rfl rfl rfl arL
  have hmg_ar := viv_simplify_nsz1_or_2_arena hb2 hlen2 hcw2.arena hnd2 href2 harL_len houtL
  have hsrch_g := viv_simplify_nsz1_or_2_srch hb2 hlen2 hcw2.arena hnd2 hcw2.srch_ok href2
    harL_len houtL
  have hrefs_L : arenaClauseRefs arL h2.arena_len.toNat =
      arenaClauseRefs vs2.arena h2.arena_len.toNat :=
    viv_arena_compact_refs_eq hcw2.arena href2 houtL
  have hdw_L : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vsL := fun hdw0 =>
    viv_denseWatchLargeOk_of_abs_upd (hdw2 hdw0) rfl rfl hrefs_L (habs2 hdw0) fun r hr hne => by
      have hwf_r := hcw2.arena.refs_wf r hr
      have hwf_c := hcw2.arena.refs_wf cref.toNat href2
      have hdisj := Forward.arenaRefs_disjoint hr href2 hne
      have hno_r := hwf_r.2.2.1
      have hno_c := hwf_c.2.2.1
      have hsz_r : 2 ≤ arenaClauseSize vs2.arena r := by have := hwf_r.2.1; omega
      have hsz_c : 2 ≤ arenaClauseSize vs2.arena cref.toNat := by have := hwf_c.2.1; omega
      have hbd_out : ∀ k, r ≤ k → k < r + 5 → arL[k]? = vs2.arena[k]? := fun k hk1 hk2 =>
        houtL k (by rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      exact ⟨by unfold arenaClauseGarb arenaHdr
                exact congrArg (fun x => (x.getD 0#32 &&& 0x00080000#32) != 0#32)
                  (hbd_out r (Nat.le_refl _) (by omega)),
        by dsimp only [vsL]; rw [hbd_out (r + 3) (by omega) (by omega)],
        by dsimp only [vsL]; rw [hbd_out (r + 4) (by omega) (by omega)]⟩
  refine viv_add_bin_call_wp hBin vivSimplifyArrs_nodup (by decide)
    hb2 hlenL hctL hl2 hdm2 hcw2.watches hl0_lt hl1_lt hent hmL ?_
  intro br h3 vs3 m3 hcfg23 hb3 hlen3 hct3 hl3 hdm3 hcv3 hal3 hpr3 hfl3
    htl3 hmcl3 hext3 hdw3 hpairs3 har3 hmw3 hun3 hbr hbr20 hm3
  have hcref_idx0 : ((BitVec.setWidth 64 cref) * 4#64).toNat / 4 = cref.toNat := by
    unfold dimacsBound at *; grind (instances := 0)
  have har3_lt : cref.toNat < vs3.arena.length := by
    rw [har3]; change cref.toNat < arL.length; rw [harL_len]; exact hcref_lt
  have hhdr_ar3 : vs3.arena[cref.toNat]'har3_lt = hdr0 := by
    have hq := houtL cref.toNat (Or.inl (by omega))
    have h3q : vs3.arena[cref.toNat]? = arL[cref.toNat]? := by rw [har3]
    rw [List.getElem?_eq_getElem har3_lt, List.getElem?_eq_getElem (by omega)] at h3q
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hcref_lt] at hq
    rw [hhdr0]; exact (Option.some.inj h3q).trans (Option.some.inj hq)
  have hm3c := viv_simplify_carve_mem hm3
  clear hm3
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_pre pk pk_h hpk_len hm_pre m_es hm_es
      clear hm_pre hpk_len
      let ag' := h3.arena_garbage + 3#64 + BitVec.setWidth 64 old_sz_bv
      refine wp_join_group (ts := []) (fun _ m_f =>
        ∃ ni nr, (Eq (FullHdr.At (((h3.set_arena_garbage ag').set_num_irred
          ni).set_num_redundant nr) hp) ⋆
          array (t := i32) h3.arena pk ⋆ array (t := i8) h3.values vs3.values ⋆
          ArrSet h3 vivSimpRemArrs vs3 ⋆ R) m_f) ?_ ?_
      · intro _ _ m_f ⟨ni, nr, hm_f⟩
        rw [Blocks.get_here]
        let ar_g := arL.set cref.toNat (arenaHdr vs2.arena cref.toNat ||| 524288#32)
        have hhdr_eq' : hdr0 = arenaHdr vs2.arena cref.toNat := by
          rw [hhdr0]; unfold arenaHdr
          rw [List.getElem?_eq_getElem hcref_lt, Option.getD_some]
        have hpk_eq : pk = ar_g := by
          rw [pk_h, show vs3.arena = arL from har3, hhdr_eq']
        have hvs_rem : ArrSet h3 vivSimpRemArrs vs3 =
            ArrSet (((h3.set_arena_garbage ag').set_num_irred ni).set_num_redundant nr)
              vivSimpRemArrs { vs3 with arena := ar_g } := by
          rw [ArrSet.congr_hdr (h := h3) (h' := ((h3.set_arena_garbage
            ag').set_num_irred ni).set_num_redundant nr) rfl]
          refine ArrSet.congr_vals fun a ha => ?_
          have hne : a ≠ .arena := fun h => by subst h; simp [vivSimpRemArrs] at ha
          cases a <;> first | exact False.elim (hne rfl) | rfl
        have hm_fin : (Eq (FullHdr.At (((h3.set_arena_garbage ag').set_num_irred
            ni).set_num_redundant nr) hp) ⋆
            ArrSet (((h3.set_arena_garbage ag').set_num_irred
              ni).set_num_redundant nr) vivSimplifyArrs { vs3 with arena := ar_g } ⋆ R) m_f := by
          apply viv_simplify_merge_of_carved
          rw [hpk_eq, hvs_rem] at hm_f
          exact hm_f
        have hcap32 : h3.arena_cap = h2.arena_cap := by
          cases h2; cases h3; injection hcfg23
        have hun3' : ∀ a : ArrayFieldTag, a ∉ vivSimplifyArrs → vs3.get a = vs2.get a := by
          intro a ha
          have h1 := hun3 a ha
          have hne : a ≠ .arena := fun h => ha (h ▸ by decide)
          have h2v : vsL.get a = vs2.get a := by
            cases a <;> first | exact False.elim (hne rfl) | rfl
          exact h1.trans h2v
        have hdw3' : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h3 vs3 :=
          fun hdw0 => hdw3 (hdw_L hdw0)
        have habs3' : DenseWatchLargeOk h0 vs0 → ∀ l < 2 * h3.cur_vars.toNat,
            ∀ pr ∈ arenaWatchLargePairs vs3.watch_stk (watchOff vs3.watch_vec l)
              (watchSize vs3.watch_vec l), pr.2 ≠ cref := by
          intro hdw0 l hl pr hmem
          have hl2 : l < 2 * h2.cur_vars.toNat := hcv3 ▸ hl
          change l < 2 * h2.cur_vars.toNat at hl2
          rw [hpairs3 l hl2] at hmem
          exact habs2 hdw0 l hl2 pr hmem
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hbr_eq : br = 20#64 := by assumption
              exact viv_simplify_nsz2_cw_garb (h0 := h0) (h2 := h2) (vs0 := vs0) (vs2 := vs2)
                (cref := cref) (hp := hp) (R := R) (Q := Q) (r := 20#64) hb3 hlen3 hct3
                hl3 hdm3 hmw3 hcfg02 hcfg23 hcap32 (hcv3.trans hcv2) (hal3.trans hal2)
                (hpr3.trans hpr2) (hfl3.trans hfl2) (htl3.trans htl2) (hmcl3.trans hmcl2)
                (hext3.trans hext2) hdw3' habs3' hcv2 hal2 hrefs2 hun2 hun3'
                har3 rfl hrefs_L hcw2.arena href2
                hmg_ar hsrch_g (Or.inr (Or.inr rfl)) (fun _ => (hbr20 hbr_eq).1) hQ hm_fin
          · ftactic =>
              exact viv_simplify_nsz2_cw_garb (h0 := h0) (h2 := h2) (vs0 := vs0) (vs2 := vs2)
                (cref := cref) (hp := hp) (R := R) (Q := Q) (r := 2#64) hb3 hlen3 hct3
                hl3 hdm3 hmw3 hcfg02 hcfg23 hcap32 (hcv3.trans hcv2) (hal3.trans hal2)
                (hpr3.trans hpr2) (hfl3.trans hfl2) (htl3.trans htl2) (hmcl3.trans hmcl2)
                (hext3.trans hext2) hdw3' habs3' hcv2 hal2 hrefs2 hun2 hun3'
                har3 rfl hrefs_L hcw2.arena href2
                hmg_ar hsrch_g (Or.inr (Or.inl rfl))
                  (fun h20 => False.elim (by cases h20)) hQ hm_fin
          · ftactic =>
              exact viv_simplify_nsz2_cw_garb (h0 := h0) (h2 := h2) (vs0 := vs0) (vs2 := vs2)
                (cref := cref) (hp := hp) (R := R) (Q := Q) (r := 1#64) hb3 hlen3 hct3
                hl3 hdm3 hmw3 hcfg02 hcfg23 hcap32 (hcv3.trans hcv2) (hal3.trans hal2)
                (hpr3.trans hpr2) (hfl3.trans hfl2) (htl3.trans htl2) (hmcl3.trans hmcl2)
                (hext3.trans hext2) hdw3' habs3' hcv2 hal2 hrefs2 hun2 hun3'
                har3 rfl hrefs_L hcw2.arena href2
                hmg_ar hsrch_g (Or.inl rfl) (fun h20 => False.elim (by cases h20)) hQ hm_fin
      · intro Js hJs
        exact viv_decr_red_irred_wp hm_es fun ni nr m_f _ _ hm_f => by
          rw [← sep_assoc, ← sep_assoc, ← sep_assoc] at hm_f
          exact hJs PUnit.unit m_f ⟨ni, nr, hm_f⟩

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
