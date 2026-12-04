/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_root_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_by_counts
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_reuse_prefix
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_best_implied
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_finish
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.VivRel
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared `VivRel` Lifting, Pure & Call Helpers for `kissat_vivify_clause`
(`Proofs.Vivify.ClauseHelpers`)

Standalone FrameCalc V2 helper module (`framecalc.check = true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. `VivRel` Post, Update & Clear-`PH_VIV` Helpers -/

public theorem viv_rel_ret_done {F0 : CNF Nat} {F_cur : List (List Nat)} {hp res : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    {m : Mem 64} {R : Mem 64 → Prop}
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext)
    (hres : res = 1#64 ∨ res = 2#64 ∨ res = 20#64) (huns : res = 20#64 → F0.Unsat)
    (Q : Post [i64])
    (hQ : ∀ (rv : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64),
      h0.CfgEq h' → M6Geom hp ext' → VivM6Rel ext0 ext' → DenseHdrBounds h' →
      ArrLensOk h' vivFullArrs vs' → CoreWitnessInv F0 F_cur h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      VivLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      VivMrkZero h'.max_vars.toNat vs'.mark → h'.dense_mode = 0#64 →
      h'.cur_vars = h0.cur_vars → h'.probing = h0.probing → h'.fuel.toNat ≤ h0.fuel.toNat →
      h'.arena_len = h0.arena_len → h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → (DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h' vs') →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      vs'.red_refs = vs0.red_refs → (∀ a, a ∉ vivFullArrs → vs' a = vs0 a) →
      (rv = 1#64 ∨ rv = 2#64 ∨ rv = 20#64) → (rv = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      Q (rv, ()) m')
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    Q (res, ()) m :=
  hQ res ext h vs m r.cfg r.m6 r.m6_rel r.bounds r.lens r.core r.nodup r.lm r.mrk r.dm r.cv
    r.prob r.fuel r.alen r.tl r.mcl r.extl r.dw r.refs r.rr r.unowned hres huns hm

public theorem viv_rel_of_tmp {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext)
    {tmp' : List (BitVec 32)} (htmp' : tmp'.length = h.max_vars.toNat) :
    VivRel F0 F_cur hp h0 vs0 ext0 h { vs with tmp_lits := tmp' } ext :=
  r.trans
    { cfg := FullHdr.CfgEq.refl h
      m6 := r.m6
      m6_rel := vivM6Rel_refl ext
      bounds := r.bounds
      cap := r.cap
      lens := viv_arrLensOk_with_tag r.lens fun a _ => by
        cases a <;> first | exact htmp'.trans (r.lens .tmp_lits (by decide)).symm | rfl
      core := viv_core_congr r.core rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
      nodup := r.nodup
      lm := r.lm
      mrk := r.mrk
      dm := r.dm
      cv := rfl
      prob := rfl
      fuel := Nat.le_refl _
      alen := rfl
      tl := rfl
      mcl := rfl
      extl := rfl
      dw := fun hdw => viv_denseWatchLargeOk_of_arenaKeep hdw rfl rfl rfl (fun ho => ho) rfl rfl rfl
        (fun _ _ => ⟨rfl, rfl, rfl⟩)
      refs := rfl
      rr := rfl
      unowned := fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl }

public theorem viv_rel_of_confl_clear {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext) :
    let h' := (h.set_confl_type 0#64).set_confl_ref 0xFFFFFFFF#64
    VivRel F0 F_cur hp h0 vs0 ext0 h' vs ext ∧ h.CfgEq h' := by
  intro h'
  have hcfg : h.CfgEq h' := by cases h; rfl
  have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hal : h'.arena_len = h.arena_len := by cases h; rfl
  have hwl : h'.wlen = h.wlen := by cases h; rfl
  have hte : h'.trail_end = h.trail_end := by cases h; rfl
  have hpr : h'.propagated = h.propagated := by cases h; rfl
  have hcl : h'.cur_level = h.cur_level := by cases h; rfl
  have hdm : h'.dense_mode = h.dense_mode := by cases h; rfl
  have hin : h'.inconsistent = h.inconsistent := by cases h; rfl
  have hpb : h'.probing = h.probing := by cases h; rfl
  have hfl : h'.fuel = h.fuel := by cases h; rfl
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hdb' : DenseHdrBounds h' :=
    { max_vars_lt := by rw [hmv]; exact r.bounds.max_vars_lt
      arena_cap_lt := by rw [hac]; exact r.bounds.arena_cap_lt
      wcap_lt := by rw [hwc]; exact r.bounds.wcap_lt
      cur_vars_le := by rw [hcv, hmv]; exact r.bounds.cur_vars_le
      arena_len_le := by rw [hal, hac]; exact r.bounds.arena_len_le
      wlen_le := by rw [hwl, hwc]; exact r.bounds.wlen_le
      trail_end_le := by rw [hte, hcv]; exact r.bounds.trail_end_le
      propagated_le := by rw [hpr, hte]; exact r.bounds.propagated_le }
  refine ⟨r.trans
    { cfg := hcfg
      m6 := r.m6
      m6_rel := vivM6Rel_refl ext
      bounds := hdb'
      cap := viv_capBounds_of_cfgEq hcfg r.cap
      lens := viv_arrLensOk_of_cfgEq hcfg r.lens
      core := viv_core_congr r.core hcv hal hwl hte hcl hdm hin rfl rfl rfl rfl rfl rfl rfl rfl rfl
      nodup := by rw [hal]; exact r.nodup
      lm := by rw [hmv]; exact r.lm
      mrk := by rw [hmv]; exact r.mrk
      dm := hdm.trans r.dm
      cv := hcv
      prob := hpb
      fuel := by rw [hfl]; exact Nat.le_refl _
      alen := hal
      tl := by cases h; rfl
      mcl := by cases h; rfl
      extl := by cases h; rfl
      dw := fun hdw => viv_denseWatchLargeOk_of_arenaKeep hdw hdm hcv hal
        (fun ho => by cases h; exact ho) rfl rfl (by rw [hal]) (fun _ _ => ⟨rfl, rfl, rfl⟩)
      refs := by rw [hal]
      rr := rfl
      unowned := fun _ _ => rfl }, hcfg⟩

public theorem viv_rel_clear_viv {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)} {cref : BitVec 32}
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext)
    (href : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hcr : cref.toNat < vs.arena.length) :
    let hdr_v := (vs.arena[cref.toNat]'hcr) &&& ~~~0x00100000#32
    let vs' : ArrVals := { vs with arena := vs.arena.set cref.toNat hdr_v }
    VivRel F0 F_cur hp h0 vs0 ext0 h vs' ext := by
  intro hdr_v vs'
  have har_len : vs.arena.length = h.arena_cap.toNat := r.lens .arena (by decide)
  have hal : h.arena_len.toNat ≤ vs.arena.length := by
    rw [har_len]; exact r.bounds.arena_len_le
  have hhd : arenaHdr vs.arena cref.toNat = vs.arena[cref.toNat]'hcr := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr, Option.getD_some]
  obtain ⟨ha', hnd', hvp⟩ := viv_arena_hdr_update_viv_pres (v := hdr_v) hal r.core.arena
    r.nodup href hcr
    (by rw [hhd]; exact (viv_bv32_bit_disj _ _ 0x00100000#32 (by decide)).2)
    (by rw [hhd]; exact (viv_bv32_bit_disj _ _ 0x00100000#32 (by decide)).2)
    (by rw [hhd]; exact (viv_bv32_bit_disj _ _ 0x00100000#32 (by decide)).2)
    (by rw [hhd]; exact (viv_bv32_bit_disj _ _ 0x00100000#32 (by decide)).2)
    (by rw [hhd]; exact (viv_bv32_bit_disj _ _ 0x00100000#32 (by decide)).2)
  exact r.trans
    { cfg := FullHdr.CfgEq.refl h
      m6 := r.m6
      m6_rel := vivM6Rel_refl ext
      bounds := r.bounds
      cap := r.cap
      lens := viv_arrLensOk_with_tag r.lens fun a _ => by
        cases a <;> first | exact List.length_set .. | rfl
      core := viv_coreWitnessInv_vivArenaPres r.core ha' hvp rfl rfl rfl rfl rfl rfl rfl rfl
      nodup := hnd'
      lm := r.lm
      mrk := r.mrk
      dm := r.dm
      cv := rfl
      prob := rfl
      fuel := Nat.le_refl _
      alen := rfl
      tl := rfl
      mcl := rfl
      extl := rfl
      dw := fun hdw => viv_denseWatchLargeOk_of_vivArenaPres (F_cur := F_cur) hdw hal
        (by dsimp [vs']; rw [List.length_set]; exact hal) r.core.arena ha' hvp.1
        (fun q hq => let p := hvp.2 q hq; ⟨p.1, p.2.1, p.2.2.1⟩) rfl rfl
      refs := by change arenaClauseRefs (vs.arena.set cref.toNat hdr_v) _ = _; exact hvp.1
      rr := rfl
      unowned := fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl }

/-! ## 2. Pure Trail, Permutation & Literal Helpers -/

public theorem viv_clause_falsified_pres {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs) (hw' : CoreWitnessInv F0 F_cur h' vs')
    (hcv : h'.cur_vars = h.cur_vars) (hte : h.trail_end.toNat ≤ h'.trail_end.toNat)
    (htr : ∀ i < h.trail_end.toNat, vs'.trail[i]? = vs.trail[i]?)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hff : vs.values[l]?.getD 0#8 = 0xFF#8) :
    vs'.values[l]?.getD 0#8 = 0xFF#8 := by
  obtain ⟨idx, hidx, heq⟩ := (hw.vals_false_iff l hl).mp hff
  refine (hw'.vals_false_iff l (by rw [hcv]; exact hl)).mpr ⟨idx, Nat.lt_of_lt_of_le hidx hte, ?_⟩
  rw [htr idx hidx, heq]

public theorem viv_clause_val0_xor1 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hv0 : vs.values[lit.toNat]?.getD 0#8 = 0#8) :
    vs.values[(lit ^^^ 1#32).toNat]?.getD 0#8 = 0#8 := by
  have h1 : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := bv32_xor1_toNat lit
  have hlt : (lit ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := by
    rw [h1]; change litNeg lit.toNat < _; rw [litNeg_eq]; split <;> omega
  rw [h1] at hlt ⊢
  rcases hw.vals_domain (lit.toNat ^^^ 1) hlt with h0 | h1t | hff
  · exact h0
  · obtain ⟨i, hi, heq⟩ := (hw.vals_true_iff _ hlt).mp h1t
    have hbad := (hw.vals_false_iff lit.toNat hlit).mpr ⟨i, hi, heq⟩
    rw [hv0] at hbad; cases hbad
  · obtain ⟨i, hi, heq⟩ := (hw.vals_false_iff _ hlt).mp hff
    rw [nat_xor1_xor1] at heq
    have hbad := (hw.vals_true_iff lit.toNat hlit).mpr ⟨i, hi, heq⟩
    rw [hv0] at hbad; cases hbad

public theorem viv_clause_vals_ff_of_ne {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hlit_vals : lit.toNat < vs.values.length)
    (hne0 : (vs.values[lit.toNat]'hlit_vals).signExtend 32 ≠ 0#32)
    (hnslt : (0#32).slt ((vs.values[lit.toNat]'hlit_vals).signExtend 32) = false) :
    vs.values[lit.toNat]?.getD 0#8 = 0xFF#8 := by
  have hget : vs.values[lit.toNat]? = some (vs.values[lit.toNat]'hlit_vals) :=
    List.getElem?_eq_getElem hlit_vals
  rw [hget, Option.getD_some]
  rcases (by simpa [hget] using hw.vals_domain lit.toNat hlit) with h0 | h1 | hff
  · exact absurd (congrArg (BitVec.signExtend 32) h0) hne0
  · have hgt : (0#32).slt ((vs.values[lit.toNat]'hlit_vals).signExtend 32) = true := by
      rw [h1]; decide
    exact absurd (hnslt.symm.trans hgt) (by decide)
  · exact hff

public theorem viv_clause_copy_perm_lits {ar tmp : List (BitVec 32)} {cref sz : Nat}
    (hsz : arenaClauseSize ar cref = sz) (hbd : cref + 3 + sz ≤ ar.length)
    (htl : sz ≤ tmp.length) (hcp : ∀ k < sz, tmp[k]? = ar[cref + 3 + k]?) :
    ((tmp.take sz).map BitVec.toNat).Perm (arenaClauseLits ar cref) := by
  unfold arenaClauseLits
  rw [hsz]
  have heq : tmp.take sz = (ar.drop (cref + 3)).take sz := by
    refine List.ext_getElem (by simp [htl, show sz ≤ ar.length - (cref + 3) by omega])
      fun i hi _ => ?_
    simp only [List.length_take, Nat.min_eq_left htl] at hi
    rw [List.getElem_take, List.getElem_take, List.getElem_drop]
    have hg := hcp i hi
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hg
    exact Option.some.inj hg
  rw [heq]

public theorem viv_clause_tmp_mem_of_perm {tmp : List (BitVec 32)} {sz : Nat}
    {lits : List Nat} (htl : sz ≤ tmp.length)
    (hperm : ((tmp.take sz).map BitVec.toNat).Perm lits) :
    (∀ k < sz, (tmp[k]?.getD 0#32).toNat ∈ lits) ∧
    (∀ l ∈ lits, ∃ k < sz, (tmp[k]?.getD 0#32).toNat = l) := by
  constructor
  · intro k hk
    have hm : (tmp[k]?.getD 0#32).toNat ∈ (tmp.take sz).map BitVec.toNat := by
      refine List.mem_map.mpr ⟨tmp[k]' (by omega), ?_, ?_⟩
      · rw [List.mem_iff_getElem]
        exact ⟨k, by simp [List.length_take, htl, hk], by rw [List.getElem_take]⟩
      · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hperm.mem_iff.mp hm
  · intro l hl
    obtain ⟨v, hv, hvt⟩ := List.mem_map.mp (hperm.mem_iff.mpr hl)
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hv
    simp only [List.length_take, Nat.min_eq_left htl] at hk
    rw [List.getElem_take] at hget
    refine ⟨k, hk, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hget, hvt]

public theorem viv_clause_decide_pres {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {lit : BitVec 32}
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (htr_lt : h.trail_end.toNat < vs.trail.length)
    (hmax : h.trail_end.toNat < h.max_vars.toNat) (hmx : h.max_vars.toNat < 2 * dimacsBound) :
    let dlit := lit ^^^ 1#32
    let nlvl := h.cur_level + 1#64
    let h1 := h.set_cur_level nlvl
    let vs1 : ArrVals :=
      { vs with
        frame_trail := vs.frame_trail.set nlvl.toNat (h.trail_end.setWidth 32)
        frame_dec := vs.frame_dec.set nlvl.toNat dlit }
    let h' := assignHdrSet h1 dlit vs1.flags (BitVec.ofNat 32 h1.cur_level.toNat)
    let vs' := assignVals h1 vs1 dlit 0xFFFFFFFF#32
    CoreWitnessInv F0 F_cur h' vs' →
    vs'.values[lit.toNat]?.getD 0#8 = 0xFF#8 ∧
    ∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
      vs'.values[l]?.getD 0#8 = 0xFF#8 := by
  intro dlit nlvl h1 vs1 h' vs' hw'
  have hdlit_nat : dlit.toNat = lit.toNat ^^^ 1 := bv32_xor1_toNat lit
  have hcv : h'.cur_vars = h.cur_vars := by cases h; rfl
  have hte' : h'.trail_end = h.trail_end + 1#64 := by cases h; rfl
  unfold dimacsBound at hmx
  have hte_add : h'.trail_end.toNat = h.trail_end.toNat + 1 := by
    rw [hte', BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have htr_eq : vs'.trail = vs.trail.set h.trail_end.toNat dlit := rfl
  have htr_pres : ∀ i < h.trail_end.toNat, vs'.trail[i]? = vs.trail[i]? := fun i hi => by
    rw [htr_eq, List.getElem?_set_ne (by omega)]
  refine ⟨(hw'.vals_false_iff lit.toNat (by rw [hcv]; exact hlit)).mpr
      ⟨h.trail_end.toNat, by rw [hte_add]; omega, ?_⟩,
    fun l hl hff => viv_clause_falsified_pres hw hw' hcv (by rw [hte_add]; omega) htr_pres hl hff⟩
  rw [htr_eq, List.getElem?_set_self htr_lt, Option.getD_some, hdlit_nat]

/-! ## 3. `ArrSet` Carving & `VivRel` Call Lifting Helpers -/

public theorem viv_rel_carve_tags {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} (sub : List ArrayFieldTag) (hsub : sub ⊆ vivFullArrs) (hnd : sub.Nodup)
    (R : Mem 64 → Prop) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) =
      (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
        (array64 (hp - 2304#64) ext ⋆ ArrSet h (vivFullArrs.filter (· ∉ sub)) vs ⋆ R)) := by
  ext m
  exact ⟨viv_carve_x hsub vivFullArrs_nodup hnd,
    viv_merge_x hsub vivFullArrs_nodup hnd rfl fun _ _ => rfl⟩

public theorem viv_rel_root_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {cref sz : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hRoot : Γ.Has "kissat_vivify_root_simplify" vivL0SimpSpec)
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext) (hoom : h.oom = 0#64)
    (hcr : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hsz : sz.toNat = arenaClauseSize vs.arena cref.toNat)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (rv : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 ext0 h' vs' ext →
      (rv = 0#64 → h'.oom = 0#64) →
      (rv = 0#64 ∨ rv = 1#64 ∨ rv = 2#64 ∨ rv = 20#64) → (rv = 20#64 → F0.Unsat) →
      (rv = 0#64 →
        cref.toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat ∧
        arenaClauseGarb vs'.arena cref.toNat = false) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k (rv, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_root_simplify" [i64, i32, i32] [i64]
      (Arg.var hp, Arg.var cref, Arg.var sz, ()) k) m := by
  have hsub : vivSimplifyArrs ⊆ vivFullArrs := by decide
  have hm1 := viv_carve_x hsub vivFullArrs_nodup vivSimplifyArrs_nodup hm
  refine wp_call_of_spec _ _ (hRoot (hp, cref, sz, ()) m _ X
    ⟨F0, F_cur, h, vs, array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ vivSimplifyArrs)) vs ⋆ R,
      r.bounds, viv_arrLensOk_subset hsub r.lens, r.core, r.nodup, r.dm, hoom,
      hcr, hng, hsz, hm1,
      fun rv h' vs' m' hcfg hdb' hlen' hw' hnd' hdm' hcv' hal' hpb' hfl' htl' hmcl' hext' hoom0'
        hdw' harefs' hun' hret huns hr0 hm' => ?_⟩)
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hun' .lit_mark (by decide)
  have hmrk_eq : vs'.mark = vs.mark := hun' .mark (by decide)
  have r1 : VivRel F0 F_cur hp h vs ext h' vs' ext :=
    ⟨hcfg, r.m6, vivM6Rel_refl ext, hdb', viv_capBounds_of_cfgEq hcfg r.cap,
      viv_arrLensOk_merge hcfg r.lens hlen' hun', hw', hnd',
      by rw [hmv, hlm_eq]; exact r.lm, by rw [hmv, hmrk_eq]; exact r.mrk, hdm',
      hcv', hpb', by rw [hfl']; exact Nat.le_refl _, hal', htl', hmcl', hext', hdw', harefs',
      hun' .red_refs (by decide), fun a ha => hun' a (fun hs => ha (hsub hs))⟩
  exact hk rv h' vs' m' (r.trans r1) hoom0' hret huns hr0
    (viv_merge_x hsub vivFullArrs_nodup vivSimplifyArrs_nodup hcfg hun' hm')

public theorem viv_rel_sort_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {sz : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hSort : Γ.Has "kissat_vivify_sort_by_counts" vivSortCountsSpec)
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext)
    (hsz : sz.toNat ≤ h.max_vars.toNat)
    (htmp : ∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (tmp' : List (BitVec 32)) (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 ext0 h { vs with tmp_lits := tmp' } ext →
      (tmp'.take sz.toNat).Perm (vs.tmp_lits.take sz.toNat) →
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h vivFullArrs { vs with tmp_lits := tmp' } ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_sort_by_counts" [i64, i32] []
      (Arg.var hp, Arg.var sz, ()) k) m := by
  have hsub : vivSiftCountsArrs ⊆ vivFullArrs := by decide
  have hm1 := viv_carve_x hsub vivFullArrs_nodup vivSiftCountsArrs_nodup hm
  refine wp_call_of_spec _ _ (hSort (hp, sz, ()) m _ X
    ⟨h, vs, array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ vivSiftCountsArrs)) vs ⋆ R,
      r.bounds.max_vars_lt, viv_arrLensOk_subset hsub r.lens, hsz, htmp, hm1,
      fun tmp' m' htl' hperm _ hm' => ?_⟩)
  exact hk tmp' m' (viv_rel_of_tmp r htl') hperm
    (viv_merge_x hsub vivFullArrs_nodup vivSiftCountsArrs_nodup rfl
      (fun a ha => by cases a <;> first | exact absurd (by decide) ha | rfl) hm')

public theorem viv_rel_reuse_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {cref sz : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hReuse : Γ.Has "kissat_vivify_reuse_prefix" vivReusePrefixSpec)
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext)
    (hsz : sz.toNat ≤ h.max_vars.toNat)
    (htmp : ∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [] → Expr Val Cont rs)
    (hk : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 ext0 h' vs' ext →
      h'.oom = h.oom → vs'.tmp_lits = vs.tmp_lits → vs'.arena = vs.arena →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_reuse_prefix" [i64, i32, i32] []
      (Arg.var hp, Arg.var cref, Arg.var sz, ()) k) m := by
  have hsub : vivReusePrefixArrs ⊆ vivFullArrs := by decide
  have hm1 := viv_carve_x hsub vivFullArrs_nodup vivReusePrefixArrs_nodup hm
  have htr_len : vs.trail.length = h.max_vars.toNat := r.lens .trail (by decide)
  have hte_len : h.trail_end.toNat ≤ vs.trail.length := by
    rw [htr_len]; exact Nat.le_trans r.bounds.trail_end_le r.bounds.cur_vars_le
  refine wp_call_of_spec _ _ (hReuse (hp, cref, sz, ()) m _ X
    ⟨h, vs, array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ vivReusePrefixArrs)) vs ⋆ R,
      r.bounds.max_vars_lt, r.bounds.cur_vars_le, r.bounds.trail_end_le,
      r.core.cur_level_le, hsz, viv_arrLensOk_subset hsub r.lens,
      coreWitnessInv_toBacktrackTrailInv r.core hte_len, htmp, hm1,
      fun h' vs' m' hmeta hlen' htmp' _ _ hft hun _ hdisj hm' => ?_⟩)
  have har' : vs'.arena = vs.arena := hun .arena (by decide)
  have hm_m := viv_merge_x hsub vivFullArrs_nodup vivReusePrefixArrs_nodup hmeta.cfg hun hm'
  rcases hdisj with ⟨hh', hvs'⟩ | ⟨tlvl, hlt, hbt, hh'⟩
  · subst hh' hvs'; exact hk h' vs' m' r rfl htmp' har' hm_m
  · have hcfg := hmeta.cfg
    have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
    have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
    have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
    have ⟨_, _, _, _, _, _, _, _, _, hte_le, hpr_le, _⟩ := hbt
    have hdb' : DenseHdrBounds h' :=
      { max_vars_lt := by rw [hmv]; exact r.bounds.max_vars_lt
        arena_cap_lt := by rw [hac]; exact r.bounds.arena_cap_lt
        wcap_lt := by rw [hwc]; exact r.bounds.wcap_lt
        cur_vars_le := by rw [hmeta.cur_vars, hmv]; exact r.bounds.cur_vars_le
        arena_len_le := by rw [hmeta.arena_len, hac]; exact r.bounds.arena_len_le
        wlen_le := by rw [hmeta.wlen, hwc]; exact r.bounds.wlen_le
        trail_end_le := by
          have : h'.trail_end.toNat ≤ h.trail_end.toNat := by
            rw [hh']; exact hte_le
          rw [hmeta.cur_vars]; exact Nat.le_trans this r.bounds.trail_end_le
        propagated_le := by
          have : h'.propagated.toNat ≤ h'.trail_end.toNat := by
            rw [hh']; exact hpr_le
          exact this }
    have hcl' : h'.cur_level = tlvl := by rw [hh']; cases h; rfl
    have hbt' : BacktrackPost h vs.values vs.phases_target vs.phases_best vs.level vs.reason
        vs.trail vs.trail_pos vs.frame_trail vs.heap vs.pos tlvl h'.heap_len h'.unassigned
        h'.q_search_idx h'.q_search_stamp h'.trail_end h'.propagated vs'.values vs'.phases_target
        vs'.phases_best vs'.level vs'.reason vs'.trail vs'.trail_pos vs'.heap vs'.pos := hbt
    have hw' := coreWitnessInv_of_backtrack (h' := h') (vs' := vs') r.core hte_len hlt
      hmeta.cur_vars hmeta.arena_len hmeta.wlen hmeta.dense_mode hmeta.inconsistent hcl'
      har' (hun .watch_vec (by decide)) (hun .watch_stk (by decide)) hft hbt'
    have hlm_eq : vs'.lit_mark = vs.lit_mark := hun .lit_mark (by decide)
    have hmrk_eq : vs'.mark = vs.mark := hun .mark (by decide)
    have r1 : VivRel F0 F_cur hp h vs ext h' vs' ext :=
      ⟨hcfg, r.m6, vivM6Rel_refl ext, hdb', viv_capBounds_of_cfgEq hcfg r.cap,
        viv_arrLensOk_merge hcfg r.lens hlen' hun, hw',
        by rw [hmeta.arena_len, har']; exact r.nodup,
        by rw [hmv, hlm_eq]; exact r.lm,
        by rw [hmv, hmrk_eq]; exact r.mrk,
        hmeta.dense_mode.trans r.dm, hmeta.cur_vars, hmeta.probing,
        by rw [hmeta.fuel]; exact Nat.le_refl _, hmeta.arena_len, hmeta.tmp_len,
        hmeta.min_clr_len, hmeta.extend_len,
        fun hdw0 => viv_denseWatchLargeOk_of_arenaKeep hdw0 hmeta.dense_mode hmeta.cur_vars
          hmeta.arena_len (fun ho => hmeta.oom.symm.trans ho) (hun .watch_vec (by decide))
          (hun .watch_stk (by decide)) (by rw [hmeta.arena_len, har'])
          (fun _ _ => by rw [har']; exact ⟨rfl, rfl, rfl⟩),
        by rw [hmeta.arena_len, har'], hun .red_refs (by decide),
        fun a ha => hun a (fun hs => ha (hsub hs))⟩
    exact hk h' vs' m' (r.trans r1) hmeta.oom htmp' har' hm_m

public theorem viv_rel_best_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {sz : BitVec 32}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hBest : Γ.Has "kissat_vivify_best_implied" vivBestImpliedSpec)
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext)
    (hsz : sz.toNat ≤ h.max_vars.toNat)
    (htmp : ∀ k < sz.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [i32] → Expr Val Cont rs)
    (hk : ∀ bi : BitVec 32,
      (bi ≠ 0xFFFFFFFF#32 → bi.toNat < 2 * h.cur_vars.toNat ∧ vs.values[bi.toNat]?.getD 0#8 = 1#8) →
      wp Γ Q X (k (bi, ())) m) :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_best_implied" [i64, i32] [i32]
      (Arg.var hp, Arg.var sz, ()) k) m := by
  have hsub : vivBestImpliedArrs ⊆ vivFullArrs := by decide
  have hm1 := viv_carve_x hsub vivFullArrs_nodup vivBestImpliedArrs_nodup hm
  exact wp_call_of_spec _ _ (hBest (hp, sz, ()) m _ X
    ⟨h, vs, array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ vivBestImpliedArrs)) vs ⋆ R,
      r.bounds.max_vars_lt, r.bounds.cur_vars_le, hsz,
      viv_arrLensOk_subset hsub r.lens, r.core.vals_domain, htmp, hm1, hk⟩)

public theorem viv_rel_finish_call {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {cref sz implied : BitVec 32} {confl all_done : Bool}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {ext0 ext : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hFinish : Γ.Has "kissat_vivify_finish" vivFinishSpec)
    (hdw0 : DenseWatchLargeOk h0 vs0)
    (r : VivRel F0 F_cur hp h0 vs0 ext0 h vs ext) (hoom : h.oom = 0#64)
    (hsz_le : sz.toNat ≤ h.max_vars.toNat)
    (hcr : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cref.toNat = false)
    (hsz : arenaClauseSize vs.arena cref.toNat = sz.toNat)
    (hperm : ((vs.tmp_lits.take sz.toNat).map BitVec.toNat).Perm
      (arenaClauseLits vs.arena cref.toNat))
    (hcok : confl = true → VivConflictOk F_cur h vs)
    (himp : confl = false → implied ≠ 0xFFFFFFFF#32 →
      implied.toNat < 2 * h.cur_vars.toNat ∧ vs.values[implied.toNat]?.getD 0#8 = 1#8)
    (hall : confl = false → implied = 0xFFFFFFFF#32 → all_done = true →
      h.confl_type = 0#64 ∧
      ∀ l ∈ arenaClauseLits vs.arena cref.toNat, vs.values[l]?.getD 0#8 = 0xFF#8)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ (rv : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr) (vs' : ArrVals)
      (m' : Mem 64),
      VivRel F0 F_cur hp h0 vs0 ext0 h' vs' ext' →
      (rv = 1#64 ∨ rv = 2#64 ∨ rv = 20#64) → (rv = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      wp Γ Q X (k (rv, ())) m') :
    wp Γ Q X (@Expr.call Val Cont rs "kissat_vivify_finish" [i64, i32, i32, .bool, i32, .bool]
      [i64] (Arg.var hp, Arg.var cref, Arg.var sz, Arg.var confl, Arg.var implied,
        Arg.var all_done, ()) k) m := by
  refine wp_call_of_spec _ _ (hFinish (hp, cref, sz, confl, implied, all_done, ()) m _ X
    ⟨F0, F_cur, ext, h, vs, R, r.m6, r.bounds, r.cap, r.lens, r.core,
      r.nodup, r.dw hdw0, r.lm, r.mrk, r.dm, hoom, hsz_le, hcr, hng, hsz, hperm, hcok, himp,
      hall, hm, fun rv ext' h' vs' m' hcfg hm6' hmrel' hdb' hlen' hw' hnd' hlm' hmrk' hdm'
        hcv' hpb' hfl' hal' htl' hmcl' hext' hdw' harefs' hrr' hun' hret huns hm' => ?_⟩)
  exact hk rv ext' h' vs' m'
    (r.trans ⟨hcfg, hm6', hmrel', hdb', viv_capBounds_of_cfgEq hcfg r.cap, hlen', hw', hnd',
      hlm', hmrk', hdm', hcv', hpb', hfl', hal', htl', hmcl', hext', hdw', harefs', hrr', hun'⟩)
    hret huns hm'

/-- Merge an updated `ArrSet h sub vs'` back into `ArrSet h vivFullArrs vs'`. -/
public theorem viv_rel_merge_tags {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs vs' : ArrVals} (sub : List ArrayFieldTag) (hsub : sub ⊆ vivFullArrs) (hnd : sub.Nodup)
    (hun : ∀ a, a ∉ sub → vs' a = vs a) (R : Mem 64 → Prop) {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h sub vs' ⋆
      (array64 (hp - 2304#64) ext ⋆ ArrSet h (vivFullArrs.filter (· ∉ sub)) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs' ⋆ R) m := by
  have hrest : ArrSet h (vivFullArrs.filter (· ∉ sub)) vs =
      ArrSet h (vivFullArrs.filter (· ∉ sub)) vs' :=
    (ArrSet.congr_vals fun a ha => hun a (by
      simp only [List.mem_filter, decide_not, Bool.not_eq_true',
        decide_eq_false_iff_not] at ha
      exact ha.2)).symm
  rw [hrest] at hm
  exact viv_merge_x hsub vivFullArrs_nodup hnd (FullHdr.CfgEq.refl h) hun (by framecalc using hm)

private theorem viv_arrSet_1 (h : FullHdr) (t : ArrayFieldTag) (vs : ArrVals) :
    ArrSet h [t] vs = arrAtom h t vs := by
  simp only [ArrSet, List.map, ArrSet.sepL, sep_emp]

private theorem viv_arrSet_2 (h : FullHdr) (t1 t2 : ArrayFieldTag) (vs : ArrVals) :
    ArrSet h [t1, t2] vs = (arrAtom h t1 vs ⋆ arrAtom h t2 vs) := by
  simp only [ArrSet, List.map, ArrSet.sepL, sep_emp]

/-- Expose `array` for `arena` out of the full Vivify footprint. -/
public theorem viv_arena_carve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ [ArrayFieldTag.arena])) vs ⋆ R)) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.arena] (by decide) (by decide), viv_arrSet_1] at hm
  exact hm

/-- Fold read-only `arena` back into the full Vivify footprint. -/
public theorem viv_arena_uncarve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ [ArrayFieldTag.arena])) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.arena] (by decide) (by decide), viv_arrSet_1]
  exact hm

/-- Fold an updated `arena` array back into the full Vivify footprint. -/
public theorem viv_arena_merge {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {ar' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar' ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ [ArrayFieldTag.arena])) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h vivFullArrs { vs with arena := ar' } ⋆ R) m := by
  refine viv_rel_merge_tags (vs := vs) [ArrayFieldTag.arena] (by decide) (by decide)
    (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) R ?_
  rw [viv_arrSet_1]
  exact hm

/-- Expose `arena` and `tmp_lits` out of the full Vivify footprint. -/
public theorem viv_copy_carve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ [ArrayFieldTag.arena, .tmp_lits])) vs ⋆ R)) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.arena, .tmp_lits] (by decide) (by decide),
    viv_arrSet_2] at hm
  dsimp only [arrAtom] at hm
  framecalc using hm

/-- Fold an updated `tmp_lits` (with unchanged `arena`) back into the full Vivify footprint. -/
public theorem viv_copy_merge {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {tmp' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.tmp_lits tmp' ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ [ArrayFieldTag.arena, .tmp_lits])) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h vivFullArrs { vs with tmp_lits := tmp' } ⋆ R) m := by
  refine viv_rel_merge_tags (vs := vs) [ArrayFieldTag.arena, .tmp_lits] (by decide) (by decide)
    (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) R ?_
  rw [viv_arrSet_2]
  dsimp only [arrAtom]
  framecalc using hm

/-- Expose `tmp_lits` and `values` out of the full Vivify footprint. -/
public theorem viv_tv_carve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.values vs.values ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ [ArrayFieldTag.tmp_lits, .values])) vs ⋆ R)) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.tmp_lits, .values] (by decide) (by decide),
    viv_arrSet_2] at hm
  dsimp only [arrAtom] at hm
  framecalc using hm

/-- Fold read-only `tmp_lits` and `values` back into the full Vivify footprint. -/
public theorem viv_tv_uncarve {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i8) h.values vs.values ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (vivFullArrs.filter (· ∉ [ArrayFieldTag.tmp_lits, .values])) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h vivFullArrs vs ⋆ R) m := by
  rw [viv_rel_carve_tags [ArrayFieldTag.tmp_lits, .values] (by decide) (by decide), viv_arrSet_2]
  dsimp only [arrAtom]
  framecalc using hm

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
