/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-! ## 1. `CommitHdrRel`, `FactorHdrBounds`, and `ArrLensOk` -/

/-- `h` agrees with `h0` on every field outside the `17` `factorCommitHdr` outputs. -/
@[expose] public def CommitHdrRel (h0 h : FullHdr) : Prop :=
  h = factorCommitHdr h0
    h.cur_vars h.arena_len h.arena_garbage h.wlen h.wusable
    h.trail_end h.unassigned h.unflushed h.num_irred h.num_binary
    h.heap_len h.q_first h.q_last h.inconsistent h.oom h.bva_cnt h.res_sz

public theorem commitHdrRel_refl (h : FullHdr) : CommitHdrRel h h := by
  cases h; rfl

public theorem commitHdrRel_trans {h0 h1 h2 : FullHdr}
    (h01 : CommitHdrRel h0 h1) (h12 : CommitHdrRel h1 h2) : CommitHdrRel h0 h2 := by
  rw [h12, h01]; cases h0; rfl

public theorem commitHdrRel_cfgEq {h0 h : FullHdr} (hr : CommitHdrRel h0 h) :
    h0.CfgEq h := by
  rw [hr]; exact factorCommitHdr_cfgEq h0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

public theorem commitHdrRel_max_vars {h0 h : FullHdr} (hr : CommitHdrRel h0 h) :
    h.max_vars = h0.max_vars := by rw [hr]; cases h0; rfl

public theorem commitHdrRel_arena_cap {h0 h : FullHdr} (hr : CommitHdrRel h0 h) :
    h.arena_cap = h0.arena_cap := by rw [hr]; cases h0; rfl

public theorem commitHdrRel_wcap {h0 h : FullHdr} (hr : CommitHdrRel h0 h) :
    h.wcap = h0.wcap := by rw [hr]; cases h0; rfl

public theorem commitHdrRel_scratch_cap {h0 h : FullHdr} (hr : CommitHdrRel h0 h) :
    h.scratch_cap = h0.scratch_cap := by rw [hr]; cases h0; rfl

public theorem commitHdrRel_dense_mode {h0 h : FullHdr} (hr : CommitHdrRel h0 h) :
    h.dense_mode = h0.dense_mode := by rw [hr]; cases h0; rfl

public theorem commitHdrRel_cur_level {h0 h : FullHdr} (hr : CommitHdrRel h0 h) :
    h.cur_level = h0.cur_level := by rw [hr]; cases h0; rfl

public theorem commitHdrRel_propagated {h0 h : FullHdr} (hr : CommitHdrRel h0 h) :
    h.propagated = h0.propagated := by rw [hr]; cases h0; rfl

public theorem commitHdrRel_set_cur_vars {h0 h : FullHdr} (hr : CommitHdrRel h0 h)
    (v : BitVec 64) : CommitHdrRel h0 (h.set_cur_vars v) := by
  rw [hr]; cases h0; rfl

public theorem commitHdrRel_set_arena_len {h0 h : FullHdr} (hr : CommitHdrRel h0 h)
    (v : BitVec 64) : CommitHdrRel h0 (h.set_arena_len v) := by
  rw [hr]; cases h0; rfl

public theorem commitHdrRel_set_arena_garbage {h0 h : FullHdr} (hr : CommitHdrRel h0 h)
    (v : BitVec 64) : CommitHdrRel h0 (h.set_arena_garbage v) := by
  rw [hr]; cases h0; rfl

public theorem commitHdrRel_set_wusable {h0 h : FullHdr} (hr : CommitHdrRel h0 h)
    (v : BitVec 64) : CommitHdrRel h0 (h.set_wusable v) := by
  rw [hr]; cases h0; rfl

public theorem commitHdrRel_set_num_irred {h0 h : FullHdr} (hr : CommitHdrRel h0 h)
    (v : BitVec 64) : CommitHdrRel h0 (h.set_num_irred v) := by
  rw [hr]; cases h0; rfl

public theorem commitHdrRel_set_num_binary {h0 h : FullHdr} (hr : CommitHdrRel h0 h)
    (v : BitVec 64) : CommitHdrRel h0 (h.set_num_binary v) := by
  rw [hr]; cases h0; rfl

public theorem commitHdrRel_set_inconsistent {h0 h : FullHdr} (hr : CommitHdrRel h0 h)
    (v : BitVec 64) : CommitHdrRel h0 (h.set_inconsistent v) := by
  rw [hr]; cases h0; rfl

public theorem commitHdrRel_set_oom {h0 h : FullHdr} (hr : CommitHdrRel h0 h)
    (v : BitVec 64) : CommitHdrRel h0 (h.set_oom v) := by
  rw [hr]; cases h0; rfl

public theorem commitHdrRel_set_bva_cnt {h0 h : FullHdr} (hr : CommitHdrRel h0 h)
    (v : BitVec 64) : CommitHdrRel h0 (h.set_bva_cnt v) := by
  rw [hr]; cases h0; rfl

public theorem commitHdrRel_defragHdr {h0 h : FullHdr} (hr : CommitHdrRel h0 h)
    (wl' : BitVec 64) : CommitHdrRel h0 (defragHdr h wl') := by
  rw [hr]; cases h0; rfl

public theorem commitHdrRel_pushWatchHdr {h0 h : FullHdr} (hr : CommitHdrRel h0 h)
    (wl' wu' : BitVec 64) : CommitHdrRel h0 (pushWatchHdr h wl' wu') := by
  rw [hr]; cases h0; rfl

public theorem commitHdrRel_initFresh {h0 h : FullHdr} (hr : CommitHdrRel h0 h)
    (unass' hl' qf' ql' : BitVec 64) :
    CommitHdrRel h0
      ((((h.set_unassigned unass').set_heap_len hl').set_q_first qf').set_q_last ql') := by
  rw [hr]; cases h0; rfl

public theorem commitHdrRel_assignHdrSet {h0 h : FullHdr} (hr : CommitHdrRel h0 h)
    (lit : BitVec 32) (fl : List (BitVec 32)) (alvl : BitVec 32) :
    CommitHdrRel h0 (assignHdrSet h lit fl alvl) := by
  rw [hr]; cases h0; rfl

public theorem factorHdrBounds_of_rel {h0 h : FullHdr} (hb0 : FactorHdrBounds h0)
    (hr : CommitHdrRel h0 h)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hwl : h.wlen.toNat ≤ h.wcap.toNat)
    (hte : h.trail_end.toNat ≤ h.cur_vars.toNat)
    (hpr : h.propagated.toNat ≤ h.trail_end.toNat) :
    FactorHdrBounds h := by
  refine ⟨⟨?_, ?_, ?_, hcv, hal, hwl, hte, hpr⟩, ?_⟩
  · rw [commitHdrRel_max_vars hr]; exact hb0.max_vars_lt
  · rw [commitHdrRel_arena_cap hr]; exact hb0.arena_cap_lt
  · rw [commitHdrRel_wcap hr]; exact hb0.wcap_lt
  · rw [commitHdrRel_scratch_cap hr]; exact hb0.scratch_cap_lt

public theorem factorHdrBounds_of_watch {h0 h : FullHdr} (hb0 : FactorHdrBounds h0)
    (hr : CommitHdrRel h0 h) (hw : WatchHdrBounds h)
    (hal : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hte : h.trail_end.toNat ≤ h.cur_vars.toNat)
    (hpr : h.propagated.toNat ≤ h.trail_end.toNat) :
    FactorHdrBounds h :=
  factorHdrBounds_of_rel hb0 hr hw.cur_vars_le hal hw.wlen_le hte hpr

public theorem factorHdrBounds_set_cur_vars_le {h : FullHdr} (hb : FactorHdrBounds h)
    {cv' : BitVec 64} (hle : h.cur_vars.toNat ≤ cv'.toNat)
    (hmax : cv'.toNat ≤ h.max_vars.toNat) : FactorHdrBounds (h.set_cur_vars cv') :=
  ⟨⟨hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt, hmax, hb.arena_len_le,
    hb.wlen_le, Nat.le_trans hb.trail_end_le hle, hb.propagated_le⟩, hb.scratch_cap_lt⟩

public theorem factorHdrBounds_set_arena_garbage {h : FullHdr} (hb : FactorHdrBounds h)
    (v : BitVec 64) : FactorHdrBounds (h.set_arena_garbage v) :=
  ⟨⟨hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt, hb.cur_vars_le, hb.arena_len_le,
    hb.wlen_le, hb.trail_end_le, hb.propagated_le⟩, hb.scratch_cap_lt⟩

public theorem factorHdrBounds_set_num_irred {h : FullHdr} (hb : FactorHdrBounds h)
    (v : BitVec 64) : FactorHdrBounds (h.set_num_irred v) :=
  factorHdrBounds_of_rel hb (commitHdrRel_set_num_irred (commitHdrRel_refl h) v)
    hb.cur_vars_le hb.arena_len_le hb.wlen_le hb.trail_end_le hb.propagated_le

public theorem factorHdrBounds_set_num_binary {h : FullHdr} (hb : FactorHdrBounds h)
    (v : BitVec 64) : FactorHdrBounds (h.set_num_binary v) :=
  factorHdrBounds_of_rel hb (commitHdrRel_set_num_binary (commitHdrRel_refl h) v)
    hb.cur_vars_le hb.arena_len_le hb.wlen_le hb.trail_end_le hb.propagated_le

public theorem factorHdrBounds_set_inconsistent {h : FullHdr} (hb : FactorHdrBounds h)
    (v : BitVec 64) : FactorHdrBounds (h.set_inconsistent v) :=
  factorHdrBounds_of_rel hb (commitHdrRel_set_inconsistent (commitHdrRel_refl h) v)
    hb.cur_vars_le hb.arena_len_le hb.wlen_le hb.trail_end_le hb.propagated_le

public theorem factorHdrBounds_set_oom {h : FullHdr} (hb : FactorHdrBounds h)
    (v : BitVec 64) : FactorHdrBounds (h.set_oom v) :=
  factorHdrBounds_of_rel hb (commitHdrRel_set_oom (commitHdrRel_refl h) v)
    hb.cur_vars_le hb.arena_len_le hb.wlen_le hb.trail_end_le hb.propagated_le

public theorem factorHdrBounds_set_bva_cnt {h : FullHdr} (hb : FactorHdrBounds h)
    (v : BitVec 64) : FactorHdrBounds (h.set_bva_cnt v) :=
  factorHdrBounds_of_rel hb (commitHdrRel_set_bva_cnt (commitHdrRel_refl h) v)
    hb.cur_vars_le hb.arena_len_le hb.wlen_le hb.trail_end_le hb.propagated_le

public theorem factorHdrBounds_initFresh {h : FullHdr} (hb : FactorHdrBounds h)
    (unass' hl' qf' ql' : BitVec 64) :
    FactorHdrBounds
      ((((h.set_unassigned unass').set_heap_len hl').set_q_first qf').set_q_last ql') :=
  ⟨⟨hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt, hb.cur_vars_le, hb.arena_len_le,
    hb.wlen_le, hb.trail_end_le, hb.propagated_le⟩, hb.scratch_cap_lt⟩

public theorem watchHdrBounds_of_factor {h : FullHdr} (hb : FactorHdrBounds h) :
    WatchHdrBounds h :=
  ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩

public theorem hdr_rel_ptrs {h0 h : FullHdr} (hr : CommitHdrRel h0 h) :
    h.values = h0.values ∧ h.watch_vec = h0.watch_vec ∧ h.arena = h0.arena ∧
    h.watch_stk = h0.watch_stk ∧ h.tmp_lits = h0.tmp_lits ∧ h.wsort = h0.wsort ∧
    h.flags = h0.flags ∧ h.repr = h0.repr ∧ h.scratch_buf = h0.scratch_buf := by
  dsimp only [CommitHdrRel] at hr; have h1 := congrArg FullHdr.values hr
  have h2 := congrArg FullHdr.watch_vec hr; have h3 := congrArg FullHdr.arena hr
  have h4 := congrArg FullHdr.watch_stk hr; have h5 := congrArg FullHdr.tmp_lits hr
  have h6 := congrArg FullHdr.wsort hr; have h7 := congrArg FullHdr.flags hr
  have h8 := congrArg FullHdr.repr hr; have h9 := congrArg FullHdr.scratch_buf hr
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

public theorem expectedArrLen_commitRel {h0 h : FullHdr} (hr : CommitHdrRel h0 h)
    (a : ArrayFieldTag) : expectedArrLen h a = expectedArrLen h0 a := by
  rw [hr]; cases h0; cases a <;> rfl

public theorem arrLensOk_of_commitRel {h0 h : FullHdr} {arrs : List ArrayFieldTag}
    {vs0 vs : ArrVals} (hr : CommitHdrRel h0 h) (hl : ArrLensOk h0 arrs vs0)
    (hlen : ∀ a ∈ arrs, (vs.get a).length = (vs0.get a).length) :
    ArrLensOk h arrs vs := by
  intro a ha
  rw [expectedArrLen_commitRel hr a, hlen a ha]
  exact hl a ha

public theorem arrLensOk_set_same_len {h : FullHdr} {arrs : List ArrayFieldTag}
    {vs : ArrVals} (hl : ArrLensOk h arrs vs) {a : ArrayFieldTag}
    {xs : List (Val (ArrayFieldTag.elemTy a))} (hlen : xs.length = (vs.get a).length) :
    ArrLensOk h arrs (vs.set a xs) := by
  intro b hb
  by_cases hba : b = a
  · subst hba; simpa [ArrVals.get_set_self, hlen] using hl b hb
  · cases a <;> cases b <;>
      first | exact absurd rfl hba | simpa [ArrVals.get, ArrVals.set] using hl _ hb

public theorem arrLensOk_set_elem {h : FullHdr} {arrs : List ArrayFieldTag}
    {vs : ArrVals} (hl : ArrLensOk h arrs vs) {a : ArrayFieldTag}
    {i : Nat} {v : Val (ArrayFieldTag.elemTy a)} :
    ArrLensOk h arrs (vs.set a ((vs.get a).set i v)) :=
  arrLensOk_set_same_len hl (List.length_set ..)

/-! ## 2. `MrkZero`, Arena Clause Preservation, and BitVec Arithmetic -/

public theorem mrkZero_of_rel {h0 h : FullHdr} {vs0 vs : ArrVals}
    (hr : CommitHdrRel h0 h) (hm0 : MrkZero h0 vs0)
    (hmk : ∀ v < h0.max_vars.toNat, vs.mark[v]? = vs0.mark[v]?) :
    MrkZero h vs := by
  intro v hv
  have hv0 : v < h0.max_vars.toNat := by rwa [← commitHdrRel_max_vars hr]
  rw [hmk v hv0]
  exact hm0 v hv0

public theorem mrkZero_hdr {h0 h : FullHdr} {vs : ArrVals}
    (hr : CommitHdrRel h0 h) (hm0 : MrkZero h0 vs) : MrkZero h vs :=
  mrkZero_of_rel hr hm0 fun _ _ => rfl

private theorem arenaScanRefs_succ (ar : List (BitVec 32)) (alen pos fuel : Nat) :
    arenaScanRefs ar alen pos (fuel + 1) =
      if pos + 3 ≤ alen then
        pos :: arenaScanRefs ar alen (arenaNextOff ar alen pos) fuel
      else [] :=
  arenaScanRefs.eq_2 ar alen pos fuel

private theorem arenaScanRefs_pos_le {ar : List (BitVec 32)} {al : Nat} :
    ∀ (fuel pos r : Nat), r ∈ arenaScanRefs ar al pos fuel → pos ≤ r := by
  intro fuel
  induction fuel with
  | zero => intro pos r hr; simp [arenaScanRefs] at hr
  | succ k ih =>
    intro pos r hr
    rw [arenaScanRefs_succ] at hr
    by_cases hpos : pos + 3 ≤ al
    · simp only [hpos, ↓reduceIte, List.mem_cons] at hr
      rcases hr with rfl | htail
      · exact Nat.le_refl _
      · have hle := ih (arenaNextOff ar al pos) r htail
        have hb := (arenaNextOff_bounds (ar := ar) (alen := al) (cref := pos) hpos).1
        omega
    · simp [hpos] at hr

public theorem arenaClauseRefs_disjoint_lt {ar : List (BitVec 32)} {al r1 r2 : Nat}
    (hr1 : r1 ∈ arenaClauseRefs ar al) (hr2 : r2 ∈ arenaClauseRefs ar al)
    (hlt : r1 < r2) : arenaNextOff ar al r1 ≤ r2 := by
  have aux : ∀ (fuel pos : Nat),
      r1 ∈ arenaScanRefs ar al pos fuel → r2 ∈ arenaScanRefs ar al pos fuel →
      arenaNextOff ar al r1 ≤ r2 := by
    intro fuel
    induction fuel with
    | zero => intro pos h1; simp [arenaScanRefs] at h1
    | succ k ih =>
      intro pos h1 h2
      rw [arenaScanRefs_succ] at h1 h2
      by_cases hpos : pos + 3 ≤ al
      · simp only [hpos, ↓reduceIte, List.mem_cons] at h1 h2
        rcases h1 with rfl | h1t <;> rcases h2 with rfl | h2t
        · omega
        · exact arenaScanRefs_pos_le k (arenaNextOff ar al r1) r2 h2t
        · have hb1 := (arenaNextOff_bounds (ar := ar) (alen := al) (cref := r2) hpos).1
          have hle1 := arenaScanRefs_pos_le k (arenaNextOff ar al r2) r1 h1t
          omega
        · exact ih (arenaNextOff ar al pos) h1t h2t
      · simp [hpos] at h1
  exact aux al 0 hr1 hr2

public theorem arenaClauseSize_markGarb {ar : List (BitVec 32)} {cref r : Nat}
    (hne : cref ≠ r + 2) :
    arenaClauseSize (ar.set cref (arenaHdr ar cref ||| 524288#32)) r =
      arenaClauseSize ar r := by
  unfold arenaClauseSize
  rw [List.getElem?_set_ne hne]

public theorem arenaClauseProps_of_prefix_eq {F_cur : List (List Nat)} {cv al0 r : Nat}
    {ar ar' : List (BitVec 32)} (hinv : ArenaClausesInv F_cur cv al0 ar)
    (hr : r ∈ arenaClauseRefs ar al0) (hal : al0 ≤ ar.length) (hal' : al0 ≤ ar'.length)
    (heq : ∀ i, i < al0 → ar'[i]? = ar[i]?) :
    arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := by
  have hwf := hinv.refs_wf r hr
  have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
    unfold arenaClauseSize
    rw [heq (r + 2) (by omega)]
  refine ⟨hsz, ?_⟩
  exact arenaClauseLits_eq_of_hold (by omega) (by rw [hsz]; omega) hsz
    fun q hq => heq (r + 3 + q) (by omega)

public theorem arenaClauseProps_markGarb {F_cur : List (List Nat)} {cv al cref r : Nat}
    {ar : List (BitVec 32)} (hinv : ArenaClausesInv F_cur cv al ar) (hal : al ≤ ar.length)
    (hcref : cref ∈ arenaClauseRefs ar al) (hr : r ∈ arenaClauseRefs ar al) :
    let ar' := ar.set cref (arenaHdr ar cref ||| 524288#32)
    arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := by
  intro ar'
  have hwf_c := hinv.refs_wf cref hcref; have hwf_r := hinv.refs_wf r hr
  have hdisj : ∀ off, 2 ≤ off → off < 3 + arenaClauseSize ar r → cref ≠ r + off :=
    fun off h2 hlt => by
    rcases Nat.lt_trichotomy cref r with hlt1 | rfl | hgt
    · omega
    · omega
    · have := arenaClauseRefs_disjoint_lt hr hcref hgt; omega
  have hsz : arenaClauseSize ar' r = arenaClauseSize ar r :=
    arenaClauseSize_markGarb (hdisj 2 (by omega) (by omega))
  refine ⟨hsz, arenaClauseLits_eq_of_hold (by omega)
    (by simp only [ar', List.length_set]; rw [hsz]; omega) hsz
    fun q hq => by
      simpa only [Nat.add_assoc] using List.getElem?_set_ne (hdisj (3 + q) (by omega) (by omega))⟩

public theorem arenaClauseLits_length {ar : List (BitVec 32)} {r len : Nat}
    (hlen : len = arenaClauseSize ar r) (hbd : r + 3 + len ≤ ar.length) :
    (arenaClauseLits ar r).length = len := by
  unfold arenaClauseLits; simp [List.length_take, List.length_drop, ← hlen]; omega

public theorem arenaClauseRefs_mono_trans {ar0 ar1 ar2 : List (BitVec 32)} {al0 al1 al2 : Nat}
    (h01 : ∀ r ∈ arenaClauseRefs ar0 al0, r ∈ arenaClauseRefs ar1 al1)
    (h12 : ∀ r ∈ arenaClauseRefs ar1 al1, r ∈ arenaClauseRefs ar2 al2) :
    ∀ r ∈ arenaClauseRefs ar0 al0, r ∈ arenaClauseRefs ar2 al2 :=
  fun r hr => h12 r (h01 r hr)

public theorem bv32_mask_7fffffff_toNat_eq {w : BitVec 32}
    (hbit : (w &&& 0x80000000#32) = 0#32) :
    (w &&& 0x7FFFFFFF#32).toNat = w.toNat := by
  have hmsb : w.msb = false := by
    have h0 := congrArg (fun x : BitVec 32 => x[31]) hbit
    have hm : (0x80000000#32 : BitVec 32)[31] = true := by decide
    rw [BitVec.getElem_and, hm, Bool.and_true] at h0
    simpa [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem] using h0
  have hlt : w.toNat < 2 ^ 31 := by
    rw [BitVec.msb_eq_decide] at hmsb
    simp only [decide_eq_false_iff_not, Nat.not_le] at hmsb
    exact hmsb
  rw [BitVec.toNat_and]
  have hm : (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 := rfl
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

public theorem bv32_lit_bin_tag_props {l : BitVec 32} (hlt : l.toNat < 2 ^ 31 - 1) :
    ((l ||| 0x80000000#32) &&& 0x80000000#32) ≠ 0#32 ∧
      (l ||| 0x80000000#32) ≠ 0xFFFFFFFF#32 ∧
        ((l ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat = l.toNat := by
  have h := bv32_lit_tag_toNat hlt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h

public theorem bv32_var_ushift1 {l : BitVec 32} {n : Nat} (hlt : l.toNat < 2 * n) :
    (l >>> 1#32).toNat = l.toNat / 2 ∧ l.toNat / 2 < n := by
  have h1 : (l >>> 1#32).toNat = l.toNat / 2 := by
    rw [FC.Wnf.toNat_ushiftRight_bv]
    simp [Nat.pow_one]
  exact ⟨h1, by omega⟩

public theorem bv32_not_toNat {l : BitVec 32} :
    (l ^^^ 1#32).toNat = l.toNat ^^^ 1 := by
  rw [BitVec.toNat_xor]; simp

public theorem bv32_not_lt_two_mul {l : BitVec 32} {n : Nat} (hlt : l.toNat < 2 * n) :
    (l ^^^ 1#32).toNat < 2 * n := by
  have hshift : (l ^^^ 1#32) >>> (1 : Nat) = l >>> (1 : Nat) := by
    rw [BitVec.ushiftRight_xor_distrib]
    have h0 : (1#32 : BitVec 32) >>> (1 : Nat) = 0#32 := by decide
    rw [h0, BitVec.xor_zero]
  have hdiv : (l ^^^ 1#32).toNat / 2 = l.toNat / 2 := by
    have h1 := congrArg BitVec.toNat hshift
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_one] at h1
    exact h1
  omega

public theorem bv32_shl1_toNat {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x <<< 1#32).toNat = 2 * x.toNat := by
  change (x <<< (1 : Nat)).toNat = 2 * x.toNat
  rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega

public theorem bv32_var_toNat (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  change (x >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight]; simp [Nat.shiftRight_eq_div_pow]

public theorem bv64_shl1_toNat {x : BitVec 32} :
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32).toNat = 2 * x.toNat := by
  have hx := x.isLt; rw [show BitVec.signExtend 64 1#32 = 1#64 by decide]
  change (BitVec.setWidth 64 x <<< (1 : Nat)).toNat = 2 * x.toNat
  rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega

public theorem bv64_shl1_add1_toNat' {x : BitVec 32} :
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32 + 1#64).toNat = 2 * x.toNat + 1 := by
  have hx := x.isLt; rw [BitVec.toNat_add, bv64_shl1_toNat]; have h1 : (1#64).toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega)]

public theorem bv32_not_sgt0_of_eq_false {xs : List (BitVec 8)} {i : Nat}
    (hi : i < xs.length) (h : (0#32 : BitVec 32).slt (BitVec.signExtend 32 xs[i]) = false) :
    ¬((0#32 : BitVec 32).slt (BitVec.signExtend 32 (xs[i]?.getD 0#8)) = true) := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some, h]; decide

public theorem bv32_not_slt0_of_eq_false {xs : List (BitVec 8)} {i : Nat}
    (hi : i < xs.length) (h : (BitVec.signExtend 32 xs[i]).slt 0#32 = false) :
    ¬((BitVec.signExtend 32 (xs[i]?.getD 0#8)).slt 0#32 = true) := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some, h]; decide

public theorem bv32_slt0_of_eq_true {xs : List (BitVec 8)} {i : Nat}
    (hi : i < xs.length) (h : (BitVec.signExtend 32 xs[i]).slt 0#32 = true) :
    (BitVec.signExtend 32 (xs[i]?.getD 0#8)).slt 0#32 = true := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]; exact h

public theorem bv32_even_xor_1 {x : BitVec 32} {n : Nat} (hx : x.toNat = 2 * n) :
    (x ^^^ 1#32).toNat = 2 * n + 1 := by
  change x.toNat ^^^ 1 = 2 * n + 1; rw [hx]; apply Nat.eq_of_testBit_eq; intro i; cases i with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    simp [show (2 * n) / 2 = n by omega, show (2 * n + 1) / 2 = n by omega,
      show (1 : Nat) / 2 = 0 by decide]

public theorem bv32_msb_zero {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x &&& 0x80000000#32) = 0#32 := BitVec.eq_of_toNat_eq (by
  change x.toNat &&& (2 ^ 31) = 0; apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 31
  · simp [show Nat.testBit (2 ^ 31) i = false from by
      rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)]
  · by_cases heq : i = 31
    · subst heq; rw [Nat.testBit_lt_two_pow hx]; decide
    · simp [show Nat.testBit (2 ^ 31) i = false from by
        rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)])

public theorem bv32_shl1_or1_toNat {v : BitVec 32} (hv : v.toNat < 2 ^ 31) :
    ((v <<< 1#32) ||| 1#32).toNat = 2 * v.toNat + 1 := by
  have h_eq : (v <<< 1#32) ||| 1#32 = (v <<< 1#32) ^^^ 1#32 := by
    ext i hi
    by_cases h0 : i = 0
    · subst h0; simp
    · have h1b : (1 : Nat).testBit i = false := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow h0)]
      simp [BitVec.getElem_eq_testBit_toNat, h1b]
  rw [h_eq]; exact bv32_even_xor_1 (bv32_shl1_toNat hv)

public theorem bv64_add_u32_toNat {x : BitVec 64} {y : BitVec 32}
    (hb : x.toNat + y.toNat < 2 ^ 64) : (x + BitVec.setWidth 64 y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left ..) hb), Nat.mod_eq_of_lt hb]

/-! ## 3. `FactorRowRefOk`, `FactorBvaCommittedOk`, and Phase 3 Compaction -/

public theorem factorRowRefOk_mono {cv0 cv mv al0 al : Nat} {ar0 ar : List (BitVec 32)}
    {w : BitVec 32} (hok : FactorRowRefOk cv0 mv al0 ar0 w) (hcv : cv0 ≤ cv)
    (hal : w.toNat ∈ arenaClauseRefs ar0 al0 →
      w.toNat ∈ arenaClauseRefs ar al ∧
        arenaClauseSize ar w.toNat = arenaClauseSize ar0 w.toNat ∧
        arenaClauseLits ar w.toNat = arenaClauseLits ar0 w.toNat) :
    FactorRowRefOk cv mv al ar w := by
  unfold FactorRowRefOk at hok ⊢
  by_cases hbin : w &&& 0x80000000#32 ≠ 0#32
  · rw [ite_eq_left hbin] at hok ⊢; omega
  · rw [ite_eq_right hbin] at hok ⊢
    rcases hok with ⟨href, hsz, hlits⟩
    rcases hal href with ⟨href', hsz', hlits'⟩
    refine ⟨href', ?_, ?_⟩
    · rw [hsz']; exact hsz
    · rw [hlits']; intro l hl; exact Nat.lt_of_lt_of_le (hlits l hl) (by omega)

public theorem factorRowRefOk_of_entryOk {F_cur : List (List Nat)} {cv0 cv mv al0 al : Nat}
    {ar0 ar : List (BitVec 32)} {f0 : Nat} {w : BitVec 32} {res : List Nat}
    (hf0 : f0 < 2 * cv0) (hcv : cv0 ≤ cv) (hcv_mv : cv ≤ mv)
    (hres : ∀ x ∈ res, x < 2 * cv0)
    (hnodup : ArenaVarsNodup al0 ar0)
    (hinv : ArenaClausesInv F_cur cv0 al0 ar0)
    (hal0_len : al0 ≤ ar0.length)
    (hent : FactorRowEntryOk F_cur cv0 al0 ar0 f0 w res)
    (hal : w.toNat ∈ arenaClauseRefs ar0 al0 →
      w.toNat ∈ arenaClauseRefs ar al ∧
        arenaClauseSize ar w.toNat = arenaClauseSize ar0 w.toNat ∧
        arenaClauseLits ar w.toNat = arenaClauseLits ar0 w.toNat) :
    FactorRowRefOk cv mv al ar w := by
  unfold FactorRowRefOk
  unfold FactorRowEntryOk at hent
  by_cases hbin : w &&& 0x80000000#32 ≠ 0#32
  · rw [ite_eq_left hbin] at hent ⊢; dsimp only at hent; omega
  · rw [ite_eq_right hbin] at hent ⊢
    rcases hent with ⟨href0, hng, _, _, _, _, hperm⟩
    rcases hal href0 with ⟨href, hsz, hlits⟩
    have hlits_lt : ∀ l ∈ arenaClauseLits ar0 w.toNat, l < 2 * cv0 := by
      intro l hl
      rcases List.mem_cons.mp (hperm.mem_iff.mp hl) with hEq | hresm
      · rw [hEq]; exact hf0
      · exact hres l hresm
    have hnd_orig := hnodup w.toNat href0 hng
    have hhwf := hinv.refs_wf w.toNat href0
    have hlen_eq : (arenaClauseLits ar0 w.toNat).length = arenaClauseSize ar0 w.toNat := by
      simp [arenaClauseLits,
        Nat.min_eq_left (by omega : arenaClauseSize ar0 w.toNat ≤ ar0.length - (w.toNat + 3))]
    have hle_cv0 : arenaClauseSize ar0 w.toNat ≤ cv0 := by
      rw [← hlen_eq, ← List.length_map (f := (· / 2))]
      have hsub : ∀ v ∈ (arenaClauseLits ar0 w.toNat).map (· / 2), v ∈ List.range cv0 := by
        intro v hv
        rcases List.mem_map.mp hv with ⟨l, hl, rfl⟩
        exact List.mem_range.mpr (by have := hlits_lt l hl; omega)
      calc
        ((arenaClauseLits ar0 w.toNat).map (· / 2)).length ≤ (List.range cv0).length :=
          hnd_orig.length_le_of_subset hsub
        _ = cv0 := List.length_range
    refine ⟨href, ?_, ?_⟩
    · rw [hsz]; exact Nat.le_trans (Nat.le_trans hle_cv0 hcv) hcv_mv
    · rw [hlits]; intro l hl; exact Nat.lt_of_lt_of_le (hlits_lt l hl) (by omega)

public theorem factorRowRefOk_markGarb {F_cur : List (List Nat)}
    {cv mv al cref : Nat} {ar : List (BitVec 32)} {w : BitVec 32}
    (hinv : ArenaClausesInv F_cur cv al ar) (hal : al ≤ ar.length)
    (hcref : cref ∈ arenaClauseRefs ar al)
    (hrefs_eq : arenaClauseRefs (ar.set cref (arenaHdr ar cref ||| 524288#32)) al =
      arenaClauseRefs ar al)
    (hok : FactorRowRefOk cv mv al ar w) :
    FactorRowRefOk cv mv al (ar.set cref (arenaHdr ar cref ||| 524288#32)) w :=
  factorRowRefOk_mono hok (Nat.le_refl _) fun hr => by
    have hprops := arenaClauseProps_markGarb hinv hal hcref hr
    rw [hrefs_eq]
    exact ⟨hr, hprops.1, hprops.2⟩

public theorem factorBvaCommittedOk_markGarb {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {bk cref : Nat}
    (hinv : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hal : h.arena_len.toNat ≤ vs.arena.length)
    (hcref : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hrefs_eq : arenaClauseRefs (vs.arena.set cref (arenaHdr vs.arena cref ||| 524288#32))
        h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat)
    (hc : FactorBvaCommittedOk h vs bk) (ag' : BitVec 64) :
    FactorBvaCommittedOk (h.set_arena_garbage ag')
      (vs.set .arena (vs.arena.set cref (arenaHdr vs.arena cref ||| 524288#32))) bk := by
  rcases hc with ⟨hbk, hrsz, hrows⟩
  refine ⟨hbk, hrsz, fun q hq => ?_⟩
  rcases hrows q hq with ⟨hf, hro, hqs⟩
  refine ⟨hf, hro, fun qi hqi => factorRowRefOk_markGarb hinv hal hcref hrefs_eq (hqs qi hqi)⟩

public theorem factorBvaCommittedOk_of_pres {h h' : FullHdr} {vs vs' : ArrVals} {bk : Nat}
    (hc : FactorBvaCommittedOk h vs bk)
    (hmv : h'.max_vars = h.max_vars) (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hsc : h'.scratch_cap = h.scratch_cap)
    (hrsz : h'.res_sz = h.res_sz) (hsb : vs'.scratch_buf = vs.scratch_buf)
    (har : vs'.arena = vs.arena) :
    FactorBvaCommittedOk h' vs' bk := by
  unfold FactorBvaCommittedOk at hc ⊢
  rw [hmv, hcv, hal, hsc, hrsz, hsb, har]
  exact hc

/-- Invariant across Phase 3 reverse compaction of `scratch_buf` rows `cur` down to `0`. -/
public structure Phase3Inv (cv mv al sc scap bk mn cur : Nat)
    (ar sb : List (BitVec 32)) : Prop where
  sc_pos : 0 < sc
  bk_lt : bk < sc
  cur_le : cur ≤ bk
  sc4_le : 4 * sc ≤ scap
  sb_len : sb.length = scap
  mn_ge2 : 2 ≤ mn
  row_ok : ∀ q ≤ bk,
    (sb[q]?.getD 0#32).toNat < 2 * cv ∧
    let ro := (sb[sc + q]?.getD 0#32).toNat
    let qn := (sb[2 * sc + q]?.getD 0#32).toNat
    let po := (sb[3 * sc + q]?.getD 0#32).toNat
    4 * sc ≤ ro ∧ mn ≤ qn ∧ ro + qn ≤ scap ∧
    (cur ≤ q → qn = mn) ∧
    (∀ qi < qn, FactorRowRefOk cv mv al ar (sb[ro + qi]?.getD 0#32)) ∧
    (0 < q → 4 * sc ≤ po ∧ ro + qn ≤ po ∧ po + qn ≤ scap)
  mono : ∀ r r', r < r' → r' ≤ bk →
    let ro_r := (sb[sc + r]?.getD 0#32).toNat
    let qn_r := (sb[2 * sc + r]?.getD 0#32).toNat
    let po_r := (sb[3 * sc + r]?.getD 0#32).toNat
    let ro_r' := (sb[sc + r']?.getD 0#32).toNat
    let qn_r' := (sb[2 * sc + r']?.getD 0#32).toNat
    qn_r' ≤ qn_r ∧ ro_r + qn_r ≤ ro_r' ∧ (0 < r → po_r + qn_r ≤ ro_r')
  po_ok : ∀ r, 1 ≤ r → r ≤ cur →
    ∀ m < (sb[2 * sc + r]?.getD 0#32).toNat,
      (sb[(sb[3 * sc + r]?.getD 0#32).toNat + m]?.getD 0#32).toNat <
        (sb[2 * sc + (r - 1)]?.getD 0#32).toNat

private theorem phase3_qn_le_of_le {h0 : FullHdr} {vs0 : ArrVals}
    {bk : Nat} (hlay : FactorBvaLayout h0 vs0 (bk + 1)) :
    ∀ {r r' : Nat}, r ≤ r' → r' ≤ bk →
      (vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + r']?.getD 0#32).toNat ≤
        (vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + r]?.getD 0#32).toNat := by
  intro r r' hle hr'
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact Nat.le_refl _
  · exact (hlay.2 r r' hlt (by omega)).1

public theorem phase3Inv_of_bvaMatrix {F_cur0 : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {bk bump cv mv al : Nat} {ar : List (BitVec 32)}
    (hm : FactorBvaMatrixInv F_cur0 h0 vs0 (bk + 1) bump)
    (hlay : FactorBvaLayout h0 vs0 (bk + 1))
    (hinv0 : ArenaClausesInv F_cur0 h0.cur_vars.toNat h0.arena_len.toNat vs0.arena)
    (hnodup0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hal0_len : h0.arena_len.toNat ≤ vs0.arena.length)
    (hsb_len : vs0.scratch_buf.length = h0.scratch_cap.toNat)
    (hbk_lt : bk < factorStepsCap h0.scratch_cap.toNat)
    (hcv : h0.cur_vars.toNat ≤ cv) (hcv_mv : cv ≤ mv)
    (hal : ∀ r ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
      r ∈ arenaClauseRefs ar al ∧
        arenaClauseSize ar r = arenaClauseSize vs0.arena r ∧
        arenaClauseLits ar r = arenaClauseLits vs0.arena r) :
    let sc := factorStepsCap h0.scratch_cap.toNat
    let mn := (vs0.scratch_buf[2 * sc + bk]?.getD 0#32).toNat
    Phase3Inv cv mv al sc h0.scratch_cap.toNat bk mn bk ar vs0.scratch_buf := by
  rcases hm with ⟨hsc_pos, _, hstep_le, hsc4, hbump, hrows⟩
  refine ⟨hsc_pos, hbk_lt, Nat.le_refl _, Nat.le_trans hsc4 hbump, hsb_len,
    (hrows bk (by omega)).2.2.1, ?_, ?_, ?_⟩
  · intro q hq
    have hq' := hrows q (by omega)
    rcases hq' with ⟨hf, hro, hqn2, hrob, hpo, hms⟩
    refine ⟨by omega, hro, phase3_qn_le_of_le hlay hq (Nat.le_refl _),
      Nat.le_trans hrob hbump, fun hge => by
        have hqeq : q = bk := by omega
        simp only [hqeq],
      fun qi hqi => ?_, fun hqpos => ?_⟩
    · rcases hms qi hqi with ⟨res, hres_lt, _, hent, _⟩
      exact factorRowRefOk_of_entryOk hf hcv hcv_mv hres_lt hnodup0 hinv0 hal0_len hent (hal _)
    · have hp := hpo hqpos
      exact ⟨hp.1, hlay.1 q (by omega) hqpos, Nat.le_trans hp.2 hbump⟩
  · intro r r' hlt hr'
    have hl := hlay.2 r r' hlt (by omega)
    exact ⟨hl.1, hl.2.1, hl.2.2⟩
  · intro r hr1 hr m hm_lt
    rcases (hrows r (by omega)).2.2.2.2.2 m hm_lt with ⟨_, _, _, _, _, hpo⟩
    exact (hpo hr1).1

private theorem phase3_disjoint_po {cv mv al sc scap bk mn cur : Nat}
    {ar sb : List (BitVec 32)} (hinv : Phase3Inv cv mv al sc scap bk mn cur ar sb)
    {p idx q : Nat} (hp0 : 0 < p) (hpbk : p ≤ bk)
    (hidx_ge : (sb[3 * sc + p]?.getD 0#32).toNat ≤ idx)
    (hidx_lt : idx < (sb[3 * sc + p]?.getD 0#32).toNat + (sb[2 * sc + p]?.getD 0#32).toNat)
    (hq : q ≤ bk) :
    idx ≠ q ∧ idx ≠ sc + q ∧ idx ≠ 2 * sc + q ∧ idx ≠ 3 * sc + q ∧
      (∀ qi < (sb[2 * sc + q]?.getD 0#32).toNat,
        idx ≠ (sb[sc + q]?.getD 0#32).toNat + qi) ∧
      (q ≠ p → 0 < q →
        ∀ qi < (sb[2 * sc + q]?.getD 0#32).toNat,
          idx ≠ (sb[3 * sc + q]?.getD 0#32).toNat + qi) := by
  have hrp := hinv.row_ok p hpbk
  have hpop := hrp.2.2.2.2.2.2 hp0
  have hmeta : 4 * sc ≤ idx := Nat.le_trans hpop.1 hidx_ge
  refine ⟨by have := hinv.bk_lt; omega, by have := hinv.bk_lt; omega,
    by have := hinv.bk_lt; omega, by have := hinv.bk_lt; omega, ?_, ?_⟩
  · intro qi hqi
    have hrq := hinv.row_ok q hq
    rcases Nat.lt_trichotomy q p with hlt | rfl | hgt
    · have hm := hinv.mono q p hlt hpbk
      by_cases hq0 : 0 < q
      · have hpoq := hrq.2.2.2.2.2.2 hq0
        have := hm.2.2 hq0
        omega
      · have := hm.2.1
        omega
    · omega
    · have hm := hinv.mono p q hgt hq
      have := hm.2.2 hp0
      omega
  · intro hne hq0 qi hqi
    have hrq := hinv.row_ok q hq
    have hpoq := hrq.2.2.2.2.2.2 hq0
    rcases Nat.lt_trichotomy q p with hlt | hEq | hgt
    · have hm := hinv.mono q p hlt hpbk
      have := hm.2.2 hq0
      omega
    · exact absurd hEq hne
    · have hm := hinv.mono p q hgt hq
      have := hm.2.2 hp0
      omega

private theorem phase3_disjoint_ro {cv mv al sc scap bk mn cur : Nat}
    {ar sb : List (BitVec 32)} (hinv : Phase3Inv cv mv al sc scap bk mn cur ar sb)
    {p idx q : Nat} (hpbk : p ≤ bk)
    (hidx_ge : (sb[sc + p]?.getD 0#32).toNat ≤ idx)
    (hidx_lt : idx < (sb[sc + p]?.getD 0#32).toNat + (sb[2 * sc + p]?.getD 0#32).toNat)
    (hq : q ≤ bk) :
    idx ≠ q ∧ idx ≠ sc + q ∧ idx ≠ 2 * sc + q ∧ idx ≠ 3 * sc + q ∧
      (q ≠ p →
        ∀ qi < (sb[2 * sc + q]?.getD 0#32).toNat, idx ≠ (sb[sc + q]?.getD 0#32).toNat + qi) ∧
      (0 < q →
        ∀ qi < (sb[2 * sc + q]?.getD 0#32).toNat,
          idx ≠ (sb[3 * sc + q]?.getD 0#32).toNat + qi) := by
  have hrp := hinv.row_ok p hpbk
  have hmeta : 4 * sc ≤ idx := Nat.le_trans hrp.2.1 hidx_ge
  refine ⟨by have := hinv.bk_lt; omega, by have := hinv.bk_lt; omega,
    by have := hinv.bk_lt; omega, by have := hinv.bk_lt; omega, ?_, ?_⟩
  · intro hne qi hqi
    have hrq := hinv.row_ok q hq
    rcases Nat.lt_trichotomy q p with hlt | hEq | hgt
    · have hm := hinv.mono q p hlt hpbk
      omega
    · exact absurd hEq hne
    · have hm := hinv.mono p q hgt hq
      omega
  · intro hq0 qi hqi
    have hrq := hinv.row_ok q hq
    have hpoq := hrq.2.2.2.2.2.2 hq0
    rcases Nat.lt_trichotomy q p with hlt | rfl | hgt
    · have hm := hinv.mono q p hlt hpbk
      have := hm.2.2 hq0
      omega
    · omega
    · have hm := hinv.mono p q hgt hq
      omega

public theorem phase3Inv_set_po {cv mv al sc scap bk mn cur p m sel : Nat}
    {ar sb : List (BitVec 32)} (hinv : Phase3Inv cv mv al sc scap bk mn cur ar sb)
    (hp0 : 0 < p) (hpbk : p ≤ bk)
    (hm : m < (sb[2 * sc + p]?.getD 0#32).toNat)
    (hsel : sel < (sb[2 * sc + p]?.getD 0#32).toNat) :
    let po_p := (sb[3 * sc + p]?.getD 0#32).toNat
    Phase3Inv cv mv al sc scap bk mn cur ar (sb.set (po_p + m) (sb[po_p + sel]?.getD 0#32)) := by
  intro po_p
  let sb' := sb.set (po_p + m) (sb[po_p + sel]?.getD 0#32)
  change Phase3Inv cv mv al sc scap bk mn cur ar sb'
  have hd : ∀ q ≤ bk, (po_p + m) ≠ q ∧ (po_p + m) ≠ sc + q ∧
      (po_p + m) ≠ 2 * sc + q ∧ (po_p + m) ≠ 3 * sc + q ∧
      (∀ qi < (sb[2 * sc + q]?.getD 0#32).toNat, (po_p + m) ≠ (sb[sc + q]?.getD 0#32).toNat + qi) ∧
      (q ≠ p → 0 < q →
        ∀ qi < (sb[2 * sc + q]?.getD 0#32).toNat,
          (po_p + m) ≠ (sb[3 * sc + q]?.getD 0#32).toNat + qi) :=
    fun q hq => phase3_disjoint_po hinv hp0 hpbk (Nat.le_add_right ..) (by omega) hq
  have hmeta : ∀ q ≤ bk, sb'[q]? = sb[q]? ∧ sb'[sc + q]? = sb[sc + q]? ∧
      sb'[2 * sc + q]? = sb[2 * sc + q]? ∧ sb'[3 * sc + q]? = sb[3 * sc + q]? := by
    intro q hq; have d := hd q hq
    refine ⟨List.getElem?_set_ne d.1, List.getElem?_set_ne d.2.1,
      List.getElem?_set_ne d.2.2.1, List.getElem?_set_ne d.2.2.2.1⟩
  refine ⟨hinv.sc_pos, hinv.bk_lt, hinv.cur_le, hinv.sc4_le, by simp [sb', hinv.sb_len],
    hinv.mn_ge2, ?_, ?_, ?_⟩
  · intro q hq
    have hm_q := hmeta q hq
    have hrq := hinv.row_ok q hq
    rw [hm_q.1, hm_q.2.1, hm_q.2.2.1, hm_q.2.2.2]
    refine ⟨hrq.1, hrq.2.1, hrq.2.2.1, hrq.2.2.2.1, hrq.2.2.2.2.1, fun qi hqi => ?_,
      hrq.2.2.2.2.2.2⟩
    rw [List.getElem?_set_ne ((hd q hq).2.2.2.2.1 qi hqi)]
    exact hrq.2.2.2.2.2.1 qi hqi
  · intro r r' hlt hr'
    have hmr := hmeta r (by omega)
    have hmr' := hmeta r' hr'
    have hmon := hinv.mono r r' hlt hr'
    rw [hmr.2.1, hmr.2.2.1, hmr.2.2.2, hmr'.2.1, hmr'.2.2.1]
    exact hmon
  · intro r hr1 hrcur m0 hm0
    have hcur_le := hinv.cur_le
    have hmr := hmeta r (by omega)
    have hmp := hmeta (r - 1) (by omega)
    rw [hmr.2.2.1] at hm0
    rw [hmr.2.2.2, hmp.2.2.1]
    by_cases hrp : r = p
    · rw [hrp] at hm0 ⊢
      by_cases hmeq : po_p + m = po_p + m0
      · have hpop := (hinv.row_ok p hpbk).2.2.2.2.2.2 hp0
        have hsblt : po_p + sel < sb.length := by rw [hinv.sb_len]; omega
        rw [← hmeq, List.getElem?_set_self (by rw [hinv.sb_len]; omega), Option.getD_some]
        exact hinv.po_ok p (by omega) (by rw [← hrp]; exact hrcur) sel hsel
      · rw [List.getElem?_set_ne hmeq]
        exact hinv.po_ok p (by omega) (by rw [← hrp]; exact hrcur) m0 (by simpa [hrp] using hm0)
    · rw [List.getElem?_set_ne ((hd r (by omega)).2.2.2.2.2 hrp (by omega) m0 hm0)]
      exact hinv.po_ok r hr1 hrcur m0 hm0

public theorem phase3Inv_set_ro {cv mv al sc scap bk mn cur p m sel : Nat}
    {ar sb : List (BitVec 32)} (hinv : Phase3Inv cv mv al sc scap bk mn cur ar sb)
    (hpbk : p ≤ bk)
    (hm : m < (sb[2 * sc + p]?.getD 0#32).toNat)
    (hsel : sel < (sb[2 * sc + p]?.getD 0#32).toNat) :
    let ro_p := (sb[sc + p]?.getD 0#32).toNat
    Phase3Inv cv mv al sc scap bk mn cur ar (sb.set (ro_p + m) (sb[ro_p + sel]?.getD 0#32)) := by
  intro ro_p
  let sb' := sb.set (ro_p + m) (sb[ro_p + sel]?.getD 0#32)
  change Phase3Inv cv mv al sc scap bk mn cur ar sb'
  have hd : ∀ q ≤ bk, (ro_p + m) ≠ q ∧ (ro_p + m) ≠ sc + q ∧
      (ro_p + m) ≠ 2 * sc + q ∧ (ro_p + m) ≠ 3 * sc + q ∧
      (q ≠ p →
        ∀ qi < (sb[2 * sc + q]?.getD 0#32).toNat,
          (ro_p + m) ≠ (sb[sc + q]?.getD 0#32).toNat + qi) ∧
      (0 < q →
        ∀ qi < (sb[2 * sc + q]?.getD 0#32).toNat,
          (ro_p + m) ≠ (sb[3 * sc + q]?.getD 0#32).toNat + qi) :=
    fun q hq => phase3_disjoint_ro hinv hpbk (Nat.le_add_right ..) (by omega) hq
  have hmeta : ∀ q ≤ bk, sb'[q]? = sb[q]? ∧ sb'[sc + q]? = sb[sc + q]? ∧
      sb'[2 * sc + q]? = sb[2 * sc + q]? ∧ sb'[3 * sc + q]? = sb[3 * sc + q]? := by
    intro q hq; have d := hd q hq
    refine ⟨List.getElem?_set_ne d.1, List.getElem?_set_ne d.2.1,
      List.getElem?_set_ne d.2.2.1, List.getElem?_set_ne d.2.2.2.1⟩
  refine ⟨hinv.sc_pos, hinv.bk_lt, hinv.cur_le, hinv.sc4_le, by simp [sb', hinv.sb_len],
    hinv.mn_ge2, ?_, ?_, ?_⟩
  · intro q hq
    have hm_q := hmeta q hq
    have hrq := hinv.row_ok q hq
    rw [hm_q.1, hm_q.2.1, hm_q.2.2.1, hm_q.2.2.2]
    refine ⟨hrq.1, hrq.2.1, hrq.2.2.1, hrq.2.2.2.1, hrq.2.2.2.2.1, fun qi hqi => ?_,
      hrq.2.2.2.2.2.2⟩
    by_cases hqp : q = p
    · rw [hqp]
      by_cases hmeq : ro_p + m = ro_p + qi
      · have hro_ok := (hinv.row_ok p hpbk)
        have hsblt : ro_p + sel < sb.length := by rw [hinv.sb_len]; omega
        dsimp only [ro_p] at hmeq
        rw [← hmeq]
        change FactorRowRefOk cv mv al ar (sb'[ro_p + m]?.getD 0#32)
        rw [List.getElem?_set_self (by rw [hinv.sb_len]; omega), Option.getD_some]
        exact hro_ok.2.2.2.2.2.1 sel hsel
      · rw [List.getElem?_set_ne hmeq]
        exact (hinv.row_ok p hpbk).2.2.2.2.2.1 qi (by rw [← hqp]; exact hqi)
    · rw [List.getElem?_set_ne ((hd q hq).2.2.2.2.1 hqp qi hqi)]
      exact hrq.2.2.2.2.2.1 qi hqi
  · intro r r' hlt hr'
    have hmr := hmeta r (by omega)
    have hmr' := hmeta r' hr'
    rw [hmr.2.1, hmr.2.2.1, hmr.2.2.2, hmr'.2.1, hmr'.2.2.1]
    exact hinv.mono r r' hlt hr'
  · intro r hr1 hrcur m0 hm0
    have hcur_le := hinv.cur_le
    have hmr := hmeta r (by omega)
    have hmp := hmeta (r - 1) (by omega)
    rw [hmr.2.2.1] at hm0
    rw [hmr.2.2.2, hmp.2.2.1]
    rw [List.getElem?_set_ne ((hd r (by omega)).2.2.2.2.2 hr1 m0 hm0)]
    exact hinv.po_ok r hr1 hrcur m0 hm0

public theorem phase3Inv_finish_row {cv mv al sc scap bk mn cur : Nat}
    {ar sb : List (BitVec 32)} (hinv : Phase3Inv cv mv al sc scap bk mn cur ar sb)
    (hcur_pos : 0 < cur) :
    Phase3Inv cv mv al sc scap bk mn (cur - 1) ar
      (sb.set (2 * sc + (cur - 1)) (BitVec.ofNat 32 mn)) := by
  have hcur_le := hinv.cur_le
  let p := cur - 1
  let sb' := sb.set (2 * sc + p) (BitVec.ofNat 32 mn)
  change Phase3Inv cv mv al sc scap bk mn (cur - 1) ar sb'
  have hpbk : p ≤ bk := by omega
  have hrow_p := hinv.row_ok p hpbk
  have hmn_lt32 : mn < 2 ^ 32 := by
    have hsblt : 2 * sc + p < sb.length := by rw [hinv.sb_len]; have := hinv.bk_lt; omega
    have : mn ≤ (sb[2 * sc + p]?.getD 0#32).toNat := hrow_p.2.2.1
    have hbv : (sb[2 * sc + p]?.getD 0#32).toNat < 2 ^ 32 := BitVec.isLt _
    omega
  have hmn_bv : (BitVec.ofNat 32 mn).toNat = mn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmn_lt32]
  have hmeta_other : ∀ q ≤ bk, sb'[q]? = sb[q]? ∧ sb'[sc + q]? = sb[sc + q]? ∧
      sb'[3 * sc + q]? = sb[3 * sc + q]? ∧
      (q ≠ p → sb'[2 * sc + q]? = sb[2 * sc + q]?) := by
    intro q hq
    refine ⟨List.getElem?_set_ne (by have := hinv.bk_lt; omega),
      List.getElem?_set_ne (by have := hinv.bk_lt; omega),
      List.getElem?_set_ne (by have := hinv.bk_lt; omega),
      fun hne => List.getElem?_set_ne (by omega)⟩
  have hqn_p : (sb'[2 * sc + p]?.getD 0#32).toNat = mn := by
    rw [List.getElem?_set_self (by rw [hinv.sb_len]; have := hinv.bk_lt; omega),
      Option.getD_some, hmn_bv]
  have hdata_ne : ∀ q ≤ bk,
      (∀ qi < (sb[2 * sc + q]?.getD 0#32).toNat,
        sb'[(sb[sc + q]?.getD 0#32).toNat + qi]? = sb[(sb[sc + q]?.getD 0#32).toNat + qi]?) ∧
      (0 < q → ∀ m0 < (sb[2 * sc + q]?.getD 0#32).toNat,
        sb'[(sb[3 * sc + q]?.getD 0#32).toNat + m0]? =
          sb[(sb[3 * sc + q]?.getD 0#32).toNat + m0]?) := by
    intro q hq
    have hrq := hinv.row_ok q hq
    refine ⟨fun qi _ => List.getElem?_set_ne (by have := hinv.bk_lt; omega),
      fun hq0 m0 _ => List.getElem?_set_ne
        (by have := (hrq.2.2.2.2.2.2 hq0).1; have := hinv.bk_lt; omega)⟩
  have hcur_le := hinv.cur_le
  refine ⟨hinv.sc_pos, hinv.bk_lt, by omega, hinv.sc4_le, by simp [sb', hinv.sb_len],
    hinv.mn_ge2, ?_, ?_, ?_⟩
  · intro q hq
    have hmo := hmeta_other q hq
    have hrq := hinv.row_ok q hq
    have hdn := hdata_ne q hq
    rw [hmo.1, hmo.2.1, hmo.2.2.1]
    by_cases hqp : q = p
    · rw [hqp, hqn_p]
      refine ⟨hrow_p.1, hrow_p.2.1, Nat.le_refl _, by have := hrow_p.2.2.2.1; omega, fun _ => rfl,
        fun qi hqi => by
          rw [(hdata_ne p hpbk).1 qi (by have := hrow_p.2.2.1; omega)]
          exact hrow_p.2.2.2.2.2.1 qi (by have := hrow_p.2.2.1; omega),
        fun hq0 =>
          have hpo := hrow_p.2.2.2.2.2.2 hq0
          ⟨hpo.1, by have := hrow_p.2.2.1; omega, by have := hrow_p.2.2.1; omega⟩⟩
    · rw [hmo.2.2.2 hqp]
      refine ⟨hrq.1, hrq.2.1, hrq.2.2.1, hrq.2.2.2.1,
        fun hge => hrq.2.2.2.2.1 (by omega),
        fun qi hqi => by rw [hdn.1 qi hqi]; exact hrq.2.2.2.2.2.1 qi hqi,
        hrq.2.2.2.2.2.2⟩
  · intro r r' hlt hr'
    have hmr := hmeta_other r (by omega)
    have hmr' := hmeta_other r' hr'
    have hmon := hinv.mono r r' hlt hr'
    rw [hmr.2.1, hmr.2.2.1, hmr'.2.1]
    by_cases hrp : r = p
    · have hr'ne : r' ≠ p := by omega
      have hge_cur : cur ≤ r' := by omega
      rw [hrp, hqn_p, hmr'.2.2.2 hr'ne, (hinv.row_ok r' hr').2.2.2.2.1 hge_cur]
      have hm_r := hinv.mono p r' (by omega) hr'
      exact ⟨Nat.le_refl _,
        Nat.le_trans (Nat.add_le_add_left hrow_p.2.2.1 _) hm_r.2.1,
        fun hr0 => Nat.le_trans (Nat.add_le_add_left hrow_p.2.2.1 _) (hm_r.2.2 hr0)⟩
    · by_cases hr'p : r' = p
      · rw [hmr.2.2.2 hrp, hr'p, hqn_p]
        have hm_p := hinv.mono r p (by omega) hpbk
        exact ⟨Nat.le_trans hrow_p.2.2.1 hm_p.1, hm_p.2.1, hm_p.2.2⟩
      · rw [hmr.2.2.2 hrp, hmr'.2.2.2 hr'p]
        exact hmon
  · intro r hr1 hrcur m0 hm0
    have hpne : r - 1 ≠ p := by dsimp only [p] at *; omega
    have hmr := hmeta_other r (by omega)
    have hmp := hmeta_other (r - 1) (by omega)
    by_cases hrp : r = p
    · rw [hrp, hqn_p] at hm0
      rw [hrp, (hmeta_other p hpbk).2.2.1,
        (hmeta_other (p - 1) (by omega)).2.2.2 (by dsimp only [p]; omega)]
      have hm0_old : m0 < (sb[2 * sc + p]?.getD 0#32).toNat := by
        have := hrow_p.2.2.1; omega
      rw [(hdata_ne p hpbk).2 (by rw [← hrp]; exact hr1) m0 hm0_old]
      exact hinv.po_ok p (by rw [← hrp]; exact hr1) (by omega) m0 hm0_old
    · rw [hmr.2.2.2 hrp] at hm0
      rw [hmr.2.2.1, hmp.2.2.2 hpne]
      rw [(hdata_ne r (by omega)).2 hr1 m0 hm0]
      exact hinv.po_ok r hr1 (by omega) m0 hm0

public theorem phase3Inv_to_committed {h : FullHdr} {vs : ArrVals} {bk mn : Nat}
    (hinv : Phase3Inv h.cur_vars.toNat h.max_vars.toNat h.arena_len.toNat
      (factorStepsCap h.scratch_cap.toNat) h.scratch_cap.toNat bk mn 0 vs.arena vs.scratch_buf)
    (hrsz : h.res_sz = BitVec.ofNat 64 bk) :
    FactorBvaCommittedOk h vs bk ∧
      ∀ q ≤ bk,
        (vs.scratch_buf[2 * factorStepsCap h.scratch_cap.toNat + q]?.getD 0#32).toNat = mn := by
  refine ⟨⟨hinv.bk_lt, hrsz, fun q hq => ?_⟩, fun q hq => ?_⟩
  · have hrq := hinv.row_ok q hq
    exact ⟨hrq.1, hrq.2.2.2.1, hrq.2.2.2.2.2.1⟩
  · exact (hinv.row_ok q hq).2.2.2.2.1 (Nat.zero_le _)

/-! ## 4. Watch-Sum and Phase 2B Pure List / Copy Helpers -/

public theorem watch_sum_eq {wvec : List (BitVec 32)} {wcap l : Nat}
    (_hbd : watchOff wvec l + watchSize wvec l ≤ wcap) (hwv : 2 * l + 1 < wvec.length) :
    (BitVec.setWidth 64 (wvec[2 * l]?.getD 0#32) +
      BitVec.setWidth 64 (wvec[2 * l + 1]?.getD 0#32)).toNat =
      watchOff wvec l + watchSize wvec l ∧
    (BitVec.setWidth 64 (wvec[2 * l]?.getD 0#32)).toNat = watchOff wvec l := by
  have ha := (wvec[2 * l]?.getD 0#32).isLt
  have hb := (wvec[2 * l + 1]?.getD 0#32).isLt
  have hw := hwv
  constructor
  · rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    dsimp only [watchOff, watchSize]; omega
  · rw [BitVec.toNat_setWidth]; dsimp only [watchOff]; omega

@[expose] public def tmpFilter (ar : List (BitVec 32)) (cref : Nat) (f_bk : BitVec 32)
    (j : Nat) : List (BitVec 32) :=
  ((List.range j).map (fun k => ar[cref + 3 + k]?.getD 0#32)).filter (· != f_bk)

public theorem tmpFilter_succ_ne {ar : List (BitVec 32)} {cref : Nat} {f_bk : BitVec 32}
    {j : Nat} (hne : ar[cref + 3 + j]?.getD 0#32 ≠ f_bk) :
    tmpFilter ar cref f_bk (j + 1) = tmpFilter ar cref f_bk j ++ [ar[cref + 3 + j]?.getD 0#32] := by
  simp [tmpFilter, List.range_succ, List.filter_append, hne]

public theorem tmpFilter_succ_eq {ar : List (BitVec 32)} {cref : Nat} {f_bk : BitVec 32}
    {j : Nat} (heq : ar[cref + 3 + j]?.getD 0#32 = f_bk) :
    tmpFilter ar cref f_bk (j + 1) = tmpFilter ar cref f_bk j := by
  simp [tmpFilter, List.range_succ, List.filter_append, heq]

public theorem list_take_set_append {α : Type _} {xs : List α} {n : Nat} {v : α}
    (hn : n < xs.length) : List.take (n + 1) (xs.set n v) = List.take n xs ++ [v] := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hn
      simp [List.set_cons_succ, List.take_succ_cons, ih hn]

public theorem tmpFilter_map_toNat {ar : List (BitVec 32)} {cref f_bk len : Nat}
    (hlen : len = arenaClauseSize ar cref) (hb : cref + 3 + len ≤ ar.length)
    (hfbk : f_bk < 2 ^ 32) :
    (tmpFilter ar cref (BitVec.ofNat 32 f_bk) len).map BitVec.toNat =
      List.filter (fun x => x != f_bk) (arenaClauseLits ar cref) := by
  have h1 : arenaClauseLits ar cref =
      (List.range len).map (fun k => (ar[cref + 3 + k]?.getD 0#32).toNat) := by
    apply List.ext_getElem
    · simp [arenaClauseLits, ← hlen]; omega
    · intro i hi1 hi2
      have hi : i < len := by simpa using hi2
      simp only [arenaClauseLits, List.getElem_map, List.getElem_take, List.getElem_drop,
        List.getElem_range]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  suffices hgen : ∀ l : List Nat,
      ((l.map (fun k => ar[cref + 3 + k]?.getD 0#32)).filter
        (· != BitVec.ofNat 32 f_bk)).map BitVec.toNat =
      List.filter (fun x => x != f_bk) (l.map (fun k => (ar[cref + 3 + k]?.getD 0#32).toNat)) by
    rw [h1, tmpFilter]; exact hgen (List.range len)
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases hne : ar[cref + 3 + x]?.getD 0#32 = BitVec.ofNat 32 f_bk
    · have hbe : (ar[cref + 3 + x]?.getD 0#32 != BitVec.ofNat 32 f_bk) = false := by simp [hne]
      have hto : ((ar[cref + 3 + x]?.getD 0#32).toNat != f_bk) = false := by
        simp [hne, Nat.mod_eq_of_lt hfbk]
      simp [hbe, hto, ih]
    · have hbe : (ar[cref + 3 + x]?.getD 0#32 != BitVec.ofNat 32 f_bk) = true := by simp [hne]
      have hto : ((ar[cref + 3 + x]?.getD 0#32).toNat != f_bk) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h; apply hne; apply BitVec.eq_of_toNat_eq
        simpa [Nat.mod_eq_of_lt hfbk] using h
      simp [hbe, hto, ih]

public theorem tmp_done_props {F1 : List (List Nat)} {ar ar0 tmp : List (BitVec 32)}
    {cref f_bk cv0 len new_len fvLit1 : Nat} {res : List Nat}
    (hres_lt : ∀ x ∈ res, x < 2 * cv0) (hnd : (List.map (· / 2) res).Nodup)
    (hent : (Ref.cnfOfClauses F1).EntailsClause (Ref.cnfClause (fvLit1 :: res)))
    (hperm1 : res.Perm (List.filter (· != f_bk) (arenaClauseLits ar0 cref)))
    (hperm2 : (arenaClauseLits ar0 cref).Perm (f_bk :: res))
    (hfv : fvLit1 = 2 * cv0 + 1) (hcv64 : 2 * (cv0 + 1) < 2 ^ 32) (hfbk : f_bk < 2 * cv0)
    (hlen : len = arenaClauseSize ar cref)
    (har_lits : arenaClauseLits ar cref = arenaClauseLits ar0 cref)
    (hb : cref + 3 + len ≤ ar.length) (_hlen3 : 3 ≤ len)
    (hnew : new_len = 1 + (tmpFilter ar cref (BitVec.ofNat 32 f_bk) len).length)
    (hnew_le : new_len ≤ tmp.length)
    (htake : List.take new_len tmp =
      BitVec.ofNat 32 fvLit1 :: tmpFilter ar cref (BitVec.ofNat 32 f_bk) len) :
    new_len = len ∧
      (∀ l ∈ List.map BitVec.toNat (List.take new_len tmp), l < 2 * (cv0 + 1)) ∧
      (List.map (fun x => x.toNat / 2) (List.take new_len tmp)).Nodup ∧
      (Ref.cnfOfClauses F1).EntailsClause
        (Ref.cnfClause (List.map BitVec.toNat (List.take new_len tmp))) ∧
      (∀ k < new_len, (tmp[k]?.getD 0#32).toNat < 2 * (cv0 + 1)) := by
  have hmap := tmpFilter_map_toNat (f_bk := f_bk) hlen hb (by omega)
  rw [har_lits] at hmap
  have hperm_flt : ((tmpFilter ar cref (BitVec.ofNat 32 f_bk) len).map BitVec.toNat).Perm res := by
    rw [hmap]; exact hperm1.symm
  have hlen_flt : (tmpFilter ar cref (BitVec.ofNat 32 f_bk) len).length = res.length := by
    rw [← List.length_map (f := BitVec.toNat)]; exact hperm_flt.length_eq
  have hlen_ar0 : (arenaClauseLits ar0 cref).length = 1 + res.length := by
    simpa [Nat.add_comm] using hperm2.length_eq
  have hlen_eq_len := arenaClauseLits_length hlen hb
  rw [← har_lits, hlen_eq_len] at hlen_ar0
  have hnew_eq : new_len = len := by omega
  have hmap_take : List.map BitVec.toNat (List.take new_len tmp) =
      fvLit1 :: (tmpFilter ar cref (BitVec.ofNat 32 f_bk) len).map BitVec.toNat := by
    rw [htake, List.map_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt_map : ∀ l ∈ List.map BitVec.toNat (List.take new_len tmp), l < 2 * (cv0 + 1) := by
    intro l hl; rcases List.mem_cons.mp (hmap_take ▸ hl) with rfl | hm
    · omega
    · exact Nat.lt_trans (hres_lt l (hperm_flt.mem_iff.mp hm)) (by omega)
  have hnd_take : (List.map (fun x => x.toNat / 2) (List.take new_len tmp)).Nodup := by
    have hmap_div : List.map (fun x => x.toNat / 2) (List.take new_len tmp) =
        cv0 :: (List.map BitVec.toNat
          (tmpFilter ar cref (BitVec.ofNat 32 f_bk) len)).map (· / 2) := by
      rw [htake, List.map_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hfv]
      simp [List.map_map, Function.comp_def]; omega
    rw [hmap_div, List.nodup_cons]
    refine ⟨fun hm => ?_, ((hperm_flt.map (· / 2)).nodup_iff).mpr hnd⟩
    rcases List.mem_map.mp hm with ⟨x, hx, _⟩
    have := hres_lt x (hperm_flt.mem_iff.mp hx); omega
  refine ⟨hnew_eq, hlt_map, hnd_take,
    hmap_take ▸ entailsClause_of_perm (List.Perm.cons fvLit1 hperm_flt.symm) hent, fun k hk => ?_⟩
  have hm0 := List.getElem_mem (l := List.take new_len tmp) (n := k) (by simp; omega)
  rw [List.getElem_take] at hm0
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact hlt_map _ (List.mem_map_of_mem hm0)

public theorem arena_prefix_eq_set_ge {ar ar0 : List (BitVec 32)} {al0 pos : Nat} {v : BitVec 32}
    (h : ∀ i < al0, ar[i]? = ar0[i]?) (hle : al0 ≤ pos) :
    ∀ i < al0, (ar.set pos v)[i]? = ar0[i]? := fun i hi => by
  rw [List.getElem?_set_ne (by omega), h i hi]

public theorem u64_copy_addr_eq (base : BitVec 64) {off k : Nat}
    (hk : k < 2 ^ 32) :
    base + (BitVec.ofNat 64 off + 3#64) * 4#64 + BitVec.setWidth 64 (BitVec.ofNat 32 k) * 4#64 +
      BitVec.signExtend 64 0#32 * 8#64 = base + BitVec.ofNat 64 (4 * (off + 3 + k)) := by
  have h1 : BitVec.signExtend 64 0#32 * 8#64 = 0#64 := by decide
  rw [h1, BitVec.add_zero, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk]
  omega

public theorem u64_tmp_addr_eq (base : BitVec 64) {k : Nat} (hk : k < 2 ^ 32) :
    base + BitVec.setWidth 64 (BitVec.ofNat 32 k) * 4#64 +
      BitVec.signExtend 64 0#32 * 8#64 = base + BitVec.ofNat 64 (4 * k) := by
  have h1 : BitVec.signExtend 64 0#32 * 8#64 = 0#64 := by decide
  rw [h1, BitVec.add_zero]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  rw [Nat.mul_comm]

public theorem arenaCopy_set1 {ar ar1 tmp : List (BitVec 32)} {a k len : Nat}
    (hlen : ar.length = ar1.length) (hb : a + 3 + len ≤ ar.length) (hk : k < len)
    (htmp : len ≤ tmp.length)
    (hp1 : ∀ i < a + 3, ar[i]? = ar1[i]?) (hp2 : ∀ i < k, ar[a + 3 + i]? = tmp[i]?) :
    let ar' := ar.set (a + 3 + k) (tmp[k]?.getD 0#32)
    ar'.length = ar1.length ∧
      (∀ i < a + 3, ar'[i]? = ar1[i]?) ∧ (∀ i < k + 1, ar'[a + 3 + i]? = tmp[i]?) := by
  refine ⟨by simp [hlen], fun i hi => by rw [List.getElem?_set_ne (by omega), hp1 i hi], ?_⟩
  intro i hi
  by_cases hik : i = k
  · subst hik
    rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some]
  · rw [List.getElem?_set_ne (by omega), hp2 i (by omega)]

public theorem arenaCopy_set2 {ar ar1 tmp : List (BitVec 32)} {a k len : Nat}
    (hlen : ar.length = ar1.length) (hb : a + 3 + len ≤ ar.length) (hk : k + 1 < len)
    (htmp : len ≤ tmp.length)
    (hp1 : ∀ i < a + 3, ar[i]? = ar1[i]?) (hp2 : ∀ i < k, ar[a + 3 + i]? = tmp[i]?) :
    let ar' :=
      (ar.set (a + 3 + k) (tmp[k]?.getD 0#32)).set (a + 3 + k + 1) (tmp[k + 1]?.getD 0#32)
    ar'.length = ar1.length ∧
      (∀ i < a + 3, ar'[i]? = ar1[i]?) ∧ (∀ i < k + 2, ar'[a + 3 + i]? = tmp[i]?) := by
  have h1 := arenaCopy_set1 hlen hb (by omega : k < len) htmp hp1 hp2
  dsimp only at h1 ⊢
  refine ⟨by simp [h1.1], fun i hi => by rw [List.getElem?_set_ne (by omega), h1.2.1 i hi], ?_⟩
  intro i hi
  by_cases hik : i = k + 1
  · subst hik
    have hidx : a + 3 + (k + 1) = a + 3 + k + 1 := by omega
    rw [hidx, List.getElem?_set_self (by simp [h1.1] at *; omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  · rw [List.getElem?_set_ne (by omega), h1.2.2 i (by omega)]

public theorem arenaCopy_done {ar ar1 ar0 : List (BitVec 32)} {a len al0 : Nat}
    (har1 : ar1 = ((ar0.set a 0#32).set (a + 1) 2#32).set (a + 2) (BitVec.ofNat 32 len))
    (hb : a + 3 + len ≤ ar0.length) (hlen32 : len < 2 ^ 32) (hal0 : al0 ≤ a)
    (hp1 : ∀ i < a + 3, ar[i]? = ar1[i]?) :
    (∀ i < a, ar[i]? = ar0[i]?) ∧
      ar[a]?.getD 0#32 &&& 0x00800000#32 = 0#32 ∧
      ar[a]?.getD 0#32 &&& 0x00080000#32 = 0#32 ∧
      (ar[a + 2]?.getD 0#32).toNat = len ∧
      (∀ i < al0, ar[i]? = ar0[i]?) := by
  have ha_pref : ∀ i < a, ar[i]? = ar0[i]? := fun i hi => by
    rw [hp1 i (by omega), har1]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
  have ha0 : ar[a]? = some 0#32 := by
    rw [hp1 a (by omega), har1, List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  have ha2 : ar[a + 2]? = some (BitVec.ofNat 32 len) := by
    rw [hp1 (a + 2) (by omega), har1, List.getElem?_set_self (by simp; omega)]
  refine ⟨ha_pref, by rw [ha0]; decide, by rw [ha0]; decide, ?_,
    fun i hi => ha_pref i (by omega)⟩
  rw [ha2, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen32]

public theorem bva_large_entry_props {F0_cur F1_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {bk bump m : Nat}
    (hm : FactorBvaMatrixInv F0_cur h0 vs0 (bk + 1) bump)
    (hinv0 : ArenaClausesInv F0_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena)
    (hinv1 : ArenaClausesInv F1_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hal0_len : h0.arena_len.toNat ≤ vs0.arena.length)
    (hal_len : h.arena_len.toNat ≤ vs.arena.length)
    (hal_ge : h0.arena_len.toNat ≤ h.arena_len.toNat)
    (hcv : h0.cur_vars.toNat ≤ h.cur_vars.toNat)
    (hpref : ∀ i < h0.arena_len.toNat, vs.arena[i]? = vs0.arena[i]?)
    (hmono : ∀ r ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
      r ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hres_ent : ∀ (k : Nat)
        (hk : k < (vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32).toNat),
      (Ref.cnfOfClauses F1_cur).EntailsClause
        (Ref.cnfClause ((2 * h0.cur_vars.toNat + 1) ::
          (bvaQuotients hm)[k]'(by rw [bvaQuotients_length hm]; exact hk))))
    (hm_lt : m < (vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32).toNat)
    (hnotbin : vs0.scratch_buf[(vs0.scratch_buf[factorStepsCap h0.scratch_cap.toNat + bk]?.getD
      0#32).toNat + m]?.getD 0#32 &&& 0x80000000#32 = 0#32) :
    let sc := factorStepsCap h0.scratch_cap.toNat
    let ro := (vs0.scratch_buf[sc + bk]?.getD 0#32).toNat
    let cref := vs0.scratch_buf[ro + m]?.getD 0#32
    let f_bk := (vs0.scratch_buf[bk]?.getD 0#32).toNat
    let len := arenaClauseSize vs.arena cref.toNat
    let res := (bvaQuotients hm)[m]'(by rw [bvaQuotients_length hm]; exact hm_lt)
    cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      3 ≤ len ∧ len ≤ 5 ∧ cref.toNat + 3 + len ≤ vs.arena.length ∧
      len = arenaClauseSize vs0.arena cref.toNat ∧
      arenaClauseLits vs.arena cref.toNat = arenaClauseLits vs0.arena cref.toNat ∧
      (∀ x ∈ res, x < 2 * h0.cur_vars.toNat) ∧ (List.map (· / 2) res).Nodup ∧
      f_bk < 2 * h0.cur_vars.toNat ∧
      res.Perm (List.filter (· != f_bk) (arenaClauseLits vs0.arena cref.toNat)) ∧
      (arenaClauseLits vs0.arena cref.toNat).Perm (f_bk :: res) ∧
      (Ref.cnfOfClauses F1_cur).EntailsClause
        (Ref.cnfClause ((2 * h0.cur_vars.toNat + 1) :: res)) ∧
      (∀ j < len, (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) := by
  intro sc ro cref f_bk len res
  have hsp := bvaQuotients_spec hm hm_lt
  dsimp only at hsp
  have hrow := hm.2.2.2.2.2 bk (by omega)
  have hf_lt : f_bk < 2 * h0.cur_vars.toNat := hrow.1
  have hentry : FactorRowEntryOk F0_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena
      f_bk cref res := hsp.2.2.1
  unfold FactorRowEntryOk at hentry
  have hnotbin' : ¬(cref &&& 2147483648#32 ≠ 0#32) := by
    intro h; exact h (by simpa using hnotbin)
  rw [ite_eq_right hnotbin'] at hentry
  rcases hentry with ⟨href0, _, h3, h5, _, hperm1, hperm2⟩
  have href1 : cref.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := hmono cref.toNat href0
  have hprops := arenaClauseProps_of_prefix_eq hinv0 href0 hal0_len (by omega) hpref
  have hwf := hinv1.refs_wf cref.toNat href1
  have hlen_lt : cref.toNat + 3 + len ≤ vs.arena.length := by
    have := hwf.2.2.2.1; omega
  have hlits_lt : ∀ j < len, (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat <
      2 * h.cur_vars.toNat := by
    intro j hj
    have hmem_lits : (vs.arena[cref.toNat + 3 + j]?.getD 0#32).toNat ∈
        arenaClauseLits vs.arena cref.toNat := by
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp only [arenaClauseLits]
      apply List.mem_map_of_mem
      have hm0 := List.getElem_mem (l := List.take (arenaClauseSize vs.arena cref.toNat)
        (List.drop (cref.toNat + 3) vs.arena)) (n := j) (by simp; dsimp only [len] at hj; omega)
      rwa [List.getElem_take, List.getElem_drop] at hm0
    rw [hprops.2] at hmem_lits
    rcases List.mem_cons.mp (hperm2.mem_iff.mp hmem_lits) with heq | hm_res
    · rw [heq]; omega
    · have := hsp.1 _ hm_res; omega
  exact ⟨href1, by dsimp only [len]; rw [hprops.1]; exact h3,
    by dsimp only [len]; rw [hprops.1]; exact h5, hlen_lt, hprops.1, hprops.2, hsp.1, hsp.2.1,
    hf_lt, hperm1, hperm2, hres_ent m hm_lt, hlits_lt⟩

public theorem factorStepsCap_le (n : Nat) : factorStepsCap n ≤ 256 := by
  unfold factorStepsCap; repeat (first | decide | split)

public theorem commit_pass_bounds {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} {bk bump : Nat}
    (hbd0 : FactorHdrBounds h0) (hlen0 : ArrLensOk h0 factorCommitArrs vs0)
    (hwit0 : FactorWitnessInv F0 F_cur h0 vs0)
    (hm0 : FactorBvaMatrixInv F_cur h0 vs0 (bk + 1) bump) :
    let sc := factorStepsCap h0.scratch_cap.toNat
    let ro := (vs0.scratch_buf[sc + bk]?.getD 0#32).toNat
    let qn := (vs0.scratch_buf[2 * sc + bk]?.getD 0#32).toNat
    vs0.scratch_buf.length < 2 ^ 32 ∧ bk + 1 ≤ vs0.scratch_buf.length ∧
      (∀ i < bk + 1, (vs0.scratch_buf[i]?.getD 0#32).toNat < vs0.wsort.length ∧
        2 * (vs0.scratch_buf[i]?.getD 0#32).toNat + 1 < vs0.watch_vec.length) ∧
      ro + qn ≤ vs0.scratch_buf.length ∧
      (∀ q < qn, let e := vs0.scratch_buf[ro + q]?.getD 0#32
        e &&& 0x80000000#32 ≠ 0#32 → (e &&& 0x7FFFFFFF#32).toNat < vs0.wsort.length ∧
          2 * (e &&& 0x7FFFFFFF#32).toNat + 1 < vs0.watch_vec.length) ∧
      (∀ q < qn, let e := vs0.scratch_buf[ro + q]?.getD 0#32
        e &&& 0x80000000#32 = 0#32 → e.toNat + 3 ≤ vs0.arena.length ∧
          e.toNat + 3 + (vs0.arena[e.toNat + 2]?.getD 0#32).toNat ≤ vs0.arena.length ∧
          ∀ k < (vs0.arena[e.toNat + 2]?.getD 0#32).toNat,
            (vs0.arena[e.toNat + 3 + k]?.getD 0#32).toNat < vs0.wsort.length ∧
              2 * (vs0.arena[e.toNat + 3 + k]?.getD 0#32).toNat + 1 < vs0.watch_vec.length) := by
  have hsb : vs0.scratch_buf.length = h0.scratch_cap.toNat := hlen0 .scratch_buf (by decide)
  have hws : vs0.wsort.length = 2 * h0.max_vars.toNat := hlen0 .wsort (by decide)
  have hwv : vs0.watch_vec.length = 4 * h0.max_vars.toNat := hlen0 .watch_vec (by decide)
  have har : vs0.arena.length = h0.arena_cap.toNat := hlen0 .arena (by decide)
  have hsc_lt := hbd0.scratch_cap_lt; have hcv := hbd0.cur_vars_le; have hal := hbd0.arena_len_le
  simp only [Ref.dimacsBound] at hsc_lt
  rcases hm0 with ⟨_, _, _, _, _, hrows⟩; have hrbk := hrows bk (Nat.lt_succ_self bk)
  refine ⟨by omega, by omega, fun i hi => by have := (hrows i hi).1; exact ⟨by omega, by omega⟩,
    by omega, fun q hq hbin => ?_, fun q hq hlg => ?_⟩
  · obtain ⟨_, _, _, hrow, _⟩ := hrbk.2.2.2.2.2 q hq; dsimp only [FactorRowEntryOk] at hrow
    split at hrow
    · have := hrow.1; rw [hws, hwv]; exact ⟨by omega, by omega⟩
    · contradiction
  · obtain ⟨_, _, _, hrow, _⟩ := hrbk.2.2.2.2.2 q hq; dsimp only [FactorRowEntryOk] at hrow
    split at hrow
    · rename_i hne; exact absurd hlg hne
    · obtain ⟨href, hng, _, _, _, _, _⟩ := hrow; have hwf := hwit0.arena.refs_wf _ href
      unfold arenaClauseSize at hwf
      let e := vs0.scratch_buf[(vs0.scratch_buf[factorStepsCap h0.scratch_cap.toNat + bk]?.getD
        0#32).toNat + q]?.getD 0#32
      have hbd_e : e.toNat + 3 + (vs0.arena[e.toNat + 2]?.getD 0#32).toNat ≤
          h0.arena_len.toNat := by
        have := hwf.2.2.1; have := hwf.2.2.2.1; dsimp only [e]; omega
      refine ⟨by dsimp only [e] at hbd_e; omega, by dsimp only [e] at hbd_e; omega, fun k hk => ?_⟩
      have hlen_l : (arenaClauseLits vs0.arena e.toNat).length =
          (vs0.arena[e.toNat + 2]?.getD 0#32).toNat := by
        simp only [arenaClauseLits, arenaClauseSize, List.length_map, List.length_take,
          List.length_drop]; have := hwf.2.2.1; have := hwf.2.2.2.1; dsimp only [e]; omega
      have hmem : (vs0.arena[e.toNat + 3 + k]?.getD 0#32).toNat ∈
          arenaClauseLits vs0.arena e.toNat := by
        have hbd_e' : e.toNat + 3 + k < vs0.arena.length := by dsimp only [e] at hbd_e ⊢; omega
        have hget : (arenaClauseLits vs0.arena e.toNat)[k]'(by rw [hlen_l]; exact hk) =
            (vs0.arena[e.toNat + 3 + k]?.getD 0#32).toNat := by
          unfold arenaClauseLits
          simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
          rw [List.getElem?_eq_getElem hbd_e', Option.getD_some]
        exact hget ▸ List.getElem_mem _
      have := hwit0.arena.lits_lt _ href hng _ hmem; dsimp only [e] at this
      rw [hws, hwv]; exact ⟨by omega, by omega⟩

/-! ## 5. Conflict & Unit Entailment Helpers on `FactorWitnessInv` -/

public theorem factorWitnessInv_false_entails_unit {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (wit : FactorWitnessInv F0 F_cur h vs) {l : Nat} (hl : l < 2 * h.cur_vars.toNat)
    (hval : vs.values[l]?.getD 0#8 = 255#8) :
    (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [l ^^^ 1]) := by
  have hneg : l ^^^ 1 < 2 * h.cur_vars.toNat := by
    change Ref.litNeg l < 2 * h.cur_vars.toNat
    rw [Ref.litNeg_eq]; split <;> omega
  exact wit.vals_level0_sound _ hneg ((wit.vals_neg_iff l hl).mp hval)

private theorem factorWitnessInv_toClauseTrailOk {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (wit : FactorWitnessInv F0 F_cur h vs) :
    Spec.Clause.ClauseTrailOk F0 F_cur h (vs.set .frame_trail []) := by
  have hcl : h.cur_level.toNat = 0 := by rw [wit.cur_level_zero]; rfl
  refine ⟨wit.ext_sound, wit.inconsistent_sound, by omega, wit.trail_lits_lt,
    wit.trail_vars_nodup, wit.vals_domain, wit.vals_neg_iff, wit.trail_vals_true,
    fun l hl hv hlv => by
      dsimp only [ArrVals.set] at hv hlv
      have := wit.vals_lvl_zero l hl hv; omega,
    fun l hl hv => by
      change (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat
      rw [wit.vals_lvl_zero l hl hv]; omega,
    fun i j hi hj _ hpos => by
      change 0 < (vs.level[(vs.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧ _ at hpos
      have := wit.lvl_zero j hj; omega,
    fun L h1 hL => by omega,
    fun l hl hv _ => wit.vals_level0_sound l hl hv,
    wit.trail_pos_inv, fun l hl hv _ => wit.vals_level0_rsn_none l hl hv, fun L hL => by
      have hL0 : L = 0 := (by omega); subst hL0
      change (([] : List (BitVec 32))[0]?.getD 0#32).toNat ≤ h.trail_end.toNat
      have hnil : (([] : List (BitVec 32))[0]?.getD 0#32).toNat = 0 := by decide
      rw [hnil]; exact Nat.zero_le _,
    fun L1 L2 h12 h2 => by
      have hL1 : L1 = 0 := (by omega); have hL2 : L2 = 0 := (by omega)
      subst hL1; subst hL2; exact Nat.le_refl _,
    fun L h1 hL => by omega⟩

public theorem factorWitnessInv_bin_conflict_unsat {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (wit : FactorWitnessInv F0 F_cur h vs) {a b : Nat}
    (ha : a < 2 * h.cur_vars.toNat) (hb : b < 2 * h.cur_vars.toNat)
    (hva : vs.values[a]?.getD 0#8 = 255#8) (hvb : vs.values[b]?.getD 0#8 = 255#8)
    (hent : (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [a, b])) :
    (Ref.cnfOfClauses F_cur).Unsat :=
  clauseTrailOk_bin_conflict_unsat (factorWitnessInv_toClauseTrailOk wit)
    wit.cur_level_zero ha hb hva hvb hent

public theorem factorWitnessInv_unit_conflict_unsat {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (wit : FactorWitnessInv F0 F_cur h vs) {l : Nat}
    (hl : l < 2 * h.cur_vars.toNat) (hv : vs.values[l]?.getD 0#8 = 255#8)
    (hent : (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [l])) :
    (Ref.cnfOfClauses F_cur).Unsat :=
  clauseTrailOk_unit_conflict_unsat (factorWitnessInv_toClauseTrailOk wit)
    wit.cur_level_zero hl hv hent

public theorem factorWitnessInv_bin_unit_left {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (wit : FactorWitnessInv F0 F_cur h vs) {a b : Nat} (hb : b < 2 * h.cur_vars.toNat)
    (hvb : vs.values[b]?.getD 0#8 = 255#8)
    (hent : (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [a, b])) :
    (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [a]) :=
  entails_unit_of_fals (entails_swap2 hent) (factorWitnessInv_false_entails_unit wit hb hvb)

public theorem factorWitnessInv_bin_unit_right {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (wit : FactorWitnessInv F0 F_cur h vs) {a b : Nat} (ha : a < 2 * h.cur_vars.toNat)
    (hva : vs.values[a]?.getD 0#8 = 255#8)
    (hent : (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [a, b])) :
    (Ref.cnfOfClauses F_cur).EntailsClause (Ref.cnfClause [b]) :=
  entails_unit_of_fals hent (factorWitnessInv_false_entails_unit wit ha hva)

public theorem factorWitnessInv_vals_false_of_ne {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (wit : FactorWitnessInv F0 F_cur h vs) {l : Nat} (hl : l < 2 * h.cur_vars.toNat)
    (hne0 : vs.values[l]?.getD 0#8 ≠ 0#8) (hne1 : vs.values[l]?.getD 0#8 ≠ 1#8) :
    vs.values[l]?.getD 0#8 = 255#8 := by
  rcases wit.vals_domain l hl with h0 | h1 | h2
  · exact absurd h0 hne0
  · exact absurd h1 hne1
  · exact h2

end LeanQbe.T.Examples.Kissat.Proofs.Factor
