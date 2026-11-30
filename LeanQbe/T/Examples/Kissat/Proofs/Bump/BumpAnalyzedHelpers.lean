/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Bump.kissat_bump_analyzed
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas

/-!
# Phase-1/Phase-2 Helper Invariants for `kissat_bump_analyzed` (`Proofs.Bump.BumpAnalyzedHelpers`)

Pure invariant packaging, arithmetic lemmas, and `BumpAnalyzedPost` constructors
(`set_option framecalc.check true`, zero `Proof.*` imports, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Bump

/-- Post-Phase-1 invariant package joining `allow_reasons = true`/`false` and delay-gate
branches of `kissat_bump_analyzed`, parameterized by `W2b`. -/
public structure BumpPhase1PostW (W2b : List (BitVec 64) → List (BitVec 64) → Prop)
    (allow_reasons : Bool) (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (arrs : BumpArrs) (h1 : FullHdr) (ext1 : List (BitVec 64))
    (mrk1 : List (BitVec 8)) (ws1 : List (BitVec 32)) : Prop where
  hdr : BumpHdrFrame h h1
  m6 : M6Geom hp ext1
  ext_w2a : M6ExtInitOk ext → M6ExtInitOk ext1 ∧ W2b ext ext1
  mrk_len : mrk1.length = h.max_vars.toNat
  ws1_len : ws1.length = 2 * h.max_vars.toNat
  mcl_le : h1.min_clr_len.toNat ≤ h1.cur_vars.toNat
  ws1_cov : ∀ k < h1.min_clr_len.toNat, (ws1[k]?.getD 0#32).toNat < h1.cur_vars.toNat
  cov_pres : BumpMarksCov h arrs.mark arrs.work_stk1 → BumpMarksCov h1 mrk1 ws1
  no_reasons : allow_reasons = false →
    mrk1 = arrs.mark ∧ h1.min_clr_len = h.min_clr_len ∧ ext1 = ext ∧
    ∀ k < h1.min_clr_len.toNat, (ws1[k]?.getD 0#32).toNat < h.cur_vars.toNat

public abbrev BumpPhase1Post := BumpPhase1PostW M6ExtW2bPres

public theorem bumpPhase1PostW_self {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    (hW2b_refl : ∀ ext, W2b ext ext) (allow_reasons : Bool) {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {arrs : BumpArrs}
    (hpre : BumpAnalyzedPre allow_reasons hp h ext arrs) :
    BumpPhase1PostW W2b allow_reasons hp h ext arrs h ext arrs.mark arrs.work_stk1 := by
  have hmcl_cv : h.min_clr_len.toNat ≤ h.cur_vars.toNat ∧
      ∀ k < h.min_clr_len.toNat, (arrs.work_stk1[k]?.getD 0#32).toNat < h.cur_vars.toNat := by
    by_cases har : allow_reasons = true
    · subst har
      have hc : BumpMarksCov h arrs.mark arrs.work_stk1 := hpre.mode
      exact ⟨hc.1, fun k hk => (hc.2.2.1 k hk).1⟩
    · have harf : allow_reasons = false := Bool.eq_false_iff.mpr har
      simpa [BumpAnalyzedModePre, harf] using hpre.mode
  exact
    { hdr := BumpHdrFrame.refl h
      m6 := hpre.m6
      ext_w2a := m6ExtW2aRelW_refl hW2b_refl ext
      mrk_len := hpre.lengths.mark_len
      ws1_len := hpre.lengths.work_stk1_len
      mcl_le := hmcl_cv.1
      ws1_cov := hmcl_cv.2
      cov_pres := id
      no_reasons := fun _ => ⟨rfl, rfl, rfl, hmcl_cv.2⟩ }

public theorem bumpAnalyzedPostW_of_mtf {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    {allow_reasons : Bool} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {arrs : BumpArrs} {h1 h2 : FullHdr} {ext1 : List (BitVec 64)}
    {mrk1 : List (BitVec 8)} {ws1 ws2 rp2 ws_arr2 sb2 qp2 qn2 qs2 : List (BitVec 32)}
    (hl0 : BumpLengthsOk h arrs)
    (hp1 : BumpPhase1PostW W2b allow_reasons hp h ext arrs h1 ext1 mrk1 ws1)
    (h12 : BumpHdrFrame h1 h2) (hmcl2 : h2.min_clr_len = h1.min_clr_len)
    (hws2_len : ws2.length = ws1.length) (hrp2_len : rp2.length = arrs.repr.length)
    (hws_arr2_len : ws_arr2.length = arrs.wsort.length)
    (hsb2_len : sb2.length = arrs.scratch_buf.length)
    (hqp2_len : qp2.length = arrs.q_prev.length) (hqn2_len : qn2.length = arrs.q_next.length)
    (hqs2_len : qs2.length = arrs.q_stamp.length)
    (hcov2 : BumpMarksCov h1 mrk1 ws1 → BumpMarksCov h2 mrk1 ws2)
    (hws2_cov : ∀ k < h2.min_clr_len.toNat, (ws2[k]?.getD 0#32).toNat < h2.cur_vars.toNat) :
    BumpAnalyzedPostW W2b allow_reasons hp h h2 ext ext1 arrs
      { arrs with
        mark := mrk1
        repr := rp2
        q_prev := qp2
        q_next := qn2
        q_stamp := qs2
        wsort := ws_arr2
        work_stk1 := ws2
        scratch_buf := sb2 } := by
  have h02 := BumpHdrFrame.trans hp1.hdr h12
  have hcv21 : h2.cur_vars = h1.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars h12.core
  have hcv10 : h1.cur_vars = h.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars hp1.hdr.core
  have hmv20 : h2.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars h02.cfg
  have hsc20 : h2.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap h02.cfg
  have hmcl_le2 : h2.min_clr_len.toNat ≤ h2.max_vars.toNat := by
    have := hl0.cur_vars_le; rw [hmcl2, hmv20]
    have := hp1.mcl_le; rw [hcv10] at this; omega
  refine
    { hdr := h02
      m6 := hp1.m6
      ext_w2a := hp1.ext_w2a
      lengths :=
        { bumpLengthsOk_congr_hdr hl0 h02 hmcl_le2 with
          mark_len := by rw [hmv20]; exact hp1.mrk_len
          repr_len := by rw [hmv20, hrp2_len]; exact hl0.repr_len
          q_prev_len := by rw [hmv20, hqp2_len]; exact hl0.q_prev_len
          q_next_len := by rw [hmv20, hqn2_len]; exact hl0.q_next_len
          q_stamp_len := by rw [hmv20, hqs2_len]; exact hl0.q_stamp_len
          wsort_len := by rw [hmv20, hws_arr2_len]; exact hl0.wsort_len
          work_stk1_len := by rw [hmv20, hws2_len]; exact hp1.ws1_len
          scratch_buf_len := by rw [hsc20, hsb2_len]; exact hl0.scratch_buf_len }
      values_eq := rfl
      flags_eq := rfl
      level_eq := rfl
      reason_eq := rfl
      tmp_lits_eq := rfl
      arena_eq := rfl
      cov_pres := fun hc => hcov2 (hp1.cov_pres hc)
      no_reasons := fun hf => by
        obtain ⟨hmrk, hmcl1, hext1, _⟩ := hp1.no_reasons hf
        refine ⟨hmrk, hmcl2.trans hmcl1, hext1, ?_⟩
        intro k hk
        rw [← hcv10, ← hcv21]
        exact hws2_cov k hk }

public theorem bumpAnalyzedPostW_of_vsids {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    {allow_reasons : Bool} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {arrs : BumpArrs} {h1 h2 : FullHdr} {ext1 : List (BitVec 64)}
    {mrk1 : List (BitVec 8)} {ws1 hp2 ps2 : List (BitVec 32)} {sc2 : List (BitVec 64)}
    (hl0 : BumpLengthsOk h arrs)
    (hp1 : BumpPhase1PostW W2b allow_reasons hp h ext arrs h1 ext1 mrk1 ws1)
    (h12 : BumpHdrFrame h1 h2) (hmcl2 : h2.min_clr_len = h1.min_clr_len)
    (hhp2_len : hp2.length = arrs.heap.length) (hps2_len : ps2.length = arrs.pos.length)
    (hsc2_len : sc2.length = arrs.score.length) :
    BumpAnalyzedPostW W2b allow_reasons hp h h2 ext ext1 arrs
      { arrs with
        mark := mrk1
        heap := hp2
        pos := ps2
        work_stk1 := ws1
        score := sc2 } := by
  have h02 := BumpHdrFrame.trans hp1.hdr h12
  have hcv21 : h2.cur_vars = h1.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars h12.core
  have hcv10 : h1.cur_vars = h.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars hp1.hdr.core
  have hmv20 : h2.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars h02.cfg
  have hmcl_le2 : h2.min_clr_len.toNat ≤ h2.max_vars.toNat := by
    have := hl0.cur_vars_le; rw [hmcl2, hmv20]
    have := hp1.mcl_le; rw [hcv10] at this; omega
  refine
    { hdr := h02
      m6 := hp1.m6
      ext_w2a := hp1.ext_w2a
      lengths :=
        { bumpLengthsOk_congr_hdr hl0 h02 hmcl_le2 with
          mark_len := by rw [hmv20]; exact hp1.mrk_len
          heap_len_arr := by rw [hmv20, hhp2_len]; exact hl0.heap_len_arr
          pos_len := by rw [hmv20, hps2_len]; exact hl0.pos_len
          work_stk1_len := by rw [hmv20]; exact hp1.ws1_len
          score_len := by rw [hmv20, hsc2_len]; exact hl0.score_len }
      values_eq := rfl
      flags_eq := rfl
      level_eq := rfl
      reason_eq := rfl
      tmp_lits_eq := rfl
      arena_eq := rfl
      cov_pres := fun hc => by
        exact bumpMarksCov_congr_hdr hcv21
          (congrArg FullHdrCfg.max_vars h12.cfg) hmcl2 (hp1.cov_pres hc)
      no_reasons := fun hf => by
        obtain ⟨hmrk, hmcl1, hext1, hcov⟩ := hp1.no_reasons hf
        refine ⟨hmrk, hmcl2.trans hmcl1, hext1, ?_⟩
        intro k hk
        rw [hmcl2] at hk
        exact hcov k hk }

/-- Framed transition invariant across a single `Tiers` delay or decision-rate call. -/
public structure BumpTiersStepW (W2b : List (BitVec 64) → List (BitVec 64) → Prop) (hp : BitVec 64)
    (P : BitVec 64 → FullHdr → BumpArrs → (Mem 64 → Prop) → Prop)
    (h1 : FullHdr) (ext1 : List (BitVec 64)) (arrs1 : BumpArrs) (R1 : Mem 64 → Prop)
    (h2 : FullHdr) (ext2 : List (BitVec 64)) (arrs2 : BumpArrs) (R2 : Mem 64 → Prop) : Prop where
  hdr : BumpHdrFrame h1 h2
  mcl : h2.min_clr_len = h1.min_clr_len
  m6 : M6Geom hp ext2
  ext_w2a : M6ExtInitOk ext1 → M6ExtInitOk ext2 ∧ W2b ext1 ext2
  lengths : BumpLengthsOk h2 arrs2
  values_eq : arrs2.values = arrs1.values
  mark_eq : arrs2.mark = arrs1.mark
  flags_eq : arrs2.flags = arrs1.flags
  level_eq : arrs2.level = arrs1.level
  reason_eq : arrs2.reason = arrs1.reason
  tmp_lits_eq : arrs2.tmp_lits = arrs1.tmp_lits
  arena_eq : arrs2.arena = arrs1.arena
  work_stk1_eq : arrs2.work_stk1 = arrs1.work_stk1
  ok : P hp h2 arrs2 R2

public abbrev BumpTiersStep := BumpTiersStepW M6ExtW2bPres

/-- Generic `P`-framed call spec for `Tiers` helpers called inside `kissat_bump_analyzed`. -/
@[expose] public def BumpTiersCallSpecW (W2b : List (BitVec 64) → List (BitVec 64) → Prop)
    (extra rs : List Ty)
    (P : BitVec 64 → FullHdr → BumpArrs → (Mem 64 → Prop) → Prop) : Spec (i64 :: extra) rs :=
  fun (hp, _) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (arrs : BumpArrs) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ BumpLengthsOk h arrs ∧ P hp h arrs R ∧ (BumpMem hp h ext arrs ⋆ R) m ∧
      ∀ (r : Tup Val rs) (h' : FullHdr) (ext' : List (BitVec 64)) (arrs' : BumpArrs)
        (R' : Mem 64 → Prop) (m' : Mem 64),
        BumpTiersStepW W2b hp P h ext arrs R h' ext' arrs' R' →
        (BumpMem hp h' ext' arrs' ⋆ R') m' → Q r m'

public abbrev BumpTiersCallSpec := BumpTiersCallSpecW M6ExtW2bPres

public theorem bumpLengthsOk_upd_mrk_ws1 {h h1 : FullHdr} {arrs : BumpArrs}
    {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    (hl0 : BumpLengthsOk h arrs) (hfr : BumpHdrFrame h h1)
    (hmcl : h1.min_clr_len.toNat ≤ h1.max_vars.toNat)
    (hmrk : mrk.length = h.max_vars.toNat) (hws1 : ws1.length = 2 * h.max_vars.toNat) :
    BumpLengthsOk h1 { arrs with mark := mrk, work_stk1 := ws1 } :=
  have hmv : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  { bumpLengthsOk_congr_hdr hl0 hfr hmcl with
    mark_len := by rw [hmv]; exact hmrk
    work_stk1_len := by rw [hmv]; exact hws1 }

/-- Bridge summary between Phase-1 output `(h1, ext1, arrs1, R1)` and input `(h, ext, arrs, R)`. -/
public structure BumpPhase1BridgeW (W2b : List (BitVec 64) → List (BitVec 64) → Prop)
    (allow_reasons : Bool) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (arrs : BumpArrs) (R : Mem 64 → Prop)
    (h1 : FullHdr) (ext1 : List (BitVec 64)) (arrs1 : BumpArrs) (R1 : Mem 64 → Prop) : Prop where
  hdr : BumpHdrFrame h h1
  m6 : M6Geom hp ext1
  ext_w2a : M6ExtInitOk ext → M6ExtInitOk ext1 ∧ W2b ext ext1
  values_eq : arrs1.values = arrs.values
  flags_eq : arrs1.flags = arrs.flags
  level_eq : arrs1.level = arrs.level
  reason_eq : arrs1.reason = arrs.reason
  tmp_lits_eq : arrs1.tmp_lits = arrs.tmp_lits
  arena_eq : arrs1.arena = arrs.arena
  cov_pres : BumpMarksCov h arrs.mark arrs.work_stk1 → BumpMarksCov h1 arrs1.mark arrs1.work_stk1
  no_reasons : allow_reasons = false → h1 = h ∧ ext1 = ext ∧ arrs1 = arrs ∧ R1 = R

public abbrev BumpPhase1Bridge := BumpPhase1BridgeW M6ExtW2bPres

public theorem bumpAnalyzedPostW_comp_bridge {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    (hW2b_trans : ∀ {e1 e2 e3}, W2b e1 e2 → W2b e2 e3 → W2b e1 e3)
    {allow_reasons : Bool} {hp : BitVec 64}
    {h h1 h' : FullHdr} {ext ext1 ext' : List (BitVec 64)} {arrs arrs1 arrs' : BumpArrs}
    {R R1 : Mem 64 → Prop}
    (hb : BumpPhase1BridgeW W2b allow_reasons hp h ext arrs R h1 ext1 arrs1 R1)
    (hp2 : BumpAnalyzedPostW W2b allow_reasons hp h1 h' ext1 ext' arrs1 arrs') :
    BumpAnalyzedPostW W2b allow_reasons hp h h' ext ext' arrs arrs' :=
  { hdr := BumpHdrFrame.trans hb.hdr hp2.hdr
    m6 := hp2.m6
    ext_w2a := @m6ExtW2aRelW_trans W2b (fun {_ _ _} => hW2b_trans) _ _ _ hb.ext_w2a hp2.ext_w2a
    lengths := hp2.lengths
    values_eq := hp2.values_eq.trans hb.values_eq
    flags_eq := hp2.flags_eq.trans hb.flags_eq
    level_eq := hp2.level_eq.trans hb.level_eq
    reason_eq := hp2.reason_eq.trans hb.reason_eq
    tmp_lits_eq := hp2.tmp_lits_eq.trans hb.tmp_lits_eq
    arena_eq := hp2.arena_eq.trans hb.arena_eq
    cov_pres := fun hc => hp2.cov_pres (hb.cov_pres hc)
    no_reasons := fun hf => by
      obtain ⟨rfl, rfl, rfl, _⟩ := hb.no_reasons hf
      exact hp2.no_reasons hf }

/-- Framed remainder of `BumpMem hp h ext1 arrs ⋆ R` outside `sort_bump_queue`'s footprint. -/
@[expose] public def BumpSortRem (hp : BitVec 64) (h : FullHdr) (ext1 : List (BitVec 64))
    (arrs : BumpArrs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext1 ⋆ array (t := i8) h.values arrs.values ⋆
    array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
    array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
    array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.arena arrs.arena ⋆
    array (t := i32) h.heap arrs.heap ⋆ array (t := i32) h.pos arrs.pos ⋆
    array (t := i32) h.q_prev arrs.q_prev ⋆ array (t := i32) h.q_next arrs.q_next ⋆
    array64 h.score arrs.score ⋆ R

/-- Framed remainder of `BumpMem hp h ext1 arrs ⋆ R` outside `move_to_front`'s footprint. -/
@[expose] public def BumpMtfRem (hp : BitVec 64) (h : FullHdr) (ext1 : List (BitVec 64))
    (arrs : BumpArrs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext1 ⋆ array (t := i8) h.mark arrs.mark ⋆
    array (t := i32) h.flags arrs.flags ⋆ array (t := i32) h.level arrs.level ⋆
    array (t := i32) h.reason arrs.reason ⋆ array (t := i32) h.tmp_lits arrs.tmp_lits ⋆
    array (t := i32) h.repr arrs.repr ⋆ array (t := i32) h.arena arrs.arena ⋆
    array (t := i32) h.heap arrs.heap ⋆ array (t := i32) h.pos arrs.pos ⋆
    array (t := i32) h.wsort arrs.wsort ⋆ array (t := i32) h.work_stk1 arrs.work_stk1 ⋆
    array64 h.score arrs.score ⋆ array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R

/-- Framed remainder of `BumpMem hp h ext1 arrs ⋆ R` outside `bump_variable`'s footprint. -/
@[expose] public def BumpBvRem (hp : BitVec 64) (h : FullHdr) (ext1 : List (BitVec 64))
    (arrs : BumpArrs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext1 ⋆ array (t := i8) h.values arrs.values ⋆
    array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
    array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
    array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr arrs.repr ⋆
    array (t := i32) h.arena arrs.arena ⋆ array (t := i32) h.q_prev arrs.q_prev ⋆
    array (t := i32) h.q_next arrs.q_next ⋆ array (t := i32) h.q_stamp arrs.q_stamp ⋆
    array (t := i32) h.wsort arrs.wsort ⋆ array (t := i32) h.work_stk1 arrs.work_stk1 ⋆
    array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R

/-- Framed remainder of `BumpMem hp h ext1 arrs ⋆ R` outside `bump_score_increment`. -/
@[expose] public def BumpDecayRem (hp : BitVec 64) (h : FullHdr) (ext1 : List (BitVec 64))
    (arrs : BumpArrs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext1 ⋆ array (t := i8) h.values arrs.values ⋆
    array (t := i8) h.mark arrs.mark ⋆ array (t := i32) h.flags arrs.flags ⋆
    array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
    array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.repr arrs.repr ⋆
    array (t := i32) h.arena arrs.arena ⋆ array (t := i32) h.heap arrs.heap ⋆
    array (t := i32) h.pos arrs.pos ⋆ array (t := i32) h.q_prev arrs.q_prev ⋆
    array (t := i32) h.q_next arrs.q_next ⋆ array (t := i32) h.q_stamp arrs.q_stamp ⋆
    array (t := i32) h.wsort arrs.wsort ⋆ array (t := i32) h.work_stk1 arrs.work_stk1 ⋆
    array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R

end LeanQbe.T.Examples.Kissat.Proofs.Bump
