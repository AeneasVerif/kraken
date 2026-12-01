/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec
import LeanQbe.T.Examples.Kissat.Proof.Kitten.SpecRefineBase
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Base
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_init
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_add_clause
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_analyze
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_solve
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_add_live_clause

/-!
# K2 FrameCalc → Legacy `Proof.Kitten` Compatibility Shim (`Proof.Kitten.ShimK2`)

Adapts the `5` K2 pure `FullMem`-free FrameCalc proofs (`Proofs.Kitten.*`) back to the legacy
`Proof.Kitten.Spec` contracts (`kitten_*_shim`), enabling `Proof.Kitten.Cert` to delete all `6`
legacy `Proof/Kitten/Wp*.lean` files (`WpInit`, `WpAddClause`, `WpAddLive`, `WpAnalyze0`,
`WpAnalyze`, `WpSolve`). Zero public `*_wp` theorems, zero C0 steppers, zero witness
constructors, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Kitten

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten

/-! ## 1. Local `K6` ↔ `Spec.Kitten` Compatibility Helpers -/

private def k2sToKittenSub (E : K6Sub) : Spec.Kitten.KittenSub :=
  ⟨toKittenLayout E.cap, E.effV⟩

private def k2sOfKittenState (ks : Spec.Kitten.KittenState) : K6State where
  nv := ks.nv; nc := ks.nc; lvl := ks.lvl; prop := ks.prop; trl_end := ks.trl_end
  unass := ks.unass; incons := ks.incons; qfirst := ks.qfirst; qlast := ks.qlast
  qsearch := ks.qsearch; qstamp := ks.qstamp; ticks := ks.ticks; tick_lim := ks.tick_lim
  alen := ks.alen; acap := ks.acap; nassump := ks.nassump; nkl := ks.nkl; nana := ks.nana
  status := ks.status; phase := ks.phase; openCnt := ks.openCnt; max_v := ks.max_v
  max_orig := ks.max_orig; max_cl := ks.max_cl; neq := ks.neq; hdrTail := ks.hdrTail
  lvlArr := ks.lvlArr; rsn := ks.rsn; qprev := ks.qprev; qnext := ks.qnext
  qstampArr := ks.qstampArr; trl := ks.trl; flags := ks.flags; ana := ks.ana; kl := ks.kl
  assump := ks.assump; vals := ks.vals; whead := ks.whead; wnext := ks.wnext; wblit := ks.wblit
  clOff := ks.clOff; clSz := ks.clSz; arena := ks.arena

private def k2sOfKittenSub (E : Spec.Kitten.KittenSub) (hE : E.Valid) : K6Sub :=
  ⟨⟨E.cap.maxV, E.cap.acap, ⟨hE.1.1, hE.1.2.1⟩, ⟨hE.1.2.2.1, hE.1.2.2.2.1⟩,
    hE.1.2.2.2.2.1, hE.1.2.2.2.2.2⟩, E.effV, hE.2⟩

private theorem k2s_maxV_eq (n : Nat) : k6MaxV n = Spec.Kitten.kittenMaxVars n := by
  unfold k6MaxV Spec.Kitten.kittenMaxVars k6MinScr Spec.Kitten.kittenMinScr k6MaxVCap
    Spec.Kitten.kittenMaxVCap
  rfl

private theorem k2s_subValid (E : K6Sub) : (k2sToKittenSub E).Valid :=
  ⟨⟨E.cap.hmaxV.1, E.cap.hmaxV.2, E.cap.hacap.1, E.cap.hacap.2, E.cap.hmaxV_even, E.cap.hscr⟩,
   E.heffV⟩

private theorem k2s_layoutOfCap_eq {cap : Nat} (hge : k6MinScr ≤ cap) (hlt : cap < dimacsBound) :
    toKittenLayout (k6LayoutOfCap cap hge hlt) = Spec.Kitten.kittenLayoutOfCap cap := by
  dsimp only [toKittenLayout, k6LayoutOfCap, Spec.Kitten.kittenLayoutOfCap]
  rw [k2s_maxV_eq]

private theorem k2s_interleave_eq :
    ∀ xs ys, k6Interleave xs ys = Spec.Kitten.kittenInterleave xs ys
  | x :: xs, y :: ys => by
    unfold k6Interleave Spec.Kitten.kittenInterleave; rw [k2s_interleave_eq xs ys]
  | [], _ => rfl
  | _ :: _, [] => rfl

private theorem k2s_mem_eq (E : K6Sub) (kPtr : BitVec 64) (ks : K6State) :
    K6Mem E kPtr ks = Spec.Kitten.kittenMem (k2sToKittenSub E) kPtr (toKittenState ks) := by
  unfold K6Mem K6Tree Spec.Kitten.kittenMem
  dsimp only [SepTree.eval]; simp only [sep_assoc]; rw [k2s_interleave_eq]; rfl

private theorem k2s_wchain_iff {wnext : List (BitVec 32)} {hd : BitVec 32} {ch : List Nat} :
    K5WChain wnext hd ch ↔ Spec.Kitten.KittenWChain wnext hd ch := by
  constructor
  · intro h; induction h with | nil => exact .nil | cons hw _ ih => exact .cons hw ih
  · intro h; induction h with | nil => exact .nil | cons hw _ ih => exact .cons hw ih

private theorem k2s_shapesOk_iff {E : K6Sub} {ks : K6State} :
    ks.ShapesOk E ↔ (toKittenState ks).ShapesOk (k2sToKittenSub E) := by
  constructor
  · intro h; exact ⟨h.hdrTail_len, h.lvlArr_len, h.rsn_len, h.qprev_len, h.qnext_len,
      h.qstampArr_len, h.trl_len, h.flags_len, h.ana_len, h.kl_len, h.assump_len, h.vals_len,
      h.whead_len, h.wnext_len, h.wblit_len, h.clOff_len, h.clSz_len, h.arena_len⟩
  · intro h; exact ⟨h.hdrTail_len, h.lvlArr_len, h.rsn_len, h.qprev_len, h.qnext_len,
      h.qstampArr_len, h.trl_len, h.flags_len, h.ana_len, h.kl_len, h.assump_len, h.vals_len,
      h.whead_len, h.wnext_len, h.wblit_len, h.clOff_len, h.clSz_len, h.arena_len⟩

private theorem k2s_clausesOk_iff {E : K6Sub} {P : (Nat → Bool) → Prop} {ks : K6State} :
    K6ClausesOk E P ks ↔ Spec.Kitten.KittenClausesOk (k2sToKittenSub E) P (toKittenState ks) := by
  constructor
  · intro h; exact ⟨h.acap_eq, h.max_v_eq, h.max_orig_eq, h.max_cl_eq, h.nv_le, h.nc_le,
      h.alen_le, h.nassump_le, h.nkl_le, h.nana_le, h.cl_wf, h.cl_mono, h.incons_ok,
      h.assump_ok, h.flags_clean⟩
  · intro h; exact ⟨h.acap_eq, h.max_v_eq, h.max_orig_eq, h.max_cl_eq, h.nv_le, h.nc_le,
      h.alen_le, h.nassump_le, h.nkl_le, h.nana_le, h.cl_wf, h.cl_mono, h.incons_ok,
      h.assump_ok, h.flags_clean⟩

private theorem k2s_watchesOk_iff {ks : K6State} :
    K6WatchesOk ks ↔ Spec.Kitten.KittenWatchesOk (toKittenState ks) := by
  constructor
  · rintro ⟨ch, hlen, hnd, hch, hmem⟩
    exact ⟨ch, hlen, hnd, fun l hl => k2s_wchain_iff.mp (hch l hl), hmem⟩
  · rintro ⟨ch, hlen, hnd, hch, hmem⟩
    exact ⟨ch, hlen, hnd, fun l hl => k2s_wchain_iff.mpr (hch l hl), hmem⟩

private theorem k2s_baseAssignOk_iff {P : (Nat → Bool) → Prop} {ks : K6State} :
    K6BaseAssignOk P ks ↔ Spec.Kitten.KittenBaseAssignOk P (toKittenState ks) := by
  constructor
  · intro h; exact ⟨h.trl_end_le, h.prop_le, h.unass_eq, h.vals_dom, h.vals_neg_iff,
      h.vals_nz_iff_trl, h.trl_nodup, h.trl_lt, h.trl_lvl_le, h.unass_lvl_zero, h.trl_lvl_mono,
      h.dec_earliest, h.lvl0_ok⟩
  · intro h; exact ⟨h.trl_end_le, h.prop_le, h.unass_eq, h.vals_dom, h.vals_neg_iff,
      h.vals_nz_iff_trl, h.trl_nodup, h.trl_lt, h.trl_lvl_le, h.unass_lvl_zero, h.trl_lvl_mono,
      h.dec_earliest, h.lvl0_ok⟩

private theorem k2s_anaInv_iff {E : K6Sub} {P : (Nat → Bool) → Prop} {ks : K6State} {idx : Nat} :
    K6AnaInv E P ks idx ↔
      Spec.Kitten.KittenAnaInv (k2sToKittenSub E) P (toKittenState ks) idx := by
  constructor
  · intro h
    exact ⟨k2s_shapesOk_iff.mp h.shapes, h.acap_eq, h.max_v_eq, h.max_orig_eq, h.max_cl_eq,
      h.nv_le, h.nc_le, h.alen_le, h.nassump_le, h.lvl_pos, h.idx_le, h.cl_wf, h.cl_mono,
      h.incons_ok, h.assump_ok, k2s_watchesOk_iff.mp h.watches, k2s_baseAssignOk_iff.mp h.assign,
      h.synced, h.reasons, h.nkl_pos, h.nkl_le, h.nana_le, h.ana_nodup, h.ana_lt, h.flags_seen,
      h.kl_nonTop, h.kl_injective, h.nkl_count, h.kl_nodup, h.open_eq, h.seen_in_trl⟩
  · intro h
    exact ⟨k2s_shapesOk_iff.mpr h.shapes, h.acap_eq, h.max_v_eq, h.max_orig_eq, h.max_cl_eq,
      h.nv_le, h.nc_le, h.alen_le, h.nassump_le, h.lvl_pos, h.idx_le, h.cl_wf, h.cl_mono,
      h.incons_ok, h.assump_ok, k2s_watchesOk_iff.mpr h.watches, k2s_baseAssignOk_iff.mpr h.assign,
      h.synced, h.reasons, h.nkl_pos, h.nkl_le, h.nana_le, h.ana_nodup, h.ana_lt, h.flags_seen,
      h.kl_nonTop, h.kl_injective, h.nkl_count, h.kl_nodup, h.open_eq, h.seen_in_trl⟩

private theorem k2s_btPreserved_of_k6 {ks : Spec.Kitten.KittenState} {ks' : K6State}
    (h : K6BtPreserved (k2sOfKittenState ks) ks') :
    Spec.Kitten.KittenBtPreserved ks (toKittenState ks') :=
  ⟨h.nv, h.nc, h.incons, h.alen, h.acap, h.nassump, h.nkl, h.nana, h.status, h.phase,
   h.openCnt, h.max_v, h.max_orig, h.max_cl, h.neq, h.hdrTail, h.assump, h.ana, h.kl,
   h.whead, h.wnext, h.wblit, h.clOff, h.clSz, h.arena, h.flags2_eq, h.lvlArr_kept⟩

private theorem k2s_propPreserved_of_k6 {ks : Spec.Kitten.KittenState} {ks' : K6State}
    (h : K6PropPreserved (k2sOfKittenState ks) ks') :
    Spec.Kitten.KittenPropPreserved ks (toKittenState ks') :=
  ⟨h.nv, h.nc, h.lvl, h.incons, h.alen, h.acap, h.nassump, h.status, h.openCnt, h.max_v,
   h.max_orig, h.max_cl, h.neq, h.assump⟩

private theorem k2s_anaPreserved_of_k6 {ks : Spec.Kitten.KittenState} {ks' : K6State}
    (h : K6AnaPreserved (k2sOfKittenState ks) ks') :
    Spec.Kitten.KittenAnaPreserved ks (toKittenState ks') :=
  ⟨h.nv, h.nc, h.lvl, h.prop, h.trl_end, h.unass, h.incons, h.alen, h.acap, h.nassump,
   h.status, h.max_v, h.max_orig, h.max_cl, h.neq, h.lvlArr, h.rsn, h.trl, h.vals, h.assump,
   h.whead, h.wnext, h.wblit, h.clOff, h.clSz, h.arena⟩

private theorem k2s_tailEq_of_kitten {L : K6Layout} {ks : K6State} {ks' : Spec.Kitten.KittenState}
    (h : Spec.Kitten.kittenTailEq (toKittenLayout L) (toKittenState ks) ks') :
    K6TailEq L ks (k2sOfKittenState ks') := h

private theorem k2s_litsBounded_iff {M : Nat} {ks : K6State} :
    K6LitsBounded M ks ↔ Spec.Kitten.KittenLitsBounded M (toKittenState ks) := Iff.rfl

private theorem k2s_trailLits_eq {ks : K6State} :
    k6TrailLits ks = Spec.Kitten.kittenTrailLits (toKittenState ks) := rfl

private theorem k2s_trailDecisions_eq {ks : K6State} :
    k6TrailDecisions ks = Spec.Kitten.kittenTrailDecisions (toKittenState ks) := rfl

private theorem k2s_assumpLitsS_eq {L : K6Layout} {scr : List (BitVec 32)} :
    k6AssumpLitsS L scr =
      Spec.Kitten.kittenAssumpLits (Spec.Kitten.kittenStateOfScratch (toKittenLayout L) scr) := by
  unfold k6AssumpLitsS Spec.Kitten.kittenAssumpLits
  rw [← toKittenState_ofScratch]; rfl

/-! ## 2. Sub-Spec Translations (`Proof.Kitten.Spec` → `Spec.Kitten`) -/

private theorem k2s_maxV_le : Spec.Le Spec.Kitten.kittenMaxVarsSpec m6MaxVSpec := by
  rintro ⟨cap, ⟨⟩⟩ m Q _ h
  change Q (BitVec.ofNat 64 (Spec.Kitten.kittenMaxVars cap.toNat), ()) m at h
  change Q (BitVec.ofNat 64 (k6MaxV cap.toNat), ()) m
  rwa [k2s_maxV_eq]

private theorem k2s_addTicks_le : Spec.Le Spec.Kitten.kittenAddTicksSpec k6AddTicksSpec := by
  rintro ⟨kPtr, delta, ⟨⟩⟩ m Q _ ⟨E, ks, R, hE, hsh, hm, hQ⟩
  refine ⟨k2sOfKittenSub E hE, k2sOfKittenState ks, R, k2s_shapesOk_iff.mpr hsh, ?_,
    fun tk' m' hm' => ?_⟩
  · change K6Mem (k2sOfKittenSub E hE) kPtr (k2sOfKittenState ks) ⋆ R |> (· m)
    rw [k2s_mem_eq]; exact hm
  · rw [k2s_mem_eq] at hm'; exact hQ tk' m' hm'

private theorem k2s_watch_le : Spec.Le Spec.Kitten.kittenWatchClauseSpec k6WatchSpec := by
  rintro ⟨kPtr, cid, l0, l1, ⟨⟩⟩ m Q _ ⟨E, ks, R, hE, hsh, hmv, hmc, hcid, hl0, hl1, hm, hQ⟩
  refine ⟨k2sOfKittenSub E hE, k2sOfKittenState ks, R, k2s_shapesOk_iff.mpr hsh, hmv, hmc, hcid,
    hl0, hl1, ?_, fun m' hm' => ?_⟩
  · change K6Mem (k2sOfKittenSub E hE) kPtr (k2sOfKittenState ks) ⋆ R |> (· m)
    rw [k2s_mem_eq]; exact hm
  · rw [k2s_mem_eq] at hm'; exact hQ m' hm'

private theorem k2s_assign_le : Spec.Le Spec.Kitten.kittenAssignSpec k6AssignSpec := by
  rintro ⟨kPtr, lit, rsn, ⟨⟩⟩ m Q _ ⟨E, ks, R, hE, hsh, hmv, hlit, hte, hm, hQ⟩
  refine ⟨k2sOfKittenSub E hE, k2sOfKittenState ks, R, k2s_shapesOk_iff.mpr hsh, hmv, hlit, hte, ?_,
    fun m' hm' => ?_⟩
  · change K6Mem (k2sOfKittenSub E hE) kPtr (k2sOfKittenState ks) ⋆ R |> (· m)
    rw [k2s_mem_eq]; exact hm
  · rw [k2s_mem_eq] at hm'; exact hQ m' hm'

private theorem k2s_mtf_le : Spec.Le Spec.Kitten.kittenMoveToFrontSpec k6MtfSpec := by
  rintro ⟨kPtr, v, ⟨⟩⟩ m Q _ ⟨E, ks, R, hE, hsh, hmv, hnv, hm, hQ⟩
  refine ⟨k2sOfKittenSub E hE, k2sOfKittenState ks, R, k2s_shapesOk_iff.mpr hsh, hmv, hnv, ?_,
    fun qf' ql' qs' qst' qp' qn' qsa' m' hsh' hm' => ?_⟩
  · change K6Mem (k2sOfKittenSub E hE) kPtr (k2sOfKittenState ks) ⋆ R |> (· m)
    rw [k2s_mem_eq]; exact hm
  · rw [k2s_mem_eq] at hm'
    exact hQ qf' ql' qs' qst' qp' qn' qsa' m' (k2s_shapesOk_iff.mp hsh') hm'

private theorem k2s_backtrack_le :
    Spec.Le Spec.Kitten.kittenBacktrackSpec step13K6BacktrackSpec := by
  rintro ⟨kPtr, target_lvl, ⟨⟩⟩ m Q _ ⟨E, P, ks, R, ⟨hE, hinv, hmv, hsync⟩, hm, hQ⟩
  refine ⟨k2sOfKittenSub E hE, P, k2sOfKittenState ks, R,
    k6Inv_iff.mpr hinv, hmv, hsync, ?_, fun ks' m' hinv' hsync' hlvl hte hpres htl hkept hbelow
      hm' => ?_⟩
  · change K6Mem (k2sOfKittenSub E hE) kPtr (k2sOfKittenState ks) ⋆ R |> (· m)
    rw [k2s_mem_eq]; exact hm
  · rw [k2s_mem_eq] at hm'
    exact hQ (toKittenState ks') m'
      ⟨k6Inv_iff.mp hinv', hsync', hlvl, hte, k2s_btPreserved_of_k6 hpres, htl, hkept, hbelow⟩ hm'

private theorem k2s_propagate_le :
    Spec.Le Spec.Kitten.kittenPropagateSpec step13K6PropagateSpec := by
  rintro ⟨kPtr, ⟨⟩⟩ m Q _ ⟨E, P, ks, R, ⟨hE, hinv, hmv, hsync⟩, hm, hQ⟩
  refine ⟨k2sOfKittenSub E hE, P, k2sOfKittenState ks, R,
    k6Inv_iff.mpr hinv, hmv, hsync, ?_, fun confl ks' m' hinv' hsync' hpres htl hte hkept hnew hnc
      hc hm' => ?_⟩
  · change K6Mem (k2sOfKittenSub E hE) kPtr (k2sOfKittenState ks) ⋆ R |> (· m)
    rw [k2s_mem_eq]; exact hm
  · rw [k2s_mem_eq] at hm'
    exact hQ confl (toKittenState ks') m'
      ⟨k6Inv_iff.mp hinv', hsync', k2s_propPreserved_of_k6 hpres, htl, hte, hkept, hnew, hnc, hc⟩
      hm'

private theorem k2s_anaClause_le :
    Spec.Le Spec.Kitten.kittenAnalyzeClauseSpec step13K6AnaClauseSpec := by
  rintro ⟨kPtr, cid, skip_v, ⟨⟩⟩ m Q _ ⟨E, P, ks, idx, R, ⟨hE, hana, hcid, hdec, hlits, hskip⟩, hm,
    hQ⟩
  refine ⟨k2sOfKittenSub E hE, P, k2sOfKittenState ks, idx, R,
    k2s_anaInv_iff.mpr hana, hcid, hdec, hlits, hskip, ?_,
    fun ks' m' hana' hpres htl hent hmono hm' => ?_⟩
  · change K6Mem (k2sOfKittenSub E hE) kPtr (k2sOfKittenState ks) ⋆ R |> (· m)
    rw [k2s_mem_eq]; exact hm
  · rw [k2s_mem_eq] at hm'
    exact hQ (toKittenState ks') m'
      ⟨k2s_anaInv_iff.mp hana', k2s_anaPreserved_of_k6 hpres, htl, hent, hmono⟩ hm'

private theorem k2s_analyze_le :
    Spec.Le Spec.Kitten.kittenAnalyzeSpec step13K6AnalyzeSpec := by
  rintro ⟨kPtr, confl_cid, ⟨⟩⟩ m Q _
    ⟨E, P, ks, R, ⟨hE, hinv, hmv, hsync, hlvl, hwit, hcid, hfals⟩, hm, hQ⟩
  refine ⟨k2sOfKittenSub E hE, P, k2sOfKittenState ks, R,
    k6Inv_iff.mpr hinv, hmv, hsync, hlvl, hwit, hcid, hfals, ?_,
    fun ok ks' m' hinv' hsync' hnv htl hna hass hinc hst hneq hok hm' => ?_⟩
  · change K6Mem (k2sOfKittenSub E hE) kPtr (k2sOfKittenState ks) ⋆ R |> (· m)
    rw [k2s_mem_eq]; exact hm
  · rw [k2s_mem_eq] at hm'
    refine hQ ok (toKittenState ks') m' ⟨k6Inv_iff.mp hinv', hsync', hnv, htl, hna, hass, hinc,
      hst, hneq, fun htrue => ?_⟩ hm'
    obtain ⟨hl1, hl2, hdec, htr⟩ := hok htrue
    exact ⟨hl1, hl2, fun d hd => hdec d hd, htr⟩

/-! ## 3. FullCfg Header, Array Splitting, & `LengthsOk` Helpers -/

private theorem k2s_minScr_of_pos {cap : Nat} (hpos : 0 < k6MaxV cap) : k6MinScr ≤ cap := by
  by_cases h : k6MinScr ≤ cap
  · exact h
  · exfalso; have hz := k6MaxV_eq_zero (Nat.lt_of_not_le h); omega

private theorem k2s_hdrOk_of_fullCfg {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (hscr_ge : k6MinScr ≤ c.scratch_cap) :
    Spec.Kitten.KittenHdrOk (LegacyBridge.toFullHdr c s) c.hdr c.avail
      (Spec.Kitten.kittenMaxVars c.scratch_cap) := by
  have hdb : dimacsBound < 2 ^ 64 := by unfold dimacsBound; decide
  have h2db : 2 * dimacsBound < 2 ^ 64 := by unfold dimacsBound; decide
  have hmv_lt : c.mv < 2 ^ 64 := Nat.lt_trans c.hmv hdb
  have hmaxv_lt : c.max_vars < 2 ^ 64 := Nat.lt_trans c.hmaxv h2db
  have hbva_lt : c.bva_cap < 2 ^ 64 := by have := c.hbva; omega
  have hnc_lt : c.nc < 2 ^ 64 := Nat.lt_trans c.hnc hdb
  have har_lt : c.arena_cap < 2 ^ 64 := Nat.lt_trans c.harena h2db
  have hw_lt : c.wcap < 2 ^ 64 := Nat.lt_trans c.hwcap h2db
  have hdel_lt : c.delayed_cap < 2 ^ 64 := Nat.lt_trans c.hdel hdb
  have hred_lt : c.red_cap < 2 ^ 64 := Nat.lt_trans c.hred h2db
  have hext_lt : c.extend_cap < 2 ^ 64 := Nat.lt_trans c.hext hdb
  have hscr_lt : c.scratch_cap < 2 ^ 64 := Nat.lt_trans c.hscr hdb
  have hcv_lt : s.core.cur_vars < 2 ^ 64 := Nat.lt_of_le_of_lt hlen.core_ok.cur_vars_le hmaxv_lt
  have hal_lt : s.core.arena_len < 2 ^ 64 := Nat.lt_of_le_of_lt hlen.core_ok.arena_len_le har_lt
  have hwl_lt : s.core.wlen < 2 ^ 64 := Nat.lt_of_le_of_lt hlen.core_ok.wlen_le hw_lt
  have hte_lt : s.core.trail_end < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hlen.core_ok.trail_end_le hlen.core_ok.cur_vars_le) hmaxv_lt
  have hpr_lt : s.core.propagated < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hlen.core_ok.propagated_le
      (Nat.le_trans hlen.core_ok.trail_end_le hlen.core_ok.cur_vars_le)) hmaxv_lt
  have htl_lt : s.core.tmp_len < 2 ^ 64 := Nat.lt_of_le_of_lt hlen.core_ok.tmp_len_le hmaxv_lt
  have hml_lt : s.core.min_clr_len < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hlen.core_ok.min_clr_len_le hmaxv_lt
  have hav_ge : 1152 ≤ c.avail := by
    have := c.hsize; unfold Proof.Spec.fullFixedBytes at *; omega
  have hmv_pos : 0 < Spec.Kitten.kittenMaxVars c.scratch_cap := by
    rw [← k2s_maxV_eq]; have := (k6MaxV_bounds hscr_ge).1; omega
  have bvo : ∀ n, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine
    { mv_lt := by change (BitVec.ofNat 64 c.mv).toNat < dimacsBound; rw [bvo _ hmv_lt]; exact c.hmv
      max_vars_eq := by
        change (BitVec.ofNat 64 c.max_vars).toNat =
          (BitVec.ofNat 64 c.mv).toNat + (BitVec.ofNat 64 c.bva_cap).toNat
        rw [bvo _ hmaxv_lt, bvo _ hmv_lt, bvo _ hbva_lt]; exact c.hbva
      max_vars_lt := by
        change (BitVec.ofNat 64 c.max_vars).toNat < 2 * dimacsBound
        rw [bvo _ hmaxv_lt]; exact c.hmaxv
      nc_lt := by change (BitVec.ofNat 64 c.nc).toNat < dimacsBound; rw [bvo _ hnc_lt]; exact c.hnc
      arena_cap_lt := by
        change (BitVec.ofNat 64 c.arena_cap).toNat < 2 * dimacsBound
        rw [bvo _ har_lt]; exact c.harena
      wcap_lt := by
        change (BitVec.ofNat 64 c.wcap).toNat < 2 * dimacsBound
        rw [bvo _ hw_lt]; exact c.hwcap
      delayed_cap_lt := by
        change (BitVec.ofNat 64 c.delayed_cap).toNat < dimacsBound
        rw [bvo _ hdel_lt]; exact c.hdel
      red_cap_lt := by
        change (BitVec.ofNat 64 c.red_cap).toNat < 2 * dimacsBound
        rw [bvo _ hred_lt]; exact c.hred
      extend_cap_lt := by
        change (BitVec.ofNat 64 c.extend_cap).toNat < dimacsBound
        rw [bvo _ hext_lt]; exact c.hext
      scratch_cap_lt := by
        change (BitVec.ofNat 64 c.scratch_cap).toNat < dimacsBound
        rw [bvo _ hscr_lt]; exact c.hscr
      scr_ge := by
        change Spec.Kitten.kittenMinScr ≤ (BitVec.ofNat 64 c.scratch_cap).toNat
        rw [bvo _ hscr_lt]; exact hscr_ge
      maxV_eq := by
        change Spec.Kitten.kittenMaxVars c.scratch_cap =
          Spec.Kitten.kittenMaxVars (BitVec.ofNat 64 c.scratch_cap).toNat
        rw [bvo _ hscr_lt]
      maxV_pos := hmv_pos
      avail_ge := hav_ge
      hp_fit := c.havail_fit
      hsize := by
        change Proof.Spec.fullFixedBytes (BitVec.ofNat 64 c.max_vars).toNat +
          4 * (BitVec.ofNat 64 c.arena_cap).toNat + 4 * (BitVec.ofNat 64 c.wcap).toNat +
          12 * (BitVec.ofNat 64 c.delayed_cap).toNat + 4 * (BitVec.ofNat 64 c.red_cap).toNat +
          4 * (BitVec.ofNat 64 c.extend_cap).toNat + 4 * (BitVec.ofNat 64 c.scratch_cap).toNat ≤
          c.avail
        rw [bvo _ hmaxv_lt, bvo _ har_lt, bvo _ hw_lt, bvo _ hdel_lt, bvo _ hred_lt,
          bvo _ hext_lt, bvo _ hscr_lt]
        exact c.hsize
      ptrs_eq := by
        change Spec.Internal.initPtrsUpd (LegacyBridge.toFullHdr c s) c.hdr
          (BitVec.ofNat 64 c.max_vars).toNat = LegacyBridge.toFullHdr c s
        rw [bvo _ hmaxv_lt]; rfl
      watch_stk_eq := by
        change c.pWstk = c.pArena + BitVec.ofNat 64 (4 * (BitVec.ofNat 64 c.arena_cap).toNat)
        rw [bvo _ har_lt]; rfl
      delayed_eq := by
        change c.pDelayed = c.pWstk + BitVec.ofNat 64 (4 * (BitVec.ofNat 64 c.wcap).toNat)
        rw [bvo _ hw_lt]; rfl
      red_refs_eq := by
        change c.pRedRefs = c.pDelayed +
          BitVec.ofNat 64 (12 * (BitVec.ofNat 64 c.delayed_cap).toNat)
        rw [bvo _ hdel_lt]; rfl
      extend_stk_eq := by
        change c.pExtendStk = c.pRedRefs + BitVec.ofNat 64 (4 * (BitVec.ofNat 64 c.red_cap).toNat)
        rw [bvo _ hred_lt]; rfl
      scratch_buf_eq := by
        change c.pScratchBuf = c.pExtendStk +
          BitVec.ofNat 64 (4 * (BitVec.ofNat 64 c.extend_cap).toNat)
        rw [bvo _ hext_lt]; rfl
      cur_vars_le := by
        change (BitVec.ofNat 64 s.core.cur_vars).toNat ≤ (BitVec.ofNat 64 c.max_vars).toNat
        rw [bvo _ hcv_lt, bvo _ hmaxv_lt]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by
        change (BitVec.ofNat 64 s.core.arena_len).toNat ≤ (BitVec.ofNat 64 c.arena_cap).toNat
        rw [bvo _ hal_lt, bvo _ har_lt]; exact hlen.core_ok.arena_len_le
      wlen_le := by
        change (BitVec.ofNat 64 s.core.wlen).toNat ≤ (BitVec.ofNat 64 c.wcap).toNat
        rw [bvo _ hwl_lt, bvo _ hw_lt]; exact hlen.core_ok.wlen_le
      trail_end_le := by
        change (BitVec.ofNat 64 s.core.trail_end).toNat ≤ (BitVec.ofNat 64 s.core.cur_vars).toNat
        rw [bvo _ hte_lt, bvo _ hcv_lt]; exact hlen.core_ok.trail_end_le
      propagated_le := by
        change (BitVec.ofNat 64 s.core.propagated).toNat ≤
          (BitVec.ofNat 64 s.core.trail_end).toNat
        rw [bvo _ hpr_lt, bvo _ hte_lt]; exact hlen.core_ok.propagated_le
      tmp_len_le := by
        change (BitVec.ofNat 64 s.core.tmp_len).toNat ≤ (BitVec.ofNat 64 c.max_vars).toNat
        rw [bvo _ htl_lt, bvo _ hmaxv_lt]; exact hlen.core_ok.tmp_len_le
      min_clr_len_le := by
        change (BitVec.ofNat 64 s.core.min_clr_len).toNat ≤ (BitVec.ofNat 64 c.max_vars).toNat
        rw [bvo _ hml_lt, bvo _ hmaxv_lt]; exact hlen.core_ok.min_clr_len_le }

private def k2sScrDynNoScr (c : FullCfg) (sc : FullScratch) : Mem 64 → Prop :=
  array (t := i32) c.pDelayed sc.delayed ⋆
  array (t := i32) c.pRedRefs sc.red_refs ⋆
  array (t := i32) c.pExtendStk sc.extend_stk

private def k2sScrMetaNoGu (c : FullCfg) (sc : FullScratch) : Mem 64 → Prop :=
  array64 c.pScore sc.score ⋆ array64 c.pSimSig sc.sim_sig ⋆
  array (t := i32) c.pLastLearned sc.last_learned

private def k2sArrsNoScr (c : FullCfg) (s : FullState) : Mem 64 → Prop :=
  FullCoreArrays c s.core ⋆
  (FullScrByteArrs c s.scratch ⋆ FullScrU32A c s.scratch ⋆ FullScrWksArrs c s.scratch ⋆
    FullScrMetaArrs c s.scratch ⋆ k2sScrDynNoScr c s.scratch) ⋆
  c.pad

private def k2sArrsNoGuScr (c : FullCfg) (s : FullState) : Mem 64 → Prop :=
  FullCoreArrays c s.core ⋆
  (FullScrByteArrs c s.scratch ⋆ FullScrU32A c s.scratch ⋆ FullScrWksArrs c s.scratch ⋆
    k2sScrMetaNoGu c s.scratch ⋆ k2sScrDynNoScr c s.scratch) ⋆
  c.pad

private theorem k2s_fullArrs_split_scr (c : FullCfg) (s : FullState) :
    LegacyBridge.FullArrs c s =
      (array (t := i32) c.pScratchBuf s.scratch.scratch_buf ⋆ k2sArrsNoScr c s) := by
  unfold LegacyBridge.FullArrs FullScratchArrays FullScrDynArrs k2sArrsNoScr k2sScrDynNoScr
  ac_rfl

private theorem k2s_fullArrs_split_gu_scr (c : FullCfg) (s : FullState) :
    LegacyBridge.FullArrs c s =
      (array (t := i32) c.pGlueUsed s.scratch.glue_used ⋆
        array (t := i32) c.pScratchBuf s.scratch.scratch_buf ⋆ k2sArrsNoGuScr c s) := by
  unfold LegacyBridge.FullArrs FullScratchArrays FullScrMetaArrs FullScrDynArrs k2sArrsNoGuScr
    k2sScrMetaNoGu k2sScrDynNoScr
  ac_rfl

private theorem k2s_lengthsOk_upd_scr {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    {scr' : List (BitVec 32)} (hscr' : scr'.length = c.scratch_cap) :
    ({ s with scratch := { s.scratch with scratch_buf := scr' } } : FullState).LengthsOk c :=
  ⟨hlen.core_ok, { hlen.scratch_ok with scratch_buf_len := hscr' }⟩

private theorem k2s_lengthsOk_upd_gu_scr {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    {gu' scr' : List (BitVec 32)} (hgu' : gu'.length = 64) (hscr' : scr'.length = c.scratch_cap) :
    ({ s with scratch := { s.scratch with glue_used := gu', scratch_buf := scr' } } :
      FullState).LengthsOk c :=
  ⟨hlen.core_ok, { hlen.scratch_ok with glue_used_len := hgu', scratch_buf_len := hscr' }⟩

private theorem k2s_lengthsOk_upd_fuel_scr {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (fuel' : BitVec 64) {scr' : List (BitVec 32)} (hscr' : scr'.length = c.scratch_cap) :
    ({ s with core := { s.core with fuel := fuel' }
              scratch := { s.scratch with scratch_buf := scr' } } : FullState).LengthsOk c :=
  ⟨{ hlen.core_ok with }, { hlen.scratch_ok with scratch_buf_len := hscr' }⟩

private theorem k2s_array64_eq_array (a : BitVec 64) :
    ∀ xs : List (BitVec 64), array64 a xs = array (t := i64) a xs
  | [] => rfl
  | x :: xs => by
    unfold array64 array
    have hc : cell64 a x = cell (t := i64) a x := by
      unfold cell64 cell; rfl
    have hb : BitVec.ofNat 64 i64.bytes = 8 := rfl
    rw [hc, hb, k2s_array64_eq_array (a + 8) xs]

private theorem k2s_fullHdrTailWords_toFullHdr (c : FullCfg) (s : FullState) :
    Proofs.Kitten.fullHdrTailWords (LegacyBridge.toFullHdr c s) = hdrTailWords c s := by
  simp only [Proofs.Kitten.fullHdrTailWords, Proofs.Kitten.fullHdrTailChunk0,
    Proofs.Kitten.fullHdrTailChunk1, Proofs.Kitten.fullHdrTailChunk2,
    Proofs.Kitten.fullHdrTailChunk3, hdrTailWords, HdrWordField.tailChunk0,
    HdrWordField.tailChunk1, HdrWordField.tailChunk2, HdrWordField.tailChunk3,
    List.cons_append, List.nil_append]
  rfl

/-! ## 4. All `5` K2 `kitten_*_shim` Adaptations -/

public theorem kitten_init_shim (Γ : Env) (hMaxV : Γ.Has "kitten_max_vars" m6MaxVSpec) :
    ∀ args m Q X, step13K6InitSpec args m Q X → Func.wp Γ kitten_init_body args m Q X := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q X ⟨c, s, R, rfl, hlen, hm, hbad, hok⟩
  let h := LegacyBridge.toFullHdr c s
  have hscr_c := c.hscr
  have hcap_lt : c.scratch_cap < 2 ^ 64 := by unfold dimacsBound at hscr_c; omega
  have hcap_eq : h.scratch_cap.toNat = c.scratch_cap := by
    change (BitVec.ofNat 64 c.scratch_cap).toNat = c.scratch_cap; bv_omega
  have hm_k : (Eq (h.At c.hdr) ⋆ array (t := i32) h.glue_used s.scratch.glue_used ⋆
      array (t := i32) h.scratch_buf s.scratch.scratch_buf ⋆ (k2sArrsNoGuScr c s ⋆ R)) m := by
    rw [LegacyBridge.fullMem_eq_hdr c s, k2s_fullArrs_split_gu_scr c s] at hm
    exact sep_cast hm (by ac_rfl)
  refine Proofs.Kitten.kitten_init_full_wp Γ (hMaxV.of_le k2s_maxV_le)
    c.hdr nv h s.scratch.glue_used s.scratch.scratch_buf (k2sArrsNoGuScr c s ⋆ R) m Q X
    hlen.scratch_ok.glue_used_len (hlen.scratch_ok.scratch_buf_len.trans hcap_eq.symm)
    (hcap_eq.symm ▸ c.hscr) hm_k ?_ ?_
  · intro hlow; exact hbad (by rwa [hcap_eq, ← k2s_maxV_eq] at hlow)
  · intro hmin hnv_le
    rw [hcap_eq] at hmin hnv_le
    rw [← k2s_maxV_eq] at hnv_le
    obtain ⟨L, hL_scr, hL_mv, hhwm0, hcont⟩ := hok hmin hnv_le
    have hL_eq : L = k6LayoutOfCap c.scratch_cap hmin c.hscr :=
      (k6LayoutOfCap_eq hL_scr hL_mv hmin c.hscr).symm
    have hL_toK : toKittenLayout L = Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat := by
      rw [hL_eq, hcap_eq]; exact k2s_layoutOfCap_eq hmin c.hscr
    have hhwm0_k : Spec.Kitten.KittenHwmClean
        (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) (s.scratch.glue_used[33]?.getD 0#32)
        (Spec.Kitten.kittenStateOfScratch (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat)
          s.scratch.scratch_buf) := by
      rw [← hL_toK, ← toKittenState_ofScratch]; exact k6HwmClean_iff.mp hhwm0
    refine ⟨hhwm0_k, fun gu' scr' m' hpost hm' => ?_⟩
    let s' : FullState :=
      { s with scratch := { s.scratch with glue_used := gu', scratch_buf := scr' } }
    have hscr'_len : scr'.length = c.scratch_cap := hpost.scr_len.trans hcap_eq
    have hlen' : s'.LengthsOk c := k2s_lengthsOk_upd_gu_scr hlen hpost.gu_len hscr'_len
    have hpre : ∀ i < L.k6Base, scr'[i]? = s.scratch.scratch_buf[i]? := fun i hi =>
      hpost.prefix_eq i (by rw [← hL_toK]; exact hi)
    have hm_out : (FullMem c s' ⋆ R) m' := by
      rw [LegacyBridge.fullMem_eq_hdr c s', k2s_fullArrs_split_gu_scr c s']
      exact sep_cast hm' (by ac_rfl)
    refine hcont scr' gu' m' hlen' hpre hpost.gu_other ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ hm_out
    · intro hnv_max
      have hmv_k : (k6StateOfScratch L scr').max_v.toNat = (Spec.Kitten.kittenStateOfScratch
          (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) scr').max_v.toNat := by
        change (toKittenState (k6StateOfScratch L scr')).max_v.toNat = _
        rw [toKittenState_ofScratch, hL_toK]
      rw [hmv_k] at hnv_max; exact hpost.hw_eq_max hnv_max
    · intro hnv_lt
      have hmv_k : (k6StateOfScratch L scr').max_v.toNat = (Spec.Kitten.kittenStateOfScratch
          (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) scr').max_v.toNat := by
        change (toKittenState (k6StateOfScratch L scr')).max_v.toNat = _
        rw [toKittenState_ofScratch, hL_toK]
      rw [hmv_k] at hnv_lt; exact hpost.hw_lt_max hnv_lt
    · apply k6HwmClean_iff.mpr; rw [toKittenState_ofScratch, hL_toK]; exact hpost.hwmClean
    · intro P; apply k6Inv_iff.mpr; rw [toKittenState_ofScratch, hL_toK]; exact hpost.inv P
    · rw [k6TrailSynced_iff, toKittenState_ofScratch, hL_toK]; exact hpost.sync
    · change (toKittenState (k6StateOfScratch L scr')).nv = nv
      rw [toKittenState_ofScratch, hL_toK]; exact hpost.nv_eq
    · change (toKittenState (k6StateOfScratch L scr')).nc = 0#32
      rw [toKittenState_ofScratch, hL_toK]; exact hpost.nc_eq
    · change (toKittenState (k6StateOfScratch L scr')).lvl = 0#32
      rw [toKittenState_ofScratch, hL_toK]; exact hpost.lvl_eq
    · change (toKittenState (k6StateOfScratch L scr')).prop = 0#32
      rw [toKittenState_ofScratch, hL_toK]; exact hpost.prop_eq
    · change (toKittenState (k6StateOfScratch L scr')).trl_end = 0#32
      rw [toKittenState_ofScratch, hL_toK]; exact hpost.te_eq
    · change (toKittenState (k6StateOfScratch L scr')).unass = nv
      rw [toKittenState_ofScratch, hL_toK]; exact hpost.unass_eq
    · change (toKittenState (k6StateOfScratch L scr')).incons = 0#32
      rw [toKittenState_ofScratch, hL_toK]; exact hpost.incons_eq
    · change (toKittenState (k6StateOfScratch L scr')).nassump = 0#32
      rw [toKittenState_ofScratch, hL_toK]; exact hpost.nassump_eq
    · change (toKittenState (k6StateOfScratch L scr')).status = 0#32
      rw [toKittenState_ofScratch, hL_toK]; exact hpost.status_eq
    · change (toKittenState (k6StateOfScratch L scr')).openCnt = 0#32
      rw [toKittenState_ofScratch, hL_toK]; exact hpost.open_eq
    · change (toKittenState (k6StateOfScratch L scr')).neq = 0#32
      rw [toKittenState_ofScratch, hL_toK]; exact hpost.neq_eq

public theorem kitten_add_clause_shim (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" m6MaxVSpec)
    (hAssign : Γ.Has "kitten_assign" k6AssignSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" k6AddTicksSpec)
    (hWatch : Γ.Has "kitten_watch_clause" k6WatchSpec) :
    ∀ args m Q X, step13K6AddClauseHwSpec args m Q X →
      Func.wp Γ kitten_add_clause_body args m Q X := by
  rintro ⟨hp, lits_ptr, sz, ⟨⟩⟩ m Q X
    ⟨c, s, P, L, scr, gu, xs, R, rfl, hlen, rfl, rfl, hL_scr, hL_mv, hinv, hsync, hlvl0, hsz_le,
      hsz_max, hxlits, hent, hhwm0, hm, hQ⟩
  let h := LegacyBridge.toFullHdr c s
  have hscr_ge : k6MinScr ≤ c.scratch_cap :=
    k2s_minScr_of_pos (by rw [← hL_mv]; have := L.hmaxV.1; omega)
  have hscr_lt : c.scratch_cap < 2 ^ 64 := Nat.lt_trans c.hscr (by unfold dimacsBound; decide)
  have hcap_eq : h.scratch_cap.toNat = c.scratch_cap := by
    change (BitVec.ofNat 64 c.scratch_cap).toNat = c.scratch_cap; bv_omega
  have hL_eq : L = k6LayoutOfCap c.scratch_cap hscr_ge c.hscr :=
    (k6LayoutOfCap_eq hL_scr hL_mv hscr_ge c.hscr).symm
  have hL_toK : toKittenLayout L = Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat := by
    rw [hL_eq, hcap_eq]; exact k2s_layoutOfCap_eq hscr_ge c.hscr
  have hinv_k : Spec.Kitten.KittenInv (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) P
      (Spec.Kitten.kittenStateOfScratch (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat)
        s.scratch.scratch_buf) := by
    rw [← hL_toK, ← toKittenState_ofScratch]; exact k6Inv_iff.mp hinv
  have hsync_k : Spec.Kitten.KittenTrailSynced
      (Spec.Kitten.kittenStateOfScratch (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat)
        s.scratch.scratch_buf) := by
    rw [← hL_toK, ← toKittenState_ofScratch]; exact hsync
  have hlvl_k : (Spec.Kitten.kittenStateOfScratch
      (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) s.scratch.scratch_buf).lvl = 0#32 := by
    rw [← hL_toK, ← toKittenState_ofScratch]; exact hlvl0
  have hxlits_k : ∀ i < sz.toNat, (xs[i]?.getD 0#32).toNat < 2 *
      (Spec.Kitten.kittenStateOfScratch (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat)
        s.scratch.scratch_buf).nv.toNat := by
    rw [← hL_toK, ← toKittenState_ofScratch]; exact hxlits
  have hhwm0_k : Spec.Kitten.KittenHwmClean
      (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) (s.scratch.glue_used[33]?.getD 0#32)
      (Spec.Kitten.kittenStateOfScratch (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat)
        s.scratch.scratch_buf) := by
    rw [← hL_toK, ← toKittenState_ofScratch]; exact k6HwmClean_iff.mp hhwm0
  have hpre : Proofs.Kitten.KittenAddClauseFullPre P h.scratch_cap h.scratch_buf h.glue_used
      (Proofs.Kitten.fullHdrTailWords h) s.scratch.glue_used s.scratch.scratch_buf xs sz :=
    ⟨Proofs.Kitten.fullHdrTailWords_length h, Proofs.Kitten.fullHdrTailWords_glue_used h,
      Proofs.Kitten.fullHdrTailWords_scratch_buf h, Proofs.Kitten.fullHdrTailWords_scratch_cap h,
      hcap_eq.symm ▸ hscr_ge, hcap_eq.symm ▸ c.hscr,
      hlen.scratch_ok.glue_used_len, hlen.scratch_ok.scratch_buf_len.trans hcap_eq.symm,
      hinv_k, hsync_k, hlvl_k, hsz_le, hsz_max, hxlits_k, hent, hhwm0_k⟩
  have hm_k : (array (t := i64) (c.hdr + 32#64) (Proofs.Kitten.fullHdrTailWords h) ⋆
      array (t := i32) h.scratch_buf s.scratch.scratch_buf ⋆
      array (t := i32) h.glue_used s.scratch.glue_used ⋆ array (t := i32) lits_ptr xs ⋆ R) m := by
    rw [k2s_fullHdrTailWords_toFullHdr, ← k2s_array64_eq_array]; exact hm
  refine Proofs.Kitten.kitten_add_clause_full_wp Γ
    (hMaxV.of_le k2s_maxV_le) (hAssign.of_le k2s_assign_le)
    (hAddTicks.of_le k2s_addTicks_le) (hWatch.of_le k2s_watch_le)
    c.hdr lits_ptr sz P h.scratch_cap h.scratch_buf h.glue_used (Proofs.Kitten.fullHdrTailWords h)
    s.scratch.glue_used s.scratch.scratch_buf xs R m Q X hpre hm_k ?_
  intro ok gu' scr' m' hpost hm'
  let s' : FullState :=
    { s with scratch := { s.scratch with scratch_buf := scr', glue_used := gu' } }
  have hscr'_len : scr'.length = c.scratch_cap := hpost.scr_len.trans hcap_eq
  have hlen' : s'.LengthsOk c := k2s_lengthsOk_upd_gu_scr hlen hpost.gu_len hscr'_len
  have hpre_eq : ∀ i < L.k6Base, scr'[i]? = s.scratch.scratch_buf[i]? := fun i hi =>
    hpost.prefix_eq i (by rw [← hL_toK]; exact hi)
  have hhwm' : K6HwmClean L (gu'[33]?.getD 0#32) (k6StateOfScratch L scr') := by
    apply k6HwmClean_iff.mpr; rw [toKittenState_ofScratch, hL_toK]; exact hpost.hwmClean
  have hinv' : K6Inv L P (k6StateOfScratch L scr') := by
    apply k6Inv_iff.mpr; rw [toKittenState_ofScratch, hL_toK]; exact hpost.inv
  have hm_out : (array64 (c.hdr + 32) (hdrTailWords c s') ⋆ array (t := i32) c.pScratchBuf scr' ⋆
      array (t := i32) c.pGlueUsed gu' ⋆ array (t := i32) lits_ptr xs ⋆ R) m' := by
    rw [k2s_array64_eq_array, ← k2s_fullHdrTailWords_toFullHdr]
    exact sep_cast hm' (by ac_rfl)
  refine hQ ok scr' gu' m' hlen' hpre_eq hpost.gu_other hhwm' hinv' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hm_out
  · rw [k6TrailSynced_iff, toKittenState_ofScratch, hL_toK]; exact hpost.sync
  · change (toKittenState (k6StateOfScratch L scr')).lvl = 0#32
    rw [toKittenState_ofScratch, hL_toK]; exact hpost.lvl_zero
  · change (toKittenState (k6StateOfScratch L scr')).nv =
      (toKittenState (k6StateOfScratch L s.scratch.scratch_buf)).nv
    rw [toKittenState_ofScratch, toKittenState_ofScratch, hL_toK]; exact hpost.nv_eq
  · change (toKittenState (k6StateOfScratch L scr')).nassump =
      (toKittenState (k6StateOfScratch L s.scratch.scratch_buf)).nassump
    rw [toKittenState_ofScratch, toKittenState_ofScratch, hL_toK]; exact hpost.nassump_eq
  · rw [k2s_assumpLitsS_eq, k2s_assumpLitsS_eq, hL_toK]; exact hpost.assump_eq
  · intro hok
    have := hpost.false_eq hok
    rw [← hL_toK, ← toKittenState_ofScratch, ← toKittenState_ofScratch] at this
    exact congrArg k2sOfKittenState this
  · intro h2
    have hge := hpost.ge2_pres h2
    rw [← hL_toK, ← toKittenState_ofScratch, ← toKittenState_ofScratch] at hge
    exact hge
  · intro M h1 h2 h3
    have h2' : Spec.Kitten.KittenLitsBounded M
        (Spec.Kitten.kittenStateOfScratch (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat)
          s.scratch.scratch_buf) := by
      rw [← hL_toK, ← toKittenState_ofScratch]; exact k2s_litsBounded_iff.mp h2
    have h3' : ∀ l ∈ Spec.Kitten.kittenTrailLits
        (Spec.Kitten.kittenStateOfScratch (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat)
          s.scratch.scratch_buf), l < 2 * M := by
      rw [← hL_toK, ← toKittenState_ofScratch, ← k2s_trailLits_eq]; exact h3
    obtain ⟨hb1, hb2⟩ := hpost.lits_bounded M h1 h2' h3'
    rw [← hL_toK, ← toKittenState_ofScratch] at hb1 hb2
    exact ⟨k2s_litsBounded_iff.mpr hb1, by rwa [k2s_trailLits_eq]⟩
  · have hm_hw := hpost.hwm_mono
    rw [← hL_toK, ← toKittenState_ofScratch] at hm_hw; exact hm_hw

public theorem kitten_analyze_shim (Γ : Env)
    (hAnaCl : Γ.Has "kitten_analyze_clause" step13K6AnaClauseSpec)
    (hBt : Γ.Has "kitten_backtrack" step13K6BacktrackSpec)
    (hMtf : Γ.Has "kitten_move_to_front" k6MtfSpec)
    (hWatch : Γ.Has "kitten_watch_clause" k6WatchSpec)
    (hAssign : Γ.Has "kitten_assign" k6AssignSpec) :
    ∀ args m Q X, step13K6AnalyzeSpec args m Q X → Func.wp Γ kitten_analyze_body args m Q X := by
  rintro ⟨kPtr, confl_cid, ⟨⟩⟩ m Q X ⟨E, P, ks, R, hinv, hmv, hsync, hlvl, hwit, hcid, hfals, hm,
    hQ⟩
  refine Proofs.Kitten.kitten_analyze_wp Γ
    (hAnaCl.of_le k2s_anaClause_le) (hBt.of_le k2s_backtrack_le)
    (hMtf.of_le k2s_mtf_le) (hWatch.of_le k2s_watch_le) (hAssign.of_le k2s_assign_le)
    (kPtr, confl_cid, ()) m Q X
    ⟨k2sToKittenSub E, P, toKittenState ks, R,
      ⟨k2s_subValid E, k6Inv_iff.mp hinv, hmv, hsync, hlvl, hwit, hcid, hfals⟩,
      k2s_mem_eq E kPtr ks ▸ hm, fun ok ks' m' hpost hm' => ?_⟩
  refine hQ ok (k2sOfKittenState ks') m'
    (k6Inv_iff.mpr hpost.inv) hpost.sync hpost.nv_eq (k2s_tailEq_of_kitten hpost.tail)
    hpost.nassump_eq hpost.assump_eq hpost.incons_eq hpost.status_eq hpost.neq_eq
    (fun htrue => ?_) (by rwa [k2s_mem_eq])
  obtain ⟨hl1, hl2, hdec, htr⟩ := hpost.ok_true htrue
  refine ⟨hl1, hl2, fun d hd => ?_, htr⟩
  rw [k2s_trailDecisions_eq] at hd ⊢; exact hdec d hd

public theorem kitten_solve_shim (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" m6MaxVSpec)
    (hBt : Γ.Has "kitten_backtrack" step13K6BacktrackSpec)
    (hAssign : Γ.Has "kitten_assign" k6AssignSpec)
    (hProp : Γ.Has "kitten_propagate" step13K6PropagateSpec)
    (hAna : Γ.Has "kitten_analyze" step13K6AnalyzeSpec) :
    ∀ args m Q X, step13K6SolveSpec args m Q X → Func.wp Γ kitten_solve_body args m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q X ⟨c, s, P, L, R, rfl, hlen, hL_scr, hL_mv, hinv, hm, hQ⟩
  let h := LegacyBridge.toFullHdr c s
  have hscr_ge : k6MinScr ≤ c.scratch_cap :=
    k2s_minScr_of_pos (by rw [← hL_mv]; have := L.hmaxV.1; omega)
  have hscr_lt : c.scratch_cap < 2 ^ 64 := Nat.lt_trans c.hscr (by unfold dimacsBound; decide)
  have hcap_eq : h.scratch_cap.toNat = c.scratch_cap := by
    change (BitVec.ofNat 64 c.scratch_cap).toNat = c.scratch_cap; bv_omega
  have hL_eq : L = k6LayoutOfCap c.scratch_cap hscr_ge c.hscr :=
    (k6LayoutOfCap_eq hL_scr hL_mv hscr_ge c.hscr).symm
  have hL_toK : toKittenLayout L = Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat := by
    rw [hL_eq, hcap_eq]; exact k2s_layoutOfCap_eq hscr_ge c.hscr
  have hinv_k : Spec.Kitten.KittenInv (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) P
      (Spec.Kitten.kittenStateOfScratch (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat)
        s.scratch.scratch_buf) := by
    rw [← hL_toK, ← toKittenState_ofScratch]; exact k6Inv_iff.mp hinv
  have hm_k : (Eq (h.At c.hdr) ⋆ array (t := i32) h.scratch_buf s.scratch.scratch_buf ⋆
      (k2sArrsNoScr c s ⋆ R)) m := by
    rw [LegacyBridge.fullMem_eq_hdr c s, k2s_fullArrs_split_scr c s] at hm
    exact sep_cast hm (by ac_rfl)
  refine Proofs.Kitten.kitten_solve_full_wp Γ
    (hMaxV.of_le k2s_maxV_le) (hBt.of_le k2s_backtrack_le)
    (hAssign.of_le k2s_assign_le) (hProp.of_le k2s_propagate_le)
    (hAna.of_le k2s_analyze_le)
    c.hdr tick_lim P h s.scratch.scratch_buf (k2sArrsNoScr c s ⋆ R) m Q X
    ⟨hcap_eq.symm ▸ hscr_ge, hcap_eq.symm ▸ c.hscr,
      hlen.scratch_ok.scratch_buf_len.trans hcap_eq.symm, hinv_k⟩ hm_k ?_
  intro r fuel' scr' m' hpost hm'
  let s' : FullState :=
    { s with core := { s.core with fuel := fuel' },
             scratch := { s.scratch with scratch_buf := scr' } }
  have hscr'_len : scr'.length = c.scratch_cap := hpost.scr_len.trans hcap_eq
  have hlen' : s'.LengthsOk c := k2s_lengthsOk_upd_fuel_scr hlen fuel' hscr'_len
  have hpre : ∀ i < L.k6Base, scr'[i]? = s.scratch.scratch_buf[i]? := fun i hi =>
    hpost.prefix_eq i (by rw [← hL_toK]; exact hi)
  have hinv' : K6Inv L P (k6StateOfScratch L scr') := by
    apply k6Inv_iff.mpr; rw [toKittenState_ofScratch, hL_toK]; exact hpost.inv
  have hm_out : (FullMem c s' ⋆ R) m' := by
    rw [LegacyBridge.fullMem_eq_hdr c s', k2s_fullArrs_split_scr c s']
    have hhdr_eq : LegacyBridge.toFullHdr c s' = { h with fuel := fuel' } := rfl
    have harr_eq : k2sArrsNoScr c s' = k2sArrsNoScr c s := rfl
    rw [hhdr_eq, harr_eq]; exact sep_cast hm' (by ac_rfl)
  refine hQ r fuel' scr' m' hlen' hpost.fuel_le hpre hinv' ?_ ?_ ?_ ?_ ?_ ?_
    hpost.res_dom ?_ ?_ hm_out
  · rw [k6TrailSynced_iff, toKittenState_ofScratch, hL_toK]; exact hpost.sync
  · change (toKittenState (k6StateOfScratch L scr')).nv =
      (toKittenState (k6StateOfScratch L s.scratch.scratch_buf)).nv
    rw [toKittenState_ofScratch, toKittenState_ofScratch, hL_toK]; exact hpost.nv_eq
  · have ht := hpost.tail_eq; rw [← hL_toK, ← toKittenState_ofScratch, ← toKittenState_ofScratch]
      at ht
    exact ht
  · change (toKittenState (k6StateOfScratch L scr')).nassump =
      (toKittenState (k6StateOfScratch L s.scratch.scratch_buf)).nassump
    rw [toKittenState_ofScratch, toKittenState_ofScratch, hL_toK]; exact hpost.nassump_eq
  · rw [k2s_assumpLitsS_eq, k2s_assumpLitsS_eq, hL_toK]; exact hpost.assump_eq
  · change (toKittenState (k6StateOfScratch L scr')).neq =
      (toKittenState (k6StateOfScratch L s.scratch.scratch_buf)).neq
    rw [toKittenState_ofScratch, toKittenState_ofScratch, hL_toK]; exact hpost.neq_eq
  · intro hinc; apply hpost.incons_det
    rw [← hL_toK, ← toKittenState_ofScratch]; exact hinc
  · intro hr β hP
    rw [k2s_assumpLitsS_eq, hL_toK]
    exact hpost.unsat_ok hr β hP

public theorem kitten_add_live_clause_shim (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" m6MaxVSpec)
    (hBt : Γ.Has "kitten_backtrack" step13K6BacktrackSpec)
    (hAssign : Γ.Has "kitten_assign" k6AssignSpec)
    (hWatch : Γ.Has "kitten_watch_clause" k6WatchSpec)
    (hProp : Γ.Has "kitten_propagate" step13K6PropagateSpec) :
    ∀ args m Q X, step13K6AddLiveSpec args m Q X →
      Func.wp Γ kitten_add_live_clause_body args m Q X := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨c, s, P, L, R, rfl, hlen, hL_scr, hL_mv, hinv, ha_lt, hu, hb, hm,
    hQ⟩
  let h := LegacyBridge.toFullHdr c s
  have hscr_ge : k6MinScr ≤ c.scratch_cap :=
    k2s_minScr_of_pos (by rw [← hL_mv]; have := L.hmaxV.1; omega)
  have hk := k2s_hdrOk_of_fullCfg hlen hscr_ge
  have hscr_lt : c.scratch_cap < 2 ^ 64 := Nat.lt_trans c.hscr (by unfold dimacsBound; decide)
  have hcap_eq : h.scratch_cap.toNat = c.scratch_cap := by
    change (BitVec.ofNat 64 c.scratch_cap).toNat = c.scratch_cap; bv_omega
  have hL_eq : L = k6LayoutOfCap c.scratch_cap hscr_ge c.hscr :=
    (k6LayoutOfCap_eq hL_scr hL_mv hscr_ge c.hscr).symm
  have hL_toK : toKittenLayout L = Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat := by
    rw [hL_eq, hcap_eq]; exact k2s_layoutOfCap_eq hscr_ge c.hscr
  have hinv_k : Spec.Kitten.KittenInv (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) P
      (Spec.Kitten.kittenStateOfScratch (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat)
        s.scratch.scratch_buf) := by
    rw [← hL_toK, ← toKittenState_ofScratch]; exact k6Inv_iff.mp hinv
  have ha_k : a.toNat < 2 * (Spec.Kitten.kittenStateOfScratch
      (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) s.scratch.scratch_buf).nv.toNat := by
    rw [← hL_toK, ← toKittenState_ofScratch]; exact ha_lt
  have hb_k : b ≠ 0xFFFFFFFF#32 → b.toNat < 2 * (Spec.Kitten.kittenStateOfScratch
      (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) s.scratch.scratch_buf).nv.toNat ∧
      SemEntails P [a.toNat, b.toNat] := by
    intro hbne; rw [← hL_toK, ← toKittenState_ofScratch]; exact hb hbne
  have hm_k : (Eq (h.At c.hdr) ⋆ array (t := i32) h.scratch_buf s.scratch.scratch_buf ⋆
      (k2sArrsNoScr c s ⋆ R)) m := by
    rw [LegacyBridge.fullMem_eq_hdr c s, k2s_fullArrs_split_scr c s] at hm
    exact sep_cast hm (by ac_rfl)
  refine Proofs.Kitten.kitten_add_live_clause_wp Γ
    (hMaxV.of_le k2s_maxV_le) (hBt.of_le k2s_backtrack_le) (hAssign.of_le k2s_assign_le)
    (hWatch.of_le k2s_watch_le) (hProp.of_le k2s_propagate_le)
    (c.hdr, a, b, ()) m Q X ⟨P, h, c.avail, Spec.Kitten.kittenMaxVars c.scratch_cap,
      s.scratch.scratch_buf, k2sArrsNoScr c s ⋆ R,
      ⟨hk, hlen.scratch_ok.scratch_buf_len.trans hcap_eq.symm, hinv_k, ha_k, hu, hb_k⟩,
      hm_k, fun scr' m' hpost hm' => ?_⟩
  let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
  have hscr'_len : scr'.length = c.scratch_cap := hpost.scr_len.trans hcap_eq
  have hlen' : s'.LengthsOk c := k2s_lengthsOk_upd_scr hlen hscr'_len
  have hpre : ∀ i < L.k6Base, scr'[i]? = s.scratch.scratch_buf[i]? := fun i hi =>
    hpost.prefix_eq i (by rw [← hL_toK]; exact hi)
  have hinv' : K6Inv L P (k6StateOfScratch L scr') := by
    apply k6Inv_iff.mpr; rw [toKittenState_ofScratch, hL_toK]; exact hpost.inv
  have hsync' : K6TrailSynced (k6StateOfScratch L scr') := by
    rw [k6TrailSynced_iff, toKittenState_ofScratch, hL_toK]; exact hpost.sync
  have hnv' : (k6StateOfScratch L scr').nv = (k6StateOfScratch L s.scratch.scratch_buf).nv := by
    change (toKittenState (k6StateOfScratch L scr')).nv =
      (toKittenState (k6StateOfScratch L s.scratch.scratch_buf)).nv
    rw [toKittenState_ofScratch, toKittenState_ofScratch, hL_toK]; exact hpost.nv_eq
  have htail' : K6TailEq L (k6StateOfScratch L s.scratch.scratch_buf)
      (k6StateOfScratch L scr') := by
    have ht := hpost.tail_eq; rw [← hL_toK, ← toKittenState_ofScratch, ← toKittenState_ofScratch]
      at ht
    exact ht
  have hna' : (k6StateOfScratch L scr').nassump =
      (k6StateOfScratch L s.scratch.scratch_buf).nassump := by
    change (toKittenState (k6StateOfScratch L scr')).nassump =
      (toKittenState (k6StateOfScratch L s.scratch.scratch_buf)).nassump
    rw [toKittenState_ofScratch, toKittenState_ofScratch, hL_toK]; exact hpost.nassump_eq
  have hass' : k6AssumpLitsS L scr' = k6AssumpLitsS L s.scratch.scratch_buf := by
    have ha := hpost.assump_eq; rw [← hL_toK, ← toKittenState_ofScratch, ← toKittenState_ofScratch]
      at ha
    exact ha
  have hneq' : (k6StateOfScratch L scr').neq = (k6StateOfScratch L s.scratch.scratch_buf).neq := by
    change (toKittenState (k6StateOfScratch L scr')).neq =
      (toKittenState (k6StateOfScratch L s.scratch.scratch_buf)).neq
    rw [toKittenState_ofScratch, toKittenState_ofScratch, hL_toK]; exact hpost.neq_eq
  have hm_out : (FullMem c s' ⋆ R) m' := by
    rw [LegacyBridge.fullMem_eq_hdr c s', k2s_fullArrs_split_scr c s']
    exact sep_cast hm' (by ac_rfl)
  exact hQ scr' m' hlen' hpre hinv' hsync' hnv' htail' hna' hass' hneq' hm_out

end LeanQbe.T.Examples.Kissat.Proof.Kitten
