/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Parse.Spec
public import LeanQbe.T.Examples.Kissat.Spec.Parse
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Deps
public import LeanQbe.T.Examples.Kissat.Proof.Parse.Tumble
public import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Logic.MemLemmas

/-!
# Bridge Primitives for `Proof.Parse.Shim` (`Proof.Parse.ShimBase`)

Pure callee spec bridges (`Float64`, `Dimacs`), `parseExtra` segment extra frame, bidirectional
`FullMem` / `FullM6HdrMem` ↔ `ArrSet` open/reconstruct helpers, header-bound / `ParseSparseInvW`
bridges, and `toFullHdr_*` state update equalities (`0` `public section`, `0` `*_wp` names).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Parse.Shim

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Parse
open LeanQbe.T.Examples.Kissat.Proofs.Parse
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Parse
open LeanQbe.T.Examples.Kissat.Proof.Parse.Spec
open Kraken.Bedrock2.Test

/-! ## 1. Pure `Float64` & `Dimacs` Callee Adapters -/

private theorem dimacsState_eq_At (p mv nc cur val : BitVec 64) :
    Proof.Spec.dimacsState p mv nc cur val =
      Eq (({ mv := mv, nc := nc, cur := cur, val := val : KissatDimacs }).At p) := by
  have hbytes :
      bytes64 [mv, nc, cur, val] =
        ({ mv := mv, nc := nc, cur := cur, val := val : KissatDimacs }).toBytes := by
    simp [bytes64, KissatDimacs.toBytes]
  have hbytesOf :
      bytesOf (t := i64) [mv, nc, cur, val] = bytes64 [mv, nc, cur, val] := by
    simp [bytesOf, bytes64, Ty.bytes, Ty.size, i64, toBits]
  funext m
  apply propext
  constructor
  · intro hm
    rw [Proof.Spec.dimacsState, array64_eq_array] at hm
    have heq := array_eq_bytesOf (t := i64) p [mv, nc, cur, val]
      (by simp [Ty.bytes, Ty.size, i64]) hm
    rw [hbytesOf, hbytes] at heq
    exact heq.symm
  · intro hm
    change ({ mv := mv, nc := nc, cur := cur, val := val : KissatDimacs }).At p = m at hm
    subst hm
    change array64 p [mv, nc, cur, val] _
    dsimp only [KissatDimacs.At]
    rw [← hbytes]
    exact array64_bytes p [mv, nc, cur, val] (by simp)

private def toOldNextLit : Spec.Dimacs.NextLitRes → Proof.Spec.NextLitRes
  | .err => .err
  | .endClause rest => .endClause rest
  | .lit l rest => .lit l rest

private theorem toOldNextLit_eq (mv : Nat) (bs : List UInt8) :
    toOldNextLit (Spec.Dimacs.nextLitPure mv bs) = Proof.Spec.nextLitPure mv bs := by
  simp only [Spec.Dimacs.nextLitPure, Proof.Spec.nextLitPure]
  cases Ref.skipWsComments bs with
  | nil => rfl
  | cons b rest =>
    dsimp only
    by_cases hb : (b == 45) = true
    · simp only [hb, ↓reduceIte]
      cases Ref.parseNat rest with
      | none => rfl
      | some p =>
        dsimp only
        by_cases hrng : (decide (1 ≤ p.1) && decide (p.1 ≤ mv)) = true <;>
          simp [hrng, toOldNextLit]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases Ref.parseNat (b :: rest) with
      | none => rfl
      | some p =>
        rcases p with ⟨v, r'⟩
        cases v with
        | zero => rfl
        | succ k => by_cases hle : k + 1 ≤ mv <;> simp [hle, toOldNextLit]

private theorem bv64_ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp

public theorem f64_inv_bridge {Γ : Env}
    (hInv : Γ.Has "f64u_inv_u64" Float64.Spec.f64uPure1Spec) :
    Γ.Has "f64u_inv_u64" Spec.Float64.f64uInvU64Spec := hInv

public theorem f64_sub_bridge {Γ : Env}
    (hSub : Γ.Has "f64u_sub" Float64.Spec.f64uPure2Spec) :
    Γ.Has "f64u_sub" Spec.Float64.f64uSubSpec := hSub

public theorem skipWsComments_bridge {Γ : Env}
    (hSwc : Γ.Has "kissat_skip_ws_comments" Dimacs.Spec.kissatSkipWsCommentsSpec) :
    Γ.Has "kissat_skip_ws_comments" Spec.Dimacs.kissatSkipWsCommentsSpec := hSwc

public theorem nextLit_bridge {Γ : Env}
    (hNL : Γ.Has "kissat_next_lit" Dimacs.Spec.kissatNextLitSpec) :
    Γ.Has "kissat_next_lit" Spec.Dimacs.kissatNextLitSpec := by
  rintro ⟨cend, d_ptr, ⟨⟩⟩ m Q X ⟨d, cnf_ptr, cnfBytes, i0, R, hcur, hcend, hfit, hi0, hm, hQ⟩
  have hmv_of : BitVec.ofNat 64 d.mv.toNat = d.mv := bv64_ofNat_toNat' d.mv
  refine hNL (cend, d_ptr, ()) m Q X
    ⟨cnf_ptr, d.nc, d.val, d.mv.toNat, cnfBytes, i0, R, hcend, hfit, d.mv.isLt, hi0, ?_, ?_⟩
  · rwa [← hcur, hmv_of, dimacsState_eq_At]
  · have hnl_eq := toOldNextLit_eq d.mv.toNat (cnfBytes.drop i0)
    cases hnew : Spec.Dimacs.nextLitPure d.mv.toNat (cnfBytes.drop i0)
    · rw [hnew] at hQ hnl_eq; dsimp only at hQ
      change Proof.Spec.NextLitRes.err = _ at hnl_eq
      rw [← hnl_eq]; dsimp only
      intro cur' val' m' hm'
      refine hQ cur' val' m' ?_
      rwa [hmv_of, dimacsState_eq_At] at hm'
    · rename_i rest
      rw [hnew] at hQ hnl_eq; dsimp only at hQ
      change Proof.Spec.NextLitRes.endClause rest = _ at hnl_eq
      rw [← hnl_eq]; dsimp only
      intro j m' hj hi' hd' hm'
      refine hQ j m' hj hi' hd' ?_
      rwa [hmv_of, dimacsState_eq_At] at hm'
    · rename_i l rest
      rw [hnew] at hQ hnl_eq; dsimp only at hQ
      change Proof.Spec.NextLitRes.lit l rest = _ at hnl_eq
      rw [← hnl_eq]; dsimp only
      intro j m' hl hlb hj hi' hd' hm'
      refine hQ j m' hl hlb hj hi' hd' ?_
      rwa [hmv_of, dimacsState_eq_At] at hm'

public theorem skipClause_bridge {Γ : Env}
    (hSk : Γ.Has "kissat_skip_clause" fullSkipClSpec) :
    Γ.Has "kissat_skip_clause" Spec.Dimacs.kissatSkipClauseSpec := by
  rintro ⟨cend, d_ptr, ⟨⟩⟩ m Q X ⟨d, cnf_ptr, cnfBytes, i0, R, hcur, hcend, hfit, hi0, hm, hQ⟩
  have hmv_of : BitVec.ofNat 64 d.mv.toNat = d.mv := bv64_ofNat_toNat' d.mv
  refine hSk (cend, d_ptr, ()) m Q X
    ⟨cnf_ptr, d.nc, d.val, d.mv.toNat, cnfBytes, i0, R, hcend, hfit, d.mv.isLt, hi0, ?_, ?_⟩
  · rwa [← hcur, hmv_of, dimacsState_eq_At]
  · cases hpc : Ref.parseClause d.mv.toNat (cnfBytes.drop i0)
    · rw [hpc] at hQ; dsimp only at hQ ⊢
      intro cur' val' m' hm'
      refine hQ cur' val' m' ?_
      rwa [hmv_of, dimacsState_eq_At] at hm'
    · rename_i p; rcases p with ⟨cl, rest⟩
      rw [hpc] at hQ; dsimp only at hQ ⊢
      intro j m' hpos hj hi' hd' hm'
      refine hQ j m' hpos hj hi' hd' ?_
      rwa [hmv_of, dimacsState_eq_At] at hm'

/-! ## 2. Segment Extra Frame & `FullMem` Open / Reconstruct Helpers -/

@[expose] public def parseExtra (c : FullCfg) (as : List ArrayFieldTag) : ParseExtraFrame :=
  fun hp h m =>
    ∃ s_ex : FullState,
      hp = c.hdr ∧ (toFullHdr c s_ex).CfgEq h ∧
      s_ex.LengthsOk c ∧ h.min_clr_len.toNat ≤ c.max_vars ∧
      (ArrSet (toFullHdr c s_ex) (ArrayFieldTag.all.filter (· ∉ as))
        (toArrVals s_ex) ⋆ c.pad) m

public theorem parseExtra_ok (c : FullCfg) (as : List ArrayFieldTag) :
    ParseExtraFrameOk (parseExtra c as) := by
  intro hp h h' hcfg hmcl
  funext m
  apply propext
  constructor
  · rintro ⟨s_ex, rfl, hce, hlen, hmcl_le, hm⟩
    exact ⟨s_ex, rfl, hce.trans hcfg, hlen, hmcl ▸ hmcl_le, hm⟩
  · rintro ⟨s_ex, rfl, hce, hlen, hmcl_le, hm⟩
    exact ⟨s_ex, rfl, hce.trans hcfg.symm, hlen, hmcl.symm ▸ hmcl_le, hm⟩

public theorem open_parseMem {c : FullCfg} {as : List ArrayFieldTag} (hnd : as.Nodup)
    {s : FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : s.LengthsOk c)
    (hm : (FullMem c s ⋆ R) m) :
    (Eq ((toFullHdr c s).At c.hdr) ⋆ ArrSet (toFullHdr c s) as (toArrVals s) ⋆
      parseExtra c as c.hdr (toFullHdr c s) ⋆ R) m := by
  have hmc : (toFullHdr c s).min_clr_len.toNat ≤ c.max_vars := by
    rw [(Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen).2.2.2.2.2.2]
    exact hlen.core_ok.min_clr_len_le
  rw [fullMem_carve_arrSet c s as hnd] at hm
  exact sep_mono_mid (fun _ h2 => ⟨s, rfl, rfl, hlen, hmc, h2⟩)
    (by simpa only [sep_assoc] using hm)

public theorem open_parseM6 {c : FullCfg} {as : List ArrayFieldTag} (hnd : as.Nodup)
    {ext : List (BitVec 64)} {s : FullState} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : s.LengthsOk c)
    (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
      ArrSet (toFullHdr c s) as (toArrVals s) ⋆
      parseExtra c as c.hdr (toFullHdr c s) ⋆ R) m := by
  have hmc : (toFullHdr c s).min_clr_len.toNat ≤ c.max_vars := by
    rw [(Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen).2.2.2.2.2.2]
    exact hlen.core_ok.min_clr_len_le
  rw [fullM6HdrMem_hdr_ext] at hm
  have h1 : (Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304) ext ⋆
      ArrSet (toFullHdr c s) as (toArrVals s) ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) ⋆ c.pad) ⋆
      R) m := by
    rw [fullArrs_carve_arrSet c s as hnd] at hm
    simpa only [sep_assoc] using hm
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  rw [hsub] at h1
  have h_in : ∀ m3 : Mem 64,
      ((Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
          ArrSet (toFullHdr c s) as (toArrVals s)) ⋆
        (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) ⋆ c.pad)) m3 →
      ((Eq ((toFullHdr c s).At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext ⋆
          ArrSet (toFullHdr c s) as (toArrVals s)) ⋆
        parseExtra c as c.hdr (toFullHdr c s)) m3 :=
    fun _ hm3 => sep_mono_r (fun _ h2 => ⟨s, rfl, rfl, hlen, hmc, h2⟩) hm3
  exact sep_mono h_in h1

@[expose] public def withArrVals (s : FullState) (vs : ArrVals) : FullState :=
  { core :=
      { s.core with
        vals := vs.values, lit_mark := vs.lit_mark, mrk := vs.mark, flags := vs.flags,
        lvl := vs.level, rsns := vs.reason, trl := vs.trail, trail_pos := vs.trail_pos,
        tmp := vs.tmp_lits, min_clr := vs.min_clr, frame_trail := vs.frame_trail,
        frame_dec := vs.frame_dec, wvec := vs.watch_vec, repr := vs.repr, min_stk := vs.min_stk,
        arena := vs.arena, wstk := vs.watch_stk }
    scratch :=
      { s.scratch with
        walk_vals := vs.walk_vals, phases := vs.phases, phases_target := vs.phases_target,
        phases_best := vs.phases_best, walk_best := vs.walk_best, heap := vs.heap, pos := vs.pos,
        shrink_stk := vs.shrink_stk, q_prev := vs.q_prev, q_next := vs.q_next,
        q_stamp := vs.q_stamp, wsort := vs.wsort, work_stk1 := vs.work_stk1,
        work_stk2 := vs.work_stk2, tarjan_mark := vs.tarjan_mark,
        tarjan_reach := vs.tarjan_reach, score := vs.score, sim_sig := vs.sim_sig,
        glue_used := vs.glue_used, last_learned := vs.last_learned, delayed := vs.delayed,
        red_refs := vs.red_refs, extend_stk := vs.extend_stk, scratch_buf := vs.scratch_buf } }

private theorem toArrVals_withArrVals (s : FullState) (vs : ArrVals) :
    toArrVals (withArrVals s vs) = vs := by
  apply ArrVals.ext
  intro t
  cases t <;> rfl

private theorem toFullHdr_withArrVals (c : FullCfg) (s : FullState) (vs : ArrVals) :
    toFullHdr c (withArrVals s vs) = toFullHdr c s := rfl

public theorem sep_cast {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) : Q m :=
  heq ▸ h

private theorem if_ofNat64_eq {n : Nat} {bv : BitVec 64} (hn : n < 2 ^ 64) :
    (if BitVec.ofNat 64 n = bv then n else bv.toNat) = bv.toNat := by
  split <;> rename_i heq
  · rw [← heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  · rfl

private theorem withArrVals_withHdr_lengthsOk {c : FullCfg} {h : FullHdr} {as : List ArrayFieldTag}
    {vs : ArrVals} {s_ex : FullState}
    (hcfg : (toFullHdr c s_ex).CfgEq h) (hlen_ex : s_ex.LengthsOk c)
    (hna : ArrayFieldTag.min_stk ∉ as) (hl : ArrLensOk h as vs)
    (hcv : h.cur_vars.toNat ≤ c.max_vars) (hal : h.arena_len.toNat ≤ c.arena_cap)
    (hwl : h.wlen.toNat ≤ c.wcap) (hte : h.trail_end.toNat ≤ h.cur_vars.toNat)
    (hpr : h.propagated.toNat ≤ h.trail_end.toNat) (htl : h.tmp_len.toNat ≤ c.max_vars)
    (hmc : h.min_clr_len.toNat ≤ c.max_vars) :
    let vs' := mergeArrVals as vs (toArrVals s_ex)
    ((withArrVals s_ex vs').withHdr h).LengthsOk c := by
  intro vs'
  let s' := (withArrVals s_ex vs').withHdr h
  have hvals_s' : toArrVals s' = vs' := by
    dsimp only [s']; rw [toArrVals_withHdr, toArrVals_withArrVals]
  have hlen_fn : ∀ t : ArrayFieldTag,
      (toArrVals s' t).length = (toArrVals s_ex t).length := by
    intro t
    rw [hvals_s']
    by_cases ha : t ∈ as
    · rw [mergeArrVals_mem ha, hl t ha, expectedArrLen_congr_hdr hcfg t,
        Proof.Dense.Shim.arrLensOk_of_legacy hlen_ex hna t ha]
    · rw [mergeArrVals_not_mem ha]
  have hcap := Proof.Dense.Shim.hdr_cap_toNat_eqs c s_ex
  have hb64 := fun (k : Nat) (hk : k ≤ c.max_vars) =>
    Nat.lt_of_le_of_lt hk (by rw [← hcap.1]; exact BitVec.isLt _)
  have ha64 := fun (k : Nat) (hk : k ≤ c.arena_cap) =>
    Nat.lt_of_le_of_lt hk (by rw [← hcap.2.1]; exact BitVec.isLt _)
  have hw64 := fun (k : Nat) (hk : k ≤ c.wcap) =>
    Nat.lt_of_le_of_lt hk (by rw [← hcap.2.2.1]; exact BitVec.isLt _)
  have hk0 := hlen_ex.core_ok
  have hs0 := hlen_ex.scratch_ok
  have he_cv : s'.core.cur_vars = h.cur_vars.toNat := by
    dsimp only [s', FullState.withHdr, withArrVals]
    exact if_ofNat64_eq (hb64 _ hk0.cur_vars_le)
  have he_al : s'.core.arena_len = h.arena_len.toNat := by
    dsimp only [s', FullState.withHdr, withArrVals]
    exact if_ofNat64_eq (ha64 _ hk0.arena_len_le)
  have he_wl : s'.core.wlen = h.wlen.toNat := by
    dsimp only [s', FullState.withHdr, withArrVals]
    exact if_ofNat64_eq (hw64 _ hk0.wlen_le)
  have he_te : s'.core.trail_end = h.trail_end.toNat := by
    dsimp only [s', FullState.withHdr, withArrVals]
    exact if_ofNat64_eq (hb64 _ (Nat.le_trans hk0.trail_end_le hk0.cur_vars_le))
  have he_pr : s'.core.propagated = h.propagated.toNat := by
    dsimp only [s', FullState.withHdr, withArrVals]
    exact if_ofNat64_eq (hb64 _ (Nat.le_trans hk0.propagated_le
      (Nat.le_trans hk0.trail_end_le hk0.cur_vars_le)))
  have he_tl : s'.core.tmp_len = h.tmp_len.toNat := by
    dsimp only [s', FullState.withHdr, withArrVals]
    exact if_ofNat64_eq (hb64 _ hk0.tmp_len_le)
  have he_mc : s'.core.min_clr_len = h.min_clr_len.toNat := by
    dsimp only [s', FullState.withHdr, withArrVals]
    exact if_ofNat64_eq (hb64 _ hk0.min_clr_len_le)
  refine
    { core_ok :=
        { vals_len := (hlen_fn .values).trans hk0.vals_len
          lit_mark_len := (hlen_fn .lit_mark).trans hk0.lit_mark_len
          mrk_len := (hlen_fn .mark).trans hk0.mrk_len
          flags_len := (hlen_fn .flags).trans hk0.flags_len
          lvl_len := (hlen_fn .level).trans hk0.lvl_len
          rsns_len := (hlen_fn .reason).trans hk0.rsns_len
          trl_len := (hlen_fn .trail).trans hk0.trl_len
          trail_pos_len := (hlen_fn .trail_pos).trans hk0.trail_pos_len
          tmp_len_arr := (hlen_fn .tmp_lits).trans hk0.tmp_len_arr
          min_clr_len_arr := (hlen_fn .min_clr).trans hk0.min_clr_len_arr
          frame_trail_len := (hlen_fn .frame_trail).trans hk0.frame_trail_len
          frame_dec_len := (hlen_fn .frame_dec).trans hk0.frame_dec_len
          wvec_len := (hlen_fn .watch_vec).trans hk0.wvec_len
          repr_len := (hlen_fn .repr).trans hk0.repr_len
          min_stk_len := (hlen_fn .min_stk).trans hk0.min_stk_len
          arena_len_arr := (hlen_fn .arena).trans hk0.arena_len_arr
          wstk_len_arr := (hlen_fn .watch_stk).trans hk0.wstk_len_arr
          cur_vars_ge := Nat.zero_le _
          cur_vars_le := he_cv ▸ hcv
          arena_len_le := he_al ▸ hal
          wlen_le := he_wl ▸ hwl
          trail_end_le := he_te ▸ he_cv ▸ hte
          propagated_le := he_pr ▸ he_te ▸ hpr
          tmp_len_le := he_tl ▸ htl
          min_clr_len_le := he_mc ▸ hmc }
      scratch_ok :=
        { walk_vals_len := (hlen_fn .walk_vals).trans hs0.walk_vals_len
          phases_len := (hlen_fn .phases).trans hs0.phases_len
          phases_target_len := (hlen_fn .phases_target).trans hs0.phases_target_len
          phases_best_len := (hlen_fn .phases_best).trans hs0.phases_best_len
          walk_best_len := (hlen_fn .walk_best).trans hs0.walk_best_len
          heap_len_arr := (hlen_fn .heap).trans hs0.heap_len_arr
          pos_len := (hlen_fn .pos).trans hs0.pos_len
          shrink_stk_len := (hlen_fn .shrink_stk).trans hs0.shrink_stk_len
          q_prev_len := (hlen_fn .q_prev).trans hs0.q_prev_len
          q_next_len := (hlen_fn .q_next).trans hs0.q_next_len
          q_stamp_len := (hlen_fn .q_stamp).trans hs0.q_stamp_len
          wsort_len := (hlen_fn .wsort).trans hs0.wsort_len
          work_stk1_len := (hlen_fn .work_stk1).trans hs0.work_stk1_len
          work_stk2_len := (hlen_fn .work_stk2).trans hs0.work_stk2_len
          tarjan_mark_len := (hlen_fn .tarjan_mark).trans hs0.tarjan_mark_len
          tarjan_reach_len := (hlen_fn .tarjan_reach).trans hs0.tarjan_reach_len
          score_len := (hlen_fn .score).trans hs0.score_len
          sim_sig_len := (hlen_fn .sim_sig).trans hs0.sim_sig_len
          glue_used_len := (hlen_fn .glue_used).trans hs0.glue_used_len
          last_learned_len := (hlen_fn .last_learned).trans hs0.last_learned_len
          delayed_len_arr := (hlen_fn .delayed).trans hs0.delayed_len_arr
          red_refs_len := (hlen_fn .red_refs).trans hs0.red_refs_len
          extend_stk_len := (hlen_fn .extend_stk).trans hs0.extend_stk_len
          scratch_buf_len := (hlen_fn .scratch_buf).trans hs0.scratch_buf_len } }

@[expose] public def zeroParseScalars (s : FullState) : FullState :=
  { core := { s.core with cur_level := 0 }
    scratch := { s.scratch with extend_len := 0 } }

private theorem zeroParseScalars_lengthsOk {c : FullCfg} {s : FullState} (h : s.LengthsOk c) :
    (zeroParseScalars s).LengthsOk c :=
  { core_ok := { h.core_ok with }, scratch_ok := { h.scratch_ok with } }

private theorem reconstruct_parseMem {c : FullCfg} {hp : BitVec 64} {h : FullHdr}
    {as : List ArrayFieldTag} (hnd : as.Nodup) (hna : ArrayFieldTag.min_stk ∉ as)
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hl : ArrLensOk h as vs)
    (hcv : h.cur_vars.toNat ≤ c.max_vars) (hal : h.arena_len.toNat ≤ c.arena_cap)
    (hwl : h.wlen.toNat ≤ c.wcap) (hte : h.trail_end.toNat ≤ h.cur_vars.toNat)
    (hpr : h.propagated.toNat ≤ h.trail_end.toNat) (htl : h.tmp_len.toNat ≤ c.max_vars)
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ parseExtra c as hp h ⋆ R) m) :
    ∃ s_ex : FullState,
      let s_z := zeroParseScalars s_ex
      let s' := (withArrVals s_z (mergeArrVals as vs (toArrVals s_ex))).withHdr h
      hp = c.hdr ∧ (toFullHdr c s_ex).CfgEq h ∧ s_ex.LengthsOk c ∧
      toFullHdr c s' = h ∧ s'.LengthsOk c ∧
      s'.core.cur_level = h.cur_level.toNat ∧ s'.scratch.extend_len = h.extend_len.toNat ∧
      (∀ a ∈ as, (toArrVals s') a = vs a) ∧
      (∀ a ∉ as, (toArrVals s') a = (toArrVals s_ex) a) ∧
      (FullMem c s' ⋆ R) m := by
  rw [sep_comm (Eq (h.At hp) ⋆ ArrSet h as vs) (parseExtra c as hp h), sep_assoc] at hm
  unfold parseExtra at hm
  rw [sep_ex_l] at hm
  obtain ⟨s_ex, hm⟩ := hm
  rw [sep_pure_l, sep_pure_l, sep_pure_l, sep_pure_l] at hm
  rcases hm with ⟨rhp, hcfg, hlen_ex, hmc, hm⟩
  subst rhp
  let vs' := mergeArrVals as vs (toArrVals s_ex)
  let s_z := zeroParseScalars s_ex
  let s' := (withArrVals s_z vs').withHdr h
  have hcfg1 : (toFullHdr c (withArrVals s_z vs')).CfgEq h := by
    rw [toFullHdr_withArrVals]; exact hcfg
  have hhdr : toFullHdr c s' = h := toFullHdr_withHdr hcfg1
  have hvals_s' : toArrVals s' = vs' := by
    dsimp only [s', s_z]
    rw [toArrVals_withHdr, toArrVals_withArrVals]
  have hlen' : s'.LengthsOk c :=
    withArrVals_withHdr_lengthsOk hcfg (zeroParseScalars_lengthsOk hlen_ex) hna hl
      hcv hal hwl hte hpr htl hmc
  have hcl' : s'.core.cur_level = h.cur_level.toNat := by
    change (if BitVec.ofNat 64 (0 : Nat) = h.cur_level then 0 else h.cur_level.toNat) =
      h.cur_level.toNat
    exact if_ofNat64_eq (by decide)
  have hel' : s'.scratch.extend_len = h.extend_len.toNat := by
    change (if BitVec.ofNat 64 (0 : Nat) = h.extend_len then 0 else h.extend_len.toNat) =
      h.extend_len.toNat
    exact if_ofNat64_eq (by decide)
  have hin : ∀ a ∈ as, (toArrVals s') a = vs a := fun a ha => by
    rw [hvals_s']; exact mergeArrVals_mem ha
  have hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s_ex) a := fun a ha => by
    rw [hvals_s']; exact mergeArrVals_not_mem ha
  have hm_out : (FullMem c s' ⋆ R) m := by
    have h_lhs : ArrSet h as vs = ArrSet (toFullHdr c s') as (toArrVals s') := by
      rw [hhdr, hvals_s']
      exact ArrSet.congr_vals fun _ ha => (mergeArrVals_mem ha).symm
    have h_rhs :
        ArrSet (toFullHdr c s_ex) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s_ex) =
          ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') := by
      rw [ArrSet.congr_hdr hcfg, ← hhdr, hvals_s']
      refine ArrSet.congr_vals fun t ht => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at ht
      exact (mergeArrVals_not_mem ht.2).symm
    have hm1 : (Eq ((toFullHdr c s').At c.hdr) ⋆
        ArrSet (toFullHdr c s') as (toArrVals s') ⋆
        (ArrSet (toFullHdr c s') (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') ⋆ c.pad) ⋆
        R) m := by
      rw [← h_lhs, ← h_rhs, hhdr]
      exact sep_cast hm (by ac_rfl)
    rw [fullMem_carve_arrSet c s' as hnd]
    exact sep_cast hm1 (by ac_rfl)
  exact ⟨s_ex, rfl, hcfg, hlen_ex, hhdr, hlen', hcl', hel', hin, hout, hm_out⟩

private theorem reconstruct_parseM6 {c : FullCfg} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hna : ArrayFieldTag.min_stk ∉ as)
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hl : ArrLensOk h as vs)
    (hcv : h.cur_vars.toNat ≤ c.max_vars) (hal : h.arena_len.toNat ≤ c.arena_cap)
    (hwl : h.wlen.toNat ≤ c.wcap) (hte : h.trail_end.toNat ≤ h.cur_vars.toNat)
    (hpr : h.propagated.toNat ≤ h.trail_end.toNat) (htl : h.tmp_len.toNat ≤ c.max_vars)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h as vs ⋆
      parseExtra c as hp h ⋆ R) m) :
    ∃ s_ex : FullState,
      let s_z := zeroParseScalars s_ex
      let s' := (withArrVals s_z (mergeArrVals as vs (toArrVals s_ex))).withHdr h
      hp = c.hdr ∧ (toFullHdr c s_ex).CfgEq h ∧ s_ex.LengthsOk c ∧
      toFullHdr c s' = h ∧ s'.LengthsOk c ∧
      s'.core.cur_level = h.cur_level.toNat ∧ s'.scratch.extend_len = h.extend_len.toNat ∧
      (∀ a ∈ as, (toArrVals s') a = vs a) ∧
      (∀ a ∉ as, (toArrVals s') a = (toArrVals s_ex) a) ∧
      (FullM6HdrMem c ext s' ⋆ R) m := by
  have hsub : (c.hdr - 2304 : BitVec 64) = c.hdr - 2304#64 := rfl
  have hm1 : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ parseExtra c as hp h ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨s_ex, rfl, hcfg, hlen_ex, hhdr, hlen', hcl', hel', hin, hout, hm_full⟩ :=
    reconstruct_parseMem hnd hna hl hcv hal hwl hte hpr htl hm1
  refine ⟨s_ex, rfl, hcfg, hlen_ex, hhdr, hlen', hcl', hel', hin, hout, ?_⟩
  rw [fullM6HdrMem_hdr_ext, hsub]
  rw [fullMem_eq_hdr] at hm_full
  exact sep_cast hm_full (by ac_rfl)

/-! ## 3. Header Bounds & `ParseSparseInvW` / `Tumble` Bridges -/

public theorem parseHdrBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hext : s.scratch.extend_len ≤ c.extend_cap) :
    ParseHdrBounds (toFullHdr c s) := by
  have hd := Proof.Dense.Shim.denseHdrBounds_of_legacy hlen
  obtain ⟨hmv_eq, _, _, hdc_n, _, _, hec_n, hmvd, _⟩ :=
    Proof.Dense.Shim.hdr_cap_toNat_eqs c s
  have hel_n := Proof.Dense.Shim.hdr_extend_len_toNat (c := c) (s := s) hext
  have htl_n := (Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen).2.2.2.2.2.1
  have hnc_n : (toFullHdr c s).d.nc.toNat = c.nc := by
    change (BitVec.ofNat 64 c.nc).toNat = c.nc
    have := c.hnc
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold dimacsBound at this; omega)
  have hmv_le : c.mv ≤ c.max_vars := by have := c.hbva; omega
  exact
    { dense := hd
      mv_lt := by rw [hmvd]; exact c.hmv
      mv_le_max := by rw [hmvd, hmv_eq]; exact hmv_le
      nc_lt := by rw [hnc_n]; exact c.hnc
      delayed_cap_lt := by rw [hdc_n]; exact c.hdel
      extend_cap_lt := by rw [hec_n]; exact c.hext
      extend_len_le := by rw [hel_n, hec_n]; exact hext
      tmp_len_le := by rw [htl_n, hmv_eq]; exact hlen.core_ok.tmp_len_le }

public theorem parseHdrSoftBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) :
    ParseHdrSoftBounds false (toFullHdr c s) := by
  have hd := Proof.Dense.Shim.denseHdrBounds_of_legacy hlen
  obtain ⟨hmv_eq, _, _, hdc_n, _, _, hec_n, hmvd, _⟩ :=
    Proof.Dense.Shim.hdr_cap_toNat_eqs c s
  have htl_n := (Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen).2.2.2.2.2.1
  have hnc_n : (toFullHdr c s).d.nc.toNat = c.nc := by
    change (BitVec.ofNat 64 c.nc).toNat = c.nc
    have := c.hnc
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold dimacsBound at this; omega)
  have hmv_le : c.mv ≤ c.max_vars := by have := c.hbva; omega
  exact
    { dense := hd
      mv_lt := by rw [hmvd]; exact c.hmv
      mv_le_max := by rw [hmvd, hmv_eq]; exact hmv_le
      nc_lt := by rw [hnc_n]; exact c.hnc
      delayed_cap_lt := by rw [hdc_n]; exact c.hdel
      extend_cap_lt := by rw [hec_n]; exact c.hext
      tmp_len_le := by rw [htl_n, hmv_eq]; exact hlen.core_ok.tmp_len_le
      extend_len_le := fun h => absurd h Bool.false_ne_true }

private theorem reconstruct_bounds_of_dense {c : FullCfg} {s_ex : FullState} {h : FullHdr}
    (hcfg : (toFullHdr c s_ex).CfgEq h) (hd : DenseHdrBounds h)
    (htl : h.tmp_len.toNat ≤ h.max_vars.toNat) :
    h.cur_vars.toNat ≤ c.max_vars ∧ h.arena_len.toNat ≤ c.arena_cap ∧
    h.wlen.toNat ≤ c.wcap ∧ h.trail_end.toNat ≤ h.cur_vars.toNat ∧
    h.propagated.toNat ≤ h.trail_end.toNat ∧ h.tmp_len.toNat ≤ c.max_vars := by
  obtain ⟨hmv_c, hac_c, hwc_c, _, _, _, _, _, _⟩ :=
    Proof.Dense.Shim.hdr_cap_toNat_eqs c s_ex
  have hmv : h.max_vars.toNat = c.max_vars := by
    rw [← hmv_c]; exact congrArg (fun g : FullHdrCfg => g.max_vars.toNat) hcfg
  have hac : h.arena_cap.toNat = c.arena_cap := by
    rw [← hac_c]; exact congrArg (fun g : FullHdrCfg => g.arena_cap.toNat) hcfg
  have hwc : h.wcap.toNat = c.wcap := by
    rw [← hwc_c]; exact congrArg (fun g : FullHdrCfg => g.wcap.toNat) hcfg
  exact ⟨hmv ▸ hd.cur_vars_le, hac ▸ hd.arena_len_le, hwc ▸ hd.wlen_le,
    hd.trail_end_le, hd.propagated_le, hmv ▸ htl⟩

public theorem parseSparseInvW_of_legacy {c : FullCfg} {F_abs : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} {h : FullHdr} {vs : ArrVals}
    (hhdr : toFullHdr c s = h) (hcl0 : s.core.cur_level = 0)
    (hinv : FullSparseInvW c F_abs F_cur s)
    (hin : ∀ a ∈ parseClauseArrs, (toArrVals s) a = vs a) :
    ParseSparseInvW F_abs F_cur h vs := by
  obtain ⟨hlen_s, hw_s, ⟨hmrk_s, hlm_s⟩, hnd_s, ⟨hll_s, hext_s⟩, hdm_s⟩ := hinv
  have hcok_n := Proof.Dense.Shim.coreWitnessInv_of_legacy hlen_s hw_s
  rw [hhdr] at hcok_n
  have hwat_n := Proof.Dense.Shim.denseWatchLargeOk_of_legacy hlen_s hw_s.bcp_ok
  rw [hhdr] at hwat_n
  have hcongr := Proof.Dense.Shim.coreWitnessInv_congr_vals
    (hin .values (by decide)).symm (hin .level (by decide)).symm
    (hin .reason (by decide)).symm (hin .trail (by decide)).symm
    (hin .trail_pos (by decide)).symm (hin .frame_trail (by decide)).symm
    (hin .watch_vec (by decide)).symm (hin .arena (by decide)).symm
    (hin .watch_stk (by decide)).symm hcok_n
  have hmv_eq : h.max_vars.toNat = c.max_vars := by
    rw [← hhdr]; exact (Proof.Dense.Shim.hdr_cap_toNat_eqs c s).1
  have hal_eq : h.arena_len.toNat = s.core.arena_len := by
    rw [← hhdr]; exact (Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen_s).2.1
  have hec_eq : h.extend_cap.toNat = c.extend_cap := by
    rw [← hhdr]; exact (Proof.Dense.Shim.hdr_cap_toNat_eqs c s).2.2.2.2.2.2.1
  have hel_eq : h.extend_len.toNat = s.scratch.extend_len := by
    rw [← hhdr]; exact Proof.Dense.Shim.hdr_extend_len_toNat hext_s
  have hcl_zero : h.cur_level = 0#64 := by
    rw [← hhdr]; change BitVec.ofNat 64 s.core.cur_level = 0#64; rw [hcl0]
  have hdm_zero : h.dense_mode = 0#64 := by rw [← hhdr]; exact hdm_s
  have hmrk : vs.mark = s.core.mrk := (hin .mark (by decide)).symm
  have hlm : vs.lit_mark = s.core.lit_mark := (hin .lit_mark (by decide)).symm
  have har : vs.arena = s.core.arena := (hin .arena (by decide)).symm
  have hll : vs.last_learned = s.scratch.last_learned := (hin .last_learned (by decide)).symm
  exact
    { witness := hcongr
      watch_ok := Proofs.Dense.denseWatchLargeOk_congr hwat_n rfl rfl rfl rfl
        har (hin .watch_vec (by decide)).symm (hin .watch_stk (by decide)).symm
      cur_level_zero := hcl_zero
      marks_clear :=
        ⟨fun v hv => by rw [hmrk]; exact hmrk_s v (hmv_eq ▸ hv),
         fun l hl => by rw [hlm]; exact hlm_s l (hmv_eq ▸ hl)⟩
      arena_nodup := by
        rw [hal_eq, har]
        exact Proof.Dense.Shim.arenaVarsNodup_of_legacy hnd_s
      last_learned := by
        rw [hal_eq, har, hll]
        exact Proof.Dense.Shim.lastLearnedWf_of_legacy hll_s
      extend_len_le := by rw [hel_eq, hec_eq]; exact hext_s
      dense_zero := hdm_zero }

public theorem parseSparseInvW_to_legacy {c : FullCfg} {F_abs : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState} {h : FullHdr} {vs : ArrVals}
    (hhdr : toFullHdr c s = h) (hlen : s.LengthsOk c)
    (hcl : s.core.cur_level = h.cur_level.toNat)
    (hext : s.scratch.extend_len = h.extend_len.toNat)
    (hinv : ParseSparseInvW F_abs F_cur h vs)
    (hin : ∀ a ∈ parseClauseArrs, (toArrVals s) a = vs a) :
    FullSparseInvW c F_abs F_cur s := by
  have hcl_hdr : (toFullHdr c s).cur_level = 0#64 := by rw [hhdr]; exact hinv.cur_level_zero
  have hcl_s : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by
    rw [hcl, hhdr]
  have hfd_ok : Proof.Dense.Shim.FrameDecOk (toFullHdr c s) s.core.frame_dec :=
    Proof.Dense.Shim.frameDecOk_of_level0 hcl_hdr
  have hcore_vs : CoreWitnessInv F_abs F_cur (toFullHdr c s) (toArrVals s) := by
    have h1 := Proof.Dense.Shim.coreWitnessInv_congr_vals
      (hin .values (by decide)) (hin .level (by decide))
      (hin .reason (by decide)) (hin .trail (by decide))
      (hin .trail_pos (by decide)) (hin .frame_trail (by decide))
      (hin .watch_vec (by decide)) (hin .arena (by decide))
      (hin .watch_stk (by decide)) hinv.witness
    rwa [← hhdr] at h1
  have hmv_eq : h.max_vars.toNat = c.max_vars := by
    rw [← hhdr]; exact (Proof.Dense.Shim.hdr_cap_toNat_eqs c s).1
  have hal_eq : h.arena_len.toNat = s.core.arena_len := by
    rw [← hhdr]; exact (Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen).2.1
  have hec_eq : h.extend_cap.toNat = c.extend_cap := by
    rw [← hhdr]; exact (Proof.Dense.Shim.hdr_cap_toNat_eqs c s).2.2.2.2.2.2.1
  have hmrk : s.core.mrk = vs.mark := hin .mark (by decide)
  have hlm : s.core.lit_mark = vs.lit_mark := hin .lit_mark (by decide)
  have har : s.core.arena = vs.arena := hin .arena (by decide)
  have hll : s.scratch.last_learned = vs.last_learned := hin .last_learned (by decide)
  have hdm : s.core.dense_mode = 0#64 := by
    have := hinv.dense_zero; rwa [← hhdr] at this
  have hwat_s : DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
    have h1 := Proofs.Dense.denseWatchLargeOk_congr hinv.watch_ok rfl rfl rfl rfl
      (hin .arena (by decide)) (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
    rwa [← hhdr] at h1
  refine ⟨hlen, Proof.Dense.Shim.coreWitnessInv_to_legacy hlen hcl_s hfd_ok hcore_vs hwat_s,
    ⟨fun v hv => by rw [hmrk]; exact hinv.marks_clear.1 v (hmv_eq.symm ▸ hv),
     fun l hl => by rw [hlm]; exact hinv.marks_clear.2 l (hmv_eq.symm ▸ hl)⟩,
    Proof.Dense.Shim.arenaVarsNodup_to_legacy (by rw [← hal_eq, har]; exact hinv.arena_nodup),
    ⟨Proof.Dense.Shim.lastLearnedWf_to_legacy
        (by rw [← hal_eq, har, hll]; exact hinv.last_learned),
     by rw [hext, ← hec_eq]; exact hinv.extend_len_le⟩,
    hdm⟩

public theorem parseSparseInv_of_legacy {c : FullCfg} {F_abs : CNF Nat}
    {s : FullState} {h : FullHdr} {vs : ArrVals}
    (hhdr : toFullHdr c s = h) (hcl0 : s.core.cur_level = 0)
    (hinv : FullSparseInv c F_abs s)
    (hin : ∀ a ∈ parseClauseArrs, (toArrVals s) a = vs a) :
    ParseSparseInv F_abs h vs := by
  rcases hinv with ⟨⟨hlen, F_cur, hw⟩, hmc, hnd, hext, hdm⟩
  exact ⟨F_cur, parseSparseInvW_of_legacy hhdr hcl0 ⟨hlen, hw, hmc, hnd, hext, hdm⟩ hin⟩

public theorem parseSparseInv_to_legacy {c : FullCfg} {F_abs : CNF Nat}
    {s : FullState} {h : FullHdr} {vs : ArrVals}
    (hhdr : toFullHdr c s = h) (hlen : s.LengthsOk c)
    (hcl : s.core.cur_level = h.cur_level.toNat)
    (hext : s.scratch.extend_len = h.extend_len.toNat)
    (hinv : ParseSparseInv F_abs h vs)
    (hin : ∀ a ∈ parseClauseArrs, (toArrVals s) a = vs a) :
    FullSparseInv c F_abs s := by
  rcases hinv with ⟨F_cur, hw⟩
  have h1 := parseSparseInvW_to_legacy hhdr hlen hcl hext hw hin
  exact ⟨⟨h1.1, F_cur, h1.2.1⟩, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩

/-! ## 4. `ParseExtra` Reconstruct & Header Projection Helpers -/

public theorem bv64_ofNat_toNat_of_lt {n : Nat} (hlt : n < 2 * dimacsBound) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by unfold dimacsBound at hlt; omega)

private theorem parseExtra_cfg {c : FullCfg} {as : List ArrayFieldTag} {hp : BitVec 64}
    {h : FullHdr} {P R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((P ⋆ parseExtra c as hp h) ⋆ R) m) :
    ∃ s_ex : FullState, (toFullHdr c s_ex).CfgEq h := by
  have hm1 : (parseExtra c as hp h ⋆ (P ⋆ R)) m := sep_cast hm (by ac_rfl)
  obtain ⟨_, _, _, _, ⟨s_ex, _, hcfg, _⟩, _⟩ := sep_iff.mp hm1
  exact ⟨s_ex, hcfg⟩

public theorem reconstruct_parseMem_dense {c : FullCfg} {hp : BitVec 64} {h : FullHdr}
    {as : List ArrayFieldTag} (hnd : as.Nodup) (hna : ArrayFieldTag.min_stk ∉ as)
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hl : ArrLensOk h as vs) (hd : DenseHdrBounds h) (htl : h.tmp_len.toNat ≤ h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h as vs ⋆ parseExtra c as hp h ⋆ R) m) :
    ∃ s_ex : FullState,
      let s_z := zeroParseScalars s_ex
      let s' := (withArrVals s_z (mergeArrVals as vs (toArrVals s_ex))).withHdr h
      hp = c.hdr ∧ (toFullHdr c s_ex).CfgEq h ∧ s_ex.LengthsOk c ∧
      toFullHdr c s' = h ∧ s'.LengthsOk c ∧
      s'.core.cur_level = h.cur_level.toNat ∧ s'.scratch.extend_len = h.extend_len.toNat ∧
      (∀ a ∈ as, (toArrVals s') a = vs a) ∧
      (∀ a ∉ as, (toArrVals s') a = (toArrVals s_ex) a) ∧
      (FullMem c s' ⋆ R) m := by
  have hm1 : (((Eq (h.At hp) ⋆ ArrSet h as vs) ⋆ parseExtra c as hp h) ⋆ R) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨s_ex, hcfg⟩ := parseExtra_cfg hm1
  obtain ⟨hcv, hal, hwl, hte, hpr, htl'⟩ := reconstruct_bounds_of_dense hcfg hd htl
  exact reconstruct_parseMem hnd hna hl hcv hal hwl hte hpr htl' hm

public theorem reconstruct_parseM6_dense {c : FullCfg} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {as : List ArrayFieldTag}
    (hnd : as.Nodup) (hna : ArrayFieldTag.min_stk ∉ as)
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hl : ArrLensOk h as vs) (hd : DenseHdrBounds h) (htl : h.tmp_len.toNat ≤ h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h as vs ⋆
      parseExtra c as hp h ⋆ R) m) :
    ∃ s_ex : FullState,
      let s_z := zeroParseScalars s_ex
      let s' := (withArrVals s_z (mergeArrVals as vs (toArrVals s_ex))).withHdr h
      hp = c.hdr ∧ (toFullHdr c s_ex).CfgEq h ∧ s_ex.LengthsOk c ∧
      toFullHdr c s' = h ∧ s'.LengthsOk c ∧
      s'.core.cur_level = h.cur_level.toNat ∧ s'.scratch.extend_len = h.extend_len.toNat ∧
      (∀ a ∈ as, (toArrVals s') a = vs a) ∧
      (∀ a ∉ as, (toArrVals s') a = (toArrVals s_ex) a) ∧
      (FullM6HdrMem c ext s' ⋆ R) m := by
  have hm1 : (((Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h as vs) ⋆
      parseExtra c as hp h) ⋆ R) m := sep_cast hm (by ac_rfl)
  obtain ⟨s_ex, hcfg⟩ := parseExtra_cfg hm1
  obtain ⟨hcv, hal, hwl, hte, hpr, htl'⟩ := reconstruct_bounds_of_dense hcfg hd htl
  exact reconstruct_parseM6 hnd hna hl hcv hal hwl hte hpr htl' hm

public theorem open_parseMem_with_ex {c : FullCfg} {as : List ArrayFieldTag}
    (hnd : as.Nodup) {s_ex s' : FullState} {h' : FullHdr} {vs' : ArrVals}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hlen_ex : s_ex.LengthsOk c)
    (hcfg : (toFullHdr c s_ex).CfgEq h') (hmcl : h'.min_clr_len.toNat ≤ c.max_vars)
    (hhdr' : toFullHdr c s' = h')
    (hin' : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout' : ∀ a ∉ as, (toArrVals s') a = (toArrVals s_ex) a)
    (hm' : (FullMem c s' ⋆ R) m') :
    (Eq (h'.At c.hdr) ⋆ ArrSet h' as vs' ⋆ parseExtra c as c.hdr h' ⋆ R) m' := by
  rw [fullMem_carve_arrSet c s' as hnd, hhdr'] at hm'
  have ha1 : ArrSet h' as (toArrVals s') = ArrSet h' as vs' := ArrSet.congr_vals hin'
  have ha2 : ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') =
      ArrSet (toFullHdr c s_ex) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s_ex) := by
    rw [ArrSet.congr_hdr hcfg.symm]
    exact ArrSet.congr_vals fun a ha => hout' a (by
      simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  rw [ha1, ha2] at hm'
  have hm1 : ((Eq (h'.At c.hdr) ⋆ ArrSet h' as vs') ⋆
      (ArrSet (toFullHdr c s_ex) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s_ex) ⋆ c.pad) ⋆
      R) m' := sep_cast hm' (by ac_rfl)
  have hm2 : ((Eq (h'.At c.hdr) ⋆ ArrSet h' as vs') ⋆ parseExtra c as c.hdr h' ⋆ R) m' :=
    sep_mono_mid (fun _ hx => ⟨s_ex, rfl, hcfg, hlen_ex, hmcl, hx⟩) hm1
  exact sep_cast hm2 (by ac_rfl)

public theorem toFullHdr_assignAtLevel_full {c : FullCfg} (s0 : FullState) {h : FullHdr}
    (hhdr : toFullHdr c s0 = h) (unass' : BitVec 64) (alvl : BitVec 32)
    (vals' : List (BitVec 8)) (flags' lvl' rsns' trl' tp' : List (BitVec 32))
    (ph' : List (BitVec 8)) (te_bv : BitVec 64)
    (hte_eq : BitVec.ofNat 64 (s0.core.trail_end + 1) = te_bv) :
    toFullHdr c
      { core :=
          { s0.core with
            unassigned := unass'
            unflushed := if alvl = 0#32 then s0.core.unflushed + 1#64 else s0.core.unflushed
            trail_end := s0.core.trail_end + 1
            vals := vals', flags := flags', lvl := lvl', rsns := rsns', trl := trl'
            trail_pos := tp' }
        scratch := { s0.scratch with phases := ph' } } =
      ((h.set_trail_end te_bv).set_unassigned unass').set_unflushed
        (if alvl = 0#32 then h.unflushed + 1#64 else h.unflushed) := by
  subst hhdr; cases s0
  simp only [toFullHdr, FullHdr.set_trail_end, FullHdr.set_unassigned, FullHdr.set_unflushed,
    hte_eq]
  try (by_cases h0 : alvl = 0#32 <;> simp [h0])

public theorem toFullHdr_newClause2 {c : FullCfg} (s0 : FullState) {h : FullHdr}
    (hhdr : toFullHdr c s0 = h) (wlen' : Nat) (wusable' nb' : BitVec 64)
    (flags' wvec' wstk' wsort' : List (BitVec 32)) :
    toFullHdr c
      { core :=
          { s0.core with
            wlen := wlen', wusable := wusable', num_binary := nb'
            flags := flags', wvec := wvec', wstk := wstk' }
        scratch := { s0.scratch with wsort := wsort' } } =
      ((h.set_wlen (BitVec.ofNat 64 wlen')).set_wusable wusable').set_num_binary nb' := by
  subst hhdr; cases s0; rfl

public theorem toFullHdr_newClauseN {c : FullCfg} (s0 : FullState) {h : FullHdr}
    (hhdr : toFullHdr c s0 = h) (alen' wlen' : Nat) (wusable' fred' ni' nr' : BitVec 64)
    (arena' wvec' wstk' wsort' : List (BitVec 32)) :
    toFullHdr c
      { core :=
          { s0.core with
            arena_len := alen', wlen := wlen', wusable := wusable'
            first_reducible := fred', num_irred := ni', num_redundant := nr'
            arena := arena', wvec := wvec', wstk := wstk' }
        scratch := { s0.scratch with wsort := wsort' } } =
      (((((h.set_arena_len (BitVec.ofNat 64 alen')).set_wlen (BitVec.ofNat 64 wlen')).set_wusable
        wusable').set_first_reducible fred').set_num_irred ni').set_num_redundant nr' := by
  subst hhdr; cases s0; rfl

public theorem toFullHdr_propSearch {c : FullCfg} (s0 : FullState) {h : FullHdr}
    (hhdr : toFullHdr c s0 = h) (unass' unfl' : BitVec 64) (wlen' : Nat)
    (wu' fuel' ctype' cref' c0' c1' oom' : BitVec 64) (te' prop' : Nat)
    (vals' : List (BitVec 8)) (flags' lvl' rsns' trl' tp' wvec' arena' wstk' : List (BitVec 32))
    (sc' : FullScratch)
    (hsc : sc' = { s0.scratch with
      search_ticks := sc'.search_ticks, phases := sc'.phases,
      wsort := sc'.wsort, delayed := sc'.delayed }) :
    toFullHdr c
      { core :=
          { s0.core with
            unassigned := unass', unflushed := unfl', wlen := wlen', wusable := wu'
            fuel := fuel', confl_type := ctype', confl_ref := cref', confl_lit0 := c0'
            confl_lit1 := c1', oom := oom', trail_end := te', propagated := prop'
            vals := vals', flags := flags', lvl := lvl', rsns := rsns', trl := trl'
            trail_pos := tp', wvec := wvec', arena := arena', wstk := wstk' }
        scratch := sc' } =
      propSearchHdr h unass' unfl' (BitVec.ofNat 64 wlen') wu' fuel' ctype' cref' c0' c1' oom'
        (BitVec.ofNat 64 te') (BitVec.ofNat 64 prop') sc'.search_ticks := by
  subst hhdr; rw [hsc]; cases s0; rfl

public theorem toFullHdr_defrag {c : FullCfg} (s0 : FullState) {h : FullHdr}
    (hhdr : toFullHdr c s0 = h) (wlen' : Nat) (wvec' wstk' wsort' : List (BitVec 32)) :
    toFullHdr c
      { core := { s0.core with wlen := wlen', wusable := 0#64, wvec := wvec', wstk := wstk' }
        scratch := { s0.scratch with wsort := wsort' } } =
      (h.set_wlen (BitVec.ofNat 64 wlen')).set_wusable 0#64 := by
  subst hhdr; cases s0; rfl

public theorem toFullHdr_activate_core {c : FullCfg} (s0 : FullState) {h : FullHdr}
    (hhdr : toFullHdr c s0 = h) (unass' : BitVec 64) (flags' : List (BitVec 32))
    (sc' : FullScratch) (hcl : sc'.extend_len = s0.scratch.extend_len) :
    let s' : FullState :=
      { core := { s0.core with unassigned := unass', flags := flags' }, scratch := sc' }
    let h' := toFullHdr c s'
    h.CfgEq h' ∧ ParseClauseBodyHdrPres h h' ∧ h'.d = h.d ∧
    h'.cur_vars = h.cur_vars ∧ h'.arena_len = h.arena_len ∧ h'.wlen = h.wlen ∧
    h'.trail_end = h.trail_end ∧ h'.extend_len = h.extend_len := by
  subst hhdr; cases s0 with | mk core0 scr0 =>
  intro s' h'
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, ?_⟩
  change BitVec.ofNat 64 sc'.extend_len = BitVec.ofNat 64 scr0.extend_len
  rw [hcl]

public theorem toFullHdr_tumbleFinish {c : FullCfg} (s0 : FullState) {h : FullHdr}
    (hhdr : toFullHdr c s0 = h) (fdec' ext' : List (BitVec 32)) (elen' : Nat) :
    toFullHdr c
      { core := { s0.core with frame_dec := fdec' }
        scratch := { s0.scratch with extend_stk := ext', extend_len := elen' } } =
      h.set_extend_len (BitVec.ofNat 64 elen') := by
  subst hhdr; cases s0; rfl

public theorem toFullHdr_activate_state (c : FullCfg) (s : FullState)
    (unass' ql' qf' qcs' qsi' qss' hl' : BitVec 64)
    (flags' heap' pos' qp' qn' qs' gu' : List (BitVec 32)) (sc' : List (BitVec 64)) :
    toFullHdr c
      { core := { s.core with flags := flags', unassigned := unass' }
        scratch :=
          { s.scratch with
            heap := heap', pos := pos', q_prev := qp', q_next := qn',
            q_stamp := qs', score := sc', glue_used := gu',
            heap_len := hl'.toNat, q_last := ql', q_first := qf',
            q_cur_stamp := qcs', q_search_idx := qsi', q_search_stamp := qss' } } =
      activateHdr (toFullHdr c s) unass' ql' qf' qcs' qsi' qss' hl' := by
  cases s with | mk core0 scr0 =>
  simp only [toFullHdr, activateHdr, FullHdr.set_unassigned, FullHdr.set_q_last,
    FullHdr.set_q_first, FullHdr.set_q_cur_stamp, FullHdr.set_q_search_idx,
    FullHdr.set_q_search_stamp, FullHdr.set_heap_len, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end LeanQbe.T.Examples.Kissat.Proof.Parse.Shim
