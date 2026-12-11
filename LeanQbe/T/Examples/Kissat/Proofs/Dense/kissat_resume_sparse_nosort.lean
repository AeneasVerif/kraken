/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_resume_sparse_nosort
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_resume_sparse_nosort`
(`Proofs.Dense.kissat_resume_sparse_nosort`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Src.Dense

private theorem watchPushArrs_sub_resume :
    Watch.watchPushArrs ⊆ resumeSparseArrs := by decide

private theorem watchLargeArrs_sub_resume :
    watchLargeArrs ⊆ resumeSparseArrs := by decide

private theorem flushTrailArrs_sub_resume :
    flushTrailArrs ⊆ resumeSparseArrs := by decide

private theorem cnfOfClauses_empty_unsat : (cnfOfClauses ([[]] : List (List Nat))).Unsat :=
  unsat_of_entails_nil (entails_mem_cnfOfClauses (by simp))

private theorem cnfOfClauses_empty_entails (c : CNF.Clause Nat) :
    (cnfOfClauses ([[]] : List (List Nat))).EntailsClause c :=
  CNF.entails_clause_def.mpr fun τ hev =>
    absurd hev (by rw [CNF.Sat, cnfOfClauses_empty_unsat τ]; decide)

private theorem watchSliceOk_empty_cnf {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {l p n : Nat}
    (hw : WatchSliceOk F_cur cv al ar wstk l p n) :
    WatchSliceOk [[]] cv al ar wstk l p n := by
  induction hw with
  | empty => exact .empty
  | bin h0 hb hn hl _ _ ih => exact .bin h0 hb hn hl (cnfOfClauses_empty_entails _) ih
  | large h0 h1 hf hc hr _ ih => exact .large h0 h1 hf hc hr ih

private theorem level0WitnessInv_unsat_set_inc {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hw : Level0WitnessInv F0 F_cur h vs) (hdm : h.dense_mode = 0#64) (hunsat : F0.Unsat) :
    Level0WitnessInv F0 [[]] (h.set_inconsistent 1#64) vs := by
  have hwS : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hm := hw.watches; unfold ModeWatchesInv at hm; simpa [hdm] using hm
  have hwS' : WatchesInv [[]] h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk :=
    ⟨hwS.layout, fun l hl => watchSliceOk_empty_cnf (hwS.slices l hl)⟩
  have hmw' : ModeWatchesInv [[]] h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      0#64 vs.arena vs.watch_vec vs.watch_stk := by
    unfold ModeWatchesInv; simp [hwS']
  refine
    { cur_level_zero := hw.cur_level_zero
      ext_sound := ⟨(fun c hc l hl => by
        simp only [List.mem_singleton] at hc; subst hc; cases hl), fun _ => hunsat⟩
      inconsistent_sound := fun _ => cnfOfClauses_empty_unsat
      arena := { hw.arena with entails := fun _ _ _ => cnfOfClauses_empty_entails _ }
      watches := by change ModeWatchesInv [[]] _ _ _ h.dense_mode _ _ _; rw [hdm]; exact hmw'
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_lvl_zero := hw.vals_lvl_zero
      vals_level0_sound := fun _ _ _ => cnfOfClauses_empty_entails _
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := hw.vals_level0_rsn_none
      srch_ok := hw.srch_ok }

private theorem binOnlyWatchSliceOk_bin {F_cur : List (List Nat)} {cv : Nat}
    {wstk : List (BitVec 32)} {lit p rem : Nat}
    (hb : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    ∀ j < rem, (wstk[p + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := by
  induction hb with
  | empty => intro j hj; omega
  | bin hw0 hbi _ _ _ _ ih =>
    intro j hj
    cases j with
    | zero => simpa [hw0] using hbi
    | succ j' =>
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using ih j' (Nat.lt_of_succ_lt_succ hj)

private theorem binOnlyWatchSliceOk_to_watchSliceOk {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hb : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    WatchSliceOk F_cur cv al ar wstk lit p rem := by
  induction hb with
  | empty => exact .empty
  | bin h0 hb hn hl he _ ih => exact .bin h0 hb hn hl he ih

public theorem binOnlyWatchesInv_to_watchesInv {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)} (hb : BinOnlyWatchesInv F_cur cv wl wvec wstk) :
    WatchesInv F_cur cv al wl ar wvec wstk :=
  ⟨hb.layout, fun l hl => binOnlyWatchSliceOk_to_watchSliceOk (hb.slices l hl)⟩

public theorem binOnlyWatchesInv_large_nil {F_cur : List (List Nat)} {cv wl : Nat}
    {wvec wstk : List (BitVec 32)} (hb : BinOnlyWatchesInv F_cur cv wl wvec wstk) :
    ∀ l < 2 * cv,
      Spec.Arena.arenaWatchLargePairs wstk (watchOff wvec l) (watchSize wvec l) = [] :=
  fun l hl => arenaWatchLargePairs_eq_nil_of_bin (binOnlyWatchSliceOk_bin (hb.slices l hl))

public theorem rsn_m6_trans {ext0 ext1 ext2 : List (BitVec 64)}
    (h01 : M6ExtW2aRel ext0 ext1) (h12 : M6ExtW2aRel ext1 ext2) :
    M6ExtW2aRel ext0 ext2 := fun hinit =>
  let ⟨hi1, hp1⟩ := h01 hinit
  let ⟨hi2, hp2⟩ := h12 hi1
  ⟨hi2, fun k hk1 hk8 => (hp2 k hk1 hk8).trans (hp1 k hk1 hk8)⟩

public theorem rsn_m6_refl (ext : List (BitVec 64)) : M6ExtW2aRel ext ext :=
  fun hi => ⟨hi, fun _ _ _ => rfl⟩

public theorem rsn_ret20
    {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h hX : FullHdr} {ext extX : List (BitVec 64)} {vs vsX : ArrVals}
    {R : Mem 64 → Prop} {mX : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop}
    (hHFr : HdrFrameOps HFr)
    (hF : ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h')
    (hm6g : M6Geom hp extX) (hm6r : ExtRel ext extX)
    (hfr : HFr h hX) (hb : DenseHdrBounds hX) (hlen : ArrLensOk hX resumeSparseArrs vsX)
    (hw : Level0WitnessInv F0 F_cur hX vsX)
    (hnd : ArenaVarsNodup hX.arena_len.toNat vsX.arena)
    (hll : LastLearnedWf hX.arena_len.toNat vsX.arena vsX.last_learned)
    (hfrok : FirstReducibleOk hX.arena_len.toNat hX.first_reducible vsX.arena)
    (hdm : hX.dense_mode = 0#64)
    (hfl : hX.fuel.toNat ≤ h.fuel.toNat) (hunsat : F0.Unsat)
    (hgu : vsX.glue_used[23]? = vs.glue_used[23]?)
    (hm : (Eq ((hX.set_inconsistent 1#64).At hp) ⋆ array64 (hp - 2304#64) extX ⋆
      ArrSet hX resumeSparseArrs vsX ⋆ F hp hX ⋆ R) mX)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → ExtRel ext ext' → HFr h h' → DenseHdrBounds h' →
      ArrLensOk h' resumeSparseArrs vs' → (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
      (r ≠ 20#64 → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      h'.dense_mode = 0#64 →
      h'.fuel.toNat ≤ h.fuel.toNat → (r = 0#64 ∨ r = 1#64 ∨ r = 20#64) →
      (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs.glue_used[23]? →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' resumeSparseArrs vs' ⋆
        F hp h' ⋆ R) m' → Q (r, ()) m') :
    Q (20#64, ()) mX := by
  let hI := hX.set_inconsistent 1#64
  refine hQ 20#64 hI extX vsX mX hm6g hm6r
    (hHFr.trans hfr (hHFr.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) { hb with }
    (fun a ha => by rw [expectedArrLen_congr_hdr (h := hX) (h' := hI) rfl]; exact hlen a ha)
    ⟨[[]], level0WitnessInv_unsat_set_inc hw hdm hunsat⟩
    (fun hne => absurd rfl hne) hnd hll hfrok hdm hfl
    (Or.inr (Or.inr rfl)) (fun _ => hunsat) hgu ?_
  rw [← ArrSet.congr_hdr (h := hX) (h' := hI) rfl,
    ← hF hp hX hI ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
  exact hm

public theorem rsn_flush_large_call
    {Γ : Env} {F_cur : List (List Nat)} {vs : ArrVals} {h : FullHdr}
    {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i64]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hFlushConn : Γ.Has "kissat_flush_large_connected" flushLargeConnectedSpec)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h resumeSparseArrs vs)
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena vs.watch_vec vs.watch_stk)
    (hm : (Eq (h.At hp) ⋆ ArrSet h resumeSparseArrs vs ⋆ R) m)
    (hK : ∀ (wvec' wstk' wsort' : List (BitVec 32)) (wlen' wu' : BitVec 64) (m' : Mem 64),
      DenseHdrBounds ((h.set_wlen wlen').set_wusable wu') →
      ArrLensOk ((h.set_wlen wlen').set_wusable wu') resumeSparseArrs
        (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') →
      BinOnlyWatchesInv F_cur ((h.set_wlen wlen').set_wusable wu').cur_vars.toNat
        ((h.set_wlen wlen').set_wusable wu').wlen.toNat wvec' wstk' →
      (Eq (((h.set_wlen wlen').set_wusable wu').At hp) ⋆
        ArrSet ((h.set_wlen wlen').set_wusable wu') resumeSparseArrs
          (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "kissat_flush_large_connected"
      (Arg.var hp, ()) k) m := by
  have hfilt : resumeSparseArrs.filter (· ∉ Watch.watchPushArrs) =
      [.values, .flags, .level, .reason, .trail, .trail_pos, .arena, .phases,
       .q_prev, .q_next, .q_stamp, .heap, .pos, .score, .frame_trail, .phases_target,
       .phases_best, .last_learned, .delayed, .scratch_buf, .glue_used] := by decide
  rw [ArrSet.carve (h := h) (as := resumeSparseArrs) (vs := vs)
    Watch.watchPushArrs watchPushArrs_sub_resume resumeSparseArrs_nodup (by decide), hfilt] at hm
  refine wp_call_of_spec _ _ (hFlushConn (hp, ()) m _ X ?_)
  dsimp only [flushLargeConnectedSpec, vals, Arg.val]
  refine ⟨h, F_cur, h.arena_len.toNat, vs.arena, vs,
    ArrSet h (resumeSparseArrs.filter (· ∉ Watch.watchPushArrs)) vs ⋆ R,
    ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩,
    arrLensOk_mono watchPushArrs_sub_resume hlen, hmw, ?_, ?_⟩
  · rw [hfilt]; exact sep_cast hm (by ac_rfl)
  · intro wvec' wstk' wsort' wlen' wu' m' hwb' hwp' hbin' hm'
    let h' := (h.set_wlen wlen').set_wusable wu'
    let vs' := ((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
    have hwp_eq : ArrSet h' Watch.watchPushArrs vs' =
        ArrSet h' Watch.watchPushArrs
          (((vs.set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') := rfl
    have hrest_eq : ArrSet h' (resumeSparseArrs.filter (· ∉ Watch.watchPushArrs)) vs' =
        ArrSet h (resumeSparseArrs.filter (· ∉ Watch.watchPushArrs)) vs := by
      rw [ArrSet.congr_hdr (h := h') (h' := h) rfl]
      exact ArrSet.congr_vals fun a ha => by
        have hnot : a ∉ Watch.watchPushArrs := by simpa using (List.mem_filter.mp ha).2
        cases a <;> first | rfl | exact absurd (by decide) hnot
    have hb' : DenseHdrBounds h' :=
      ⟨hwb'.max_vars_lt, hb.arena_cap_lt, hwb'.wcap_lt, hwb'.cur_vars_le,
       hb.arena_len_le, hwb'.wlen_le, hb.trail_end_le, hb.propagated_le⟩
    have hlen' : ArrLensOk h' resumeSparseArrs vs' := fun a ha => by
      by_cases hw : a ∈ Watch.watchPushArrs
      · exact hwp' a hw
      · have he : vs' a = vs a := by cases a <;> first | rfl | exact absurd (by decide) hw
        rw [he, expectedArrLen_congr_hdr (h := h) (h' := h') rfl]; exact hlen a ha
    refine hK wvec' wstk' wsort' wlen' wu' m' hb' hlen' hbin' ?_
    rw [ArrSet.carve (h := h') (as := resumeSparseArrs) (vs := vs')
      Watch.watchPushArrs watchPushArrs_sub_resume resumeSparseArrs_nodup (by decide),
      hwp_eq, hrest_eq, hfilt]
    exact sep_cast hm' (by ac_rfl)

public theorem rsn_watch_large_call
    {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {h : FullHdr}
    {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i64]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hWatchLarge : Γ.Has "kissat_watch_large_clauses" watchLargeClausesSpec)
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h resumeSparseArrs vs)
    (hw : Level0WitnessInv F0 F_cur h vs)
    (hbin : BinOnlyWatchesInv F_cur h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hll : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned)
    (hfrok : FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena)
    (hdm : h.dense_mode = 0#64)
    (hm : (Eq (h.At hp) ⋆ ArrSet h resumeSparseArrs vs ⋆ R) m)
    (hK : ∀ (oom' wlen' wu' : BitVec 64)
      (ar' wvec' wstk' wsort' : List (BitVec 32)) (m' : Mem 64),
      DenseHdrBounds (((h.set_oom oom').set_wlen wlen').set_wusable wu') →
      ArrLensOk (((h.set_oom oom').set_wlen wlen').set_wusable wu') resumeSparseArrs
        { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' } →
      Level0WitnessInv F0 F_cur (((h.set_oom oom').set_wlen wlen').set_wusable wu')
        { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' } →
      DenseWatchLargeOk (((h.set_oom oom').set_wlen wlen').set_wusable wu')
        { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' } →
      ArenaVarsNodup (((h.set_oom oom').set_wlen wlen').set_wusable wu').arena_len.toNat ar' →
      LastLearnedWf (((h.set_oom oom').set_wlen wlen').set_wusable wu').arena_len.toNat ar'
        vs.last_learned →
      FirstReducibleOk (((h.set_oom oom').set_wlen wlen').set_wusable wu').arena_len.toNat
        (((h.set_oom oom').set_wlen wlen').set_wusable wu').first_reducible ar' →
      (vs.glue_used[23]? = vs.glue_used[23]?) →
      (vs.frame_trail = vs.frame_trail) →
      (Eq ((((h.set_oom oom').set_wlen wlen').set_wusable wu').At hp) ⋆
        ArrSet (((h.set_oom oom').set_wlen wlen').set_wusable wu') resumeSparseArrs
          { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' } ⋆
          R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "kissat_watch_large_clauses"
      (Arg.var hp, ()) k) m := by
  have hfilt : resumeSparseArrs.filter (· ∉ watchLargeArrs) =
      [.flags, .reason, .trail, .trail_pos, .phases, .q_prev, .q_next, .q_stamp,
       .heap, .pos, .score, .frame_trail, .phases_target, .phases_best,
       .last_learned, .delayed, .scratch_buf, .glue_used] := by decide
  have hwl_in : ArrSet h watchLargeArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
       array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
       array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.wsort vs.wsort) := by
    simp only [watchLargeArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
  rw [ArrSet.carve (h := h) (as := resumeSparseArrs) (vs := vs)
    watchLargeArrs watchLargeArrs_sub_resume resumeSparseArrs_nodup (by decide),
    hwl_in, hfilt] at hm
  refine wp_call_of_spec _ _ (hWatchLarge (hp, ()) m _ X ?_)
  dsimp only [watchLargeClausesSpec, vals, Arg.val]
  refine ⟨h, F_cur, vs.arena, vs.values, vs.level, vs.watch_vec, vs.watch_stk, vs.wsort,
    ArrSet h (resumeSparseArrs.filter (· ∉ watchLargeArrs)) vs ⋆ R,
    ⟨hb.max_vars_lt, hb.arena_cap_lt, hb.wcap_lt, hb.cur_vars_le, hb.arena_len_le, hb.wlen_le,
     hlen .arena (by decide), hlen .values (by decide), hlen .level (by decide),
     hlen .watch_vec (by decide), hlen .watch_stk (by decide), hlen .wsort (by decide), hdm⟩,
    hw.arena, hnd, hw.srch_ok, binOnlyWatchesInv_to_watchesInv hbin,
    binOnlyWatchesInv_large_nil hbin, ?_, ?_⟩
  · rw [hfilt]; exact sep_cast hm (by ac_rfl)
  · intro oom' wlen' wu' ar' wvec' wstk' wsort' m' hwl' har' hsrch' hw' hpairs' hperm' hm'
    let h' := ((h.set_oom oom').set_wlen wlen').set_wusable wu'
    let vs' : ArrVals :=
      { vs with arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
    have hb' : DenseHdrBounds h' :=
      ⟨hwl'.max_vars_lt, hwl'.arena_cap_lt, hwl'.wcap_lt, hwl'.cur_vars_le,
       hwl'.arena_len_le, hwl'.wlen_le, hb.trail_end_le, hb.propagated_le⟩
    have hlen' : ArrLensOk h' resumeSparseArrs vs' := fun a ha => by
      cases a with
      | arena => exact hwl'.ar_len
      | values => exact hwl'.vals_len
      | level => exact hwl'.lvl_len
      | watch_vec => exact hwl'.wvec_len
      | watch_stk => exact hwl'.wstk_len
      | wsort => exact hwl'.wsort_len
      | _ =>
        have hcongr := expectedArrLen_congr_hdr (h := h) (h' := h') rfl
        rw [hcongr]
        exact hlen _ ha
    have hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
        h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
      unfold ModeWatchesInv; simp only [show h'.dense_mode = 0#64 from hdm, ↓reduceIte]; exact hw'
    have hw_out : Level0WitnessInv F0 F_cur h' vs' :=
      { hw with arena := har', watches := hmw', srch_ok := hsrch' }
    have hwat' : DenseWatchLargeOk h' vs' := fun _ => hpairs' hdm
    have hnd' : ArenaVarsNodup h'.arena_len.toNat vs'.arena := arenaPermEq_pres_nodup hperm' hnd
    have hll' : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned :=
      arenaPermEq_pres_lastLearned hperm' hll
    have hfrok' : FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena :=
      arenaPermEq_pres_firstReducible hperm' hfrok
    have hrest_eq : ArrSet h' (resumeSparseArrs.filter (· ∉ watchLargeArrs)) vs' =
        ArrSet h (resumeSparseArrs.filter (· ∉ watchLargeArrs)) vs := by
      rw [ArrSet.congr_hdr (h := h') (h' := h) rfl]
      exact ArrSet.congr_vals fun a ha => by
        have hnot : a ∉ watchLargeArrs := by simpa using (List.mem_filter.mp ha).2
        cases a <;> first | rfl | exact absurd (by decide) hnot
    have hwl_eq : ArrSet h' watchLargeArrs vs' =
        (array (t := i32) h.arena ar' ⋆ array (t := i8) h.values vs.values ⋆
         array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvec' ⋆
         array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort') := by
      simp only [watchLargeArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]; rfl
    refine hK oom' wlen' wu' ar' wvec' wstk' wsort' m' hb' hlen' hw_out hwat' hnd' hll' hfrok'
      rfl rfl ?_
    rw [ArrSet.carve (h := h') (as := resumeSparseArrs) (vs := vs')
      watchLargeArrs watchLargeArrs_sub_resume resumeSparseArrs_nodup (by decide),
      hwl_eq, hrest_eq, hfilt]
    exact sep_cast hm' (by ac_rfl)

public theorem rsn_flush_trail_call
    {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs : ArrVals} {h : FullHdr}
    {hp : BitVec 64} {ext : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hFlush : Γ.Has "kissat_flush_trail" PropSearch.flushTrailSpec)
    (hm6g : M6Geom hp ext) (hb : DenseHdrBounds h) (hm6c : DenseM6CapBounds h)
    (hlen : ArrLensOk h resumeSparseArrs vs) (hw : Level0WitnessInv F0 F_cur h vs)
    (hwat : DenseWatchLargeOk h vs) (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hll : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned)
    (hfrok : FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena)
    (hdm : h.dense_mode = 0#64)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h resumeSparseArrs vs ⋆ R) m)
    (hK : ∀ (fr : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64))
      (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → M6ExtW2aRel ext ext' → DenseHdrFrame h h' → DenseHdrBounds h' →
      ArrLensOk h' resumeSparseArrs vs' →
      (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') → DenseWatchLargeOk h' vs' →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      h'.dense_mode = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
      (fr = 0#64 ∨ fr = 1#64 ∨ fr = 20#64) → (fr = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs.glue_used[23]? →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' resumeSparseArrs vs' ⋆ R) m' →
      wp Γ Q X (k (fr, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64]) "kissat_flush_trail"
      (Arg.var hp, ()) k) m := by
  have hfilt : resumeSparseArrs.filter (· ∉ flushTrailArrs) =
      [.last_learned, .scratch_buf] := by decide
  rw [ArrSet.carve (h := h) (as := resumeSparseArrs) (vs := vs)
    flushTrailArrs flushTrailArrs_sub_resume resumeSparseArrs_nodup (by decide), hfilt] at hm
  refine wp_call_of_spec _ _ (hFlush (hp, ()) m _ X ?_)
  dsimp only [PropSearch.flushTrailSpec, vals, Arg.val]
  refine ⟨F0, F_cur, h, ext, vs, ArrSet h (resumeSparseArrs.filter (· ∉ flushTrailArrs)) vs ⋆ R,
    hm6g, PropSearchHdrBounds.ofDenseCaps hb hm6c, arrLensOk_mono flushTrailArrs_sub_resume hlen,
    hw.toCore0, fun _ => hwat, hnd, hdm, ?_, ?_⟩
  · unfold FlushTrailM6Mem; rw [hfilt]; exact sep_cast hm (by ac_rfl)
  · intro fr h' ext' vs' m' hm6g' hm6s' hfp' hb' hlen' hun' hgu' hcw_ex _ _ hwat' hnd' hperm'
      hfr_cases _ hfl' _ _ _ h20 h0 h1 hm'
    let vs'' : ArrVals :=
      { vs' with last_learned := vs.last_learned, scratch_buf := vs.scratch_buf }
    have hft_eq : ArrSet h' flushTrailArrs vs'' = ArrSet h' flushTrailArrs vs' :=
      ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
    have hrest_eq : ArrSet h' (resumeSparseArrs.filter (· ∉ flushTrailArrs)) vs'' =
        ArrSet h (resumeSparseArrs.filter (· ∉ flushTrailArrs)) vs := by
      rw [ArrSet.congr_hdr hfp'.cfg.symm]
      exact ArrSet.congr_vals fun a ha => by
        have ha' : a ∈ resumeSparseArrs := (List.mem_filter.mp ha).1
        have hnot : a ∉ flushTrailArrs := by simpa using (List.mem_filter.mp ha).2
        cases a <;> first | rfl | exact absurd (by decide) hnot | exact absurd ha' (by decide)
    have hlen'' : ArrLensOk h' resumeSparseArrs vs'' := fun a ha => by
      by_cases hf : a ∈ flushTrailArrs
      · have he : vs'' a = vs' a := by cases a <;> first | rfl | exact absurd hf (by decide)
        rw [he]; exact hlen' a hf
      · have he : vs'' a = vs a := by
          cases a <;> first | rfl | exact absurd (by decide) hf | exact absurd ha (by decide)
        rw [he, expectedArrLen_congr_hdr hfp'.cfg]; exact hlen a ha
    have hll' : LastLearnedWf h'.arena_len.toNat vs''.arena vs''.last_learned := by
      change LastLearnedWf h'.arena_len.toNat vs'.arena vs.last_learned
      rw [hfp'.arena_len]; exact arenaPermEq_pres_lastLearned hperm' hll
    have hfrok' : FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs''.arena := by
      change FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena
      have hfred : h'.first_reducible = h.first_reducible := by rw [hfp'.exact_eq]; rfl
      rw [hfp'.arena_len, hfred]; exact arenaPermEq_pres_firstReducible hperm' hfrok
    obtain ⟨F_cur', hcw'⟩ := hcw_ex
    have hcl' : h'.cur_level = 0#64 := by
      rcases hfr_cases with rfl | rfl | rfl
      · exact (h0 rfl).1
      · exact (h1 rfl).1
      · exact (h20 rfl).2.2.2 hw.cur_level_zero
    have hm'' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
        ArrSet h' resumeSparseArrs vs'' ⋆ R) m' := by
      unfold FlushTrailM6Mem at hm'
      rw [ArrSet.carve (h := h') (as := resumeSparseArrs) (vs := vs'')
        flushTrailArrs flushTrailArrs_sub_resume resumeSparseArrs_nodup (by decide),
        hft_eq, hrest_eq, hfilt]
      exact sep_cast hm' (by ac_rfl)
    have hw'' : Level0WitnessInv F0 F_cur' h' vs'' :=
      let hl0 := hcw'.toLevel0 hcl'
      { hl0 with arena := hl0.arena }
    exact hK fr h' ext' vs'' m' hm6g' hm6s'.toW2aRel hfp'.toDenseHdrFrame hb'.dense hlen''
      ⟨F_cur', hw''⟩ (hwat'.1 hwat) hnd' hll' hfrok' (hfp'.dense_mode.trans hdm) hfl' hfr_cases
      (fun h20' => (h20 h20').1) hgu' hm''

/-- Framed WP soundness proof for `kissat_resume_sparse_nosort`. -/
public theorem kissat_resume_sparse_nosort_wp_framed (Γ : Env) (trackTrail : Bool)
    (HFr : FullHdr → FullHdr → Prop) (hHFr : HdrFrameOps HFr)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hExtRefl : ∀ e, ExtRel e e)
    (hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    (hExtW2a : ∀ {e1 e2}, M6ExtW2aRel e1 e2 → ExtRel e1 e2)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h')
    (hFlushConn : Γ.Has "kissat_flush_large_connected" flushLargeConnectedSpec)
    (hWatchLarge : Γ.Has "kissat_watch_large_clauses" watchLargeClausesSpec)
    (hProp : Γ.Has "kissat_search_propagate" (searchPropagateL0SpecWith HFr ExtRel F))
    (hFlush : Γ.Has "kissat_flush_trail" PropSearch.flushTrailSpec) :
    ∀ a m Q X, resumeSparseSpecWith trackTrail HFr ExtRel F a m Q X →
      Func.wp Γ kissat_resume_sparse_nosort_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, ext, vs, R, hm6g0, hb0, hm6c0, hlen0, ⟨F_cur0, hw0⟩,
    hnd0, hll0, hfrok0, hdm0, hm0, hQ⟩
  unfold Func.wp kissat_resume_sparse_nosort_body
  let h0 := h.set_dense_mode 0#64
  have hdw0 : DenseWatchesInv F_cur0 h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hm := hw0.watches
    change DenseWatchesInv F_cur0 h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk
    unfold ModeWatchesInv at hm; simp only [hdm0, ↓reduceIte] at hm; exact hm
  have hdm_w0 : ModeWatchesInv F_cur0 h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      0#64 vs.arena vs.watch_vec vs.watch_stk := by
    unfold ModeWatchesInv; simp only [↓reduceIte]; exact denseWatchesInv_toWatchesInv hdw0
  have hw0' : Level0WitnessInv F0 F_cur0 h0 vs := { hw0 with watches := hdm_w0 }
  have hfr0 : HFr h h0 := hHFr.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ 20#64 h0 ext vs _ hm6g0 (hExtRefl ext) hfr0 { hb0 with } hlen0
          ⟨F_cur0, hw0'⟩ (fun hne => absurd rfl hne) hnd0 hll0 hfrok0 rfl (Nat.le_refl _)
          (Or.inr (Or.inr rfl))
          (fun _ => hw0'.ext_sound.2 (hw0'.inconsistent_sound (by assumption)))
          rfl (by
            rw [← ArrSet.congr_hdr (h := h) (h' := h0) rfl,
              ← hF hp h h0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
            framecalc)
    · ftactic =>
        have hoom0 : h0.oom ≠ 0#64 := by assumption
        exact hQ 0#64 h0 ext vs _ hm6g0 (hExtRefl ext) hfr0 { hb0 with } hlen0
          ⟨F_cur0, hw0'⟩ (fun _ hoom => absurd hoom hoom0) hnd0 hll0 hfrok0 rfl (Nat.le_refl _)
          (Or.inl rfl) (fun hc => by cases hc) rfl (by
            rw [← ArrSet.congr_hdr (h := h) (h' := h0) rfl,
              ← hF hp h h0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
            framecalc)
    · ftactic =>
        refine rsn_flush_large_call (h := h0) (R := array64 (hp - 2304#64) ext ⋆ F hp h0 ⋆ R)
          hFlushConn { hb0 with } hlen0 hw0'.watches ?_ ?_
        · rw [← ArrSet.congr_hdr (h := h) (h' := h0) rfl,
            ← hF hp h h0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
          framecalc
        · intro wvec1 wstk1 wsort1 wlen1 wu1 m1 hb1 hlen1 hbin1 hm1
          let h1 := (h0.set_wlen wlen1).set_wusable wu1
          let vs1 := ((vs.set .watch_vec wvec1).set .watch_stk wstk1).set .wsort wsort1
          have hmw1 : ModeWatchesInv F_cur0 h1.cur_vars.toNat h1.arena_len.toNat h1.wlen.toNat
              0#64 vs1.arena vs1.watch_vec vs1.watch_stk := by
            unfold ModeWatchesInv; simp only [↓reduceIte]
            exact binOnlyWatchesInv_to_watchesInv hbin1
          have hw1 : Level0WitnessInv F0 F_cur0 h1 vs1 :=
            { hw0' with watches := hmw1 }
          have hfr01 : HFr h h1 :=
            hHFr.trans hfr0 (hHFr.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          rw [hF hp h0 h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩] at hm1
          sym =>
            fsteps_nogrp
            ftactic =>
              refine rsn_watch_large_call (h := h1)
                (R := array64 (hp - 2304#64) ext ⋆ F hp h1 ⋆ R)
                hWatchLarge hb1 hlen1 hw1 hbin1 hnd0 hll0 hfrok0 rfl (sep_cast hm1 (by ac_rfl)) ?_
              intro oom2 wlen2 wu2 ar2 wvec2 wstk2 wsort2 m2 hb2 hlen2 hw2 hwat2 hnd2 hll2 hfrok2
                hgu2 _ hm2
              let h2 := ((h1.set_oom oom2).set_wlen wlen2).set_wusable wu2
              let vs2 : ArrVals :=
                { vs1 with
                  arena := ar2, watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 }
              have hfr02 : HFr h h2 :=
                hHFr.trans hfr01 (hHFr.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
              rw [hF hp h1 h2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩] at hm2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hQ 0#64 h2 ext vs2 _ hm6g0 (hExtRefl ext) hfr02 hb2 hlen2
                      ⟨F_cur0, hw2⟩ (fun _ _ => hwat2) hnd2 hll2 hfrok2 rfl (Nat.le_refl _)
                      (Or.inl rfl) (fun hc => by cases hc) hgu2
                      (sep_cast hm2 (by ac_rfl))
                · ftactic =>
                    let h2p := h2.set_propagated 0#64
                    have hb2p : DenseHdrBounds h2p :=
                      ⟨hb2.max_vars_lt, hb2.arena_cap_lt, hb2.wcap_lt, hb2.cur_vars_le,
                       hb2.arena_len_le, hb2.wlen_le, hb2.trail_end_le, Nat.zero_le _⟩
                    have hfr02p : HFr h h2p :=
                      hHFr.trans hfr02 (hHFr.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
                    refine wp_call_of_spec _ _ (hProp _ _ _ X ?_)
                    dsimp only [searchPropagateL0SpecWith, vals, Arg.val]
                    refine ⟨h2p, F0, F_cur0, ext, vs2, R, hm6g0, hb2p, { hm6c0 with },
                      (fun a ha => by
                        rw [expectedArrLen_congr_hdr (h := h2) (h' := h2p) rfl]; exact hlen2 a ha),
                      { hw2 with arena := hw2.arena },
                      denseWatchLargeOk_congr hwat2 rfl rfl rfl rfl rfl rfl rfl,
                      hnd2, hll2, hfrok2, rfl, ?_, ?_⟩
                    · rw [← ArrSet.congr_hdr (h := h2) (h' := h2p) rfl,
                        ← hF hp h2 h2p ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
                      clear hm2; framecalc
                    · intro pr h3 ext3 vs3 m3 hm6g3 hm6r3 hfr3 hb3 hlen3 hw3 hwat3 hnd3 hll3
                        hfrok3 hdm3 hfl3 _ hpr1 hgu3 _ hm3
                      have hfr03 : HFr h h3 := hHFr.trans hfr02p hfr3
                      have hm6c3 : DenseM6CapBounds h3 :=
                        ⟨by have hd : h3.delayed_cap = h2p.delayed_cap :=
                              congrArg FullHdrCfg.delayed_cap (hHFr.cfg hfr3)
                            rw [hd]; exact hm6c0.delayed_cap_lt,
                         by have hs : h3.scratch_cap = h2p.scratch_cap :=
                              congrArg FullHdrCfg.scratch_cap (hHFr.cfg hfr3)
                            rw [hs]; exact hm6c0.scratch_cap_lt⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact rsn_ret20 hHFr hF hm6g3 hm6r3 hfr03 hb3 hlen3 hw3 hnd3
                              hll3 hfrok3 hdm3 hfl3 (hpr1 (by assumption)) (hgu3.trans hgu2)
                              (by clear hm3; framecalc) hQ
                        · ftactic =>
                            exact hQ 0#64 h3 ext3 vs3 _ hm6g3 hm6r3 hfr03 hb3 hlen3 ⟨F_cur0, hw3⟩
                              (fun _ _ => hwat3) hnd3 hll3 hfrok3 hdm3 hfl3 (Or.inl rfl)
                              (fun hc => by cases hc) (hgu3.trans hgu2) hm3
                        · ftactic =>
                            refine wp_join_group (ts := []) (fun _ mJ =>
                              ∃ (hJ : FullHdr) (extJ : List (BitVec 64)) (vsJ : ArrVals),
                                M6Geom hp extJ ∧ ExtRel ext extJ ∧ HFr h hJ ∧
                                DenseHdrBounds hJ ∧ ArrLensOk hJ resumeSparseArrs vsJ ∧
                                (∃ F_cur', Level0WitnessInv F0 F_cur' hJ vsJ) ∧
                                DenseWatchLargeOk hJ vsJ ∧
                                ArenaVarsNodup hJ.arena_len.toNat vsJ.arena ∧
                                LastLearnedWf hJ.arena_len.toNat vsJ.arena vsJ.last_learned ∧
                                FirstReducibleOk hJ.arena_len.toNat hJ.first_reducible vsJ.arena ∧
                                hJ.dense_mode = 0#64 ∧ hJ.fuel.toNat ≤ h.fuel.toNat ∧
                                vsJ.glue_used[23]? = vs.glue_used[23]? ∧
                                (Eq (hJ.At hp) ⋆ array64 (hp - 2304#64) extJ ⋆
                                  ArrSet hJ resumeSparseArrs vsJ ⋆ F hp hJ ⋆ R) mJ) ?_ ?_
                            · rintro _ ⟨⟩ mJ ⟨hJ, extJ, vsJ, hm6gJ, hm6rJ, hfrJ, hbJ, hlenJ,
                                hwJ, hwatJ, hndJ, hllJ, hfrokJ, hdmJ, hflJ, hguJ, hmJ⟩
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact hQ 1#64 hJ extJ vsJ _ hm6gJ hm6rJ hfrJ hbJ hlenJ hwJ
                                    (fun _ _ => hwatJ) hndJ hllJ hfrokJ hdmJ hflJ
                                    (Or.inr (Or.inl rfl)) (fun hc => by cases hc) hguJ hmJ
                            · intro _ hDone
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine rsn_flush_trail_call (h := h3) (R := F hp h3 ⋆ R)
                                      hFlush hm6g3 hb3 hm6c3 hlen3 hw3 hwat3 hnd3 hll3 hfrok3 hdm3
                                      (sep_cast hm3 (by ac_rfl)) ?_
                                    intro fr h4 ext4 vs4 m4 hm6g4 hm6s4 hfr4 hb4 hlen4 hw4 hwat4
                                      hnd4 hll4 hfrok4 hdm4 hfl4 hfr_cases h20 hgu4 hm4
                                    have hfr04 := hHFr.trans hfr03 (hHFr.of_dense hfr4)
                                    have hm6r04 := hExtTrans hm6r3 (hExtW2a hm6s4)
                                    have hfl04 := Nat.le_trans hfl4 hfl3
                                    have hgu04 := hgu4.trans (hgu3.trans hgu2)
                                    rw [hF hp h3 h4 hfr4] at hm4
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact hQ 20#64 h4 ext4 vs4 _ hm6g4 hm6r04 hfr04 hb4 hlen4
                                            hw4 (fun hne => absurd rfl hne) hnd4 hll4 hfrok4 hdm4
                                            hfl04 (Or.inr (Or.inr rfl))
                                            (fun _ => h20 (by assumption)) hgu04
                                            (sep_cast hm4 (by ac_rfl))
                                      · ftactic =>
                                          exact hQ 0#64 h4 ext4 vs4 _ hm6g4 hm6r04 hfr04 hb4 hlen4
                                            hw4 (fun _ _ => hwat4) hnd4 hll4 hfrok4 hdm4 hfl04
                                            (Or.inl rfl) (fun hc => by cases hc)
                                            hgu04 (sep_cast hm4 (by ac_rfl))
                                      · ftactic =>
                                          exact ⟨h4, ext4, vs4, hm6g4, hm6r04, hfr04, hb4, hlen4,
                                            hw4, hwat4, hnd4, hll4, hfrok4, hdm4, hfl04, hgu04,
                                            sep_cast hm4 (by ac_rfl)⟩
                                · ftactic =>
                                    exact ⟨h3, ext3, vs3, hm6g3, hm6r3, hfr03, hb3, hlen3,
                                      ⟨F_cur0, hw3⟩, hwat3, hnd3, hll3, hfrok3, hdm3, hfl3,
                                      hgu3.trans hgu2, hm3⟩
                                · ftactic => exact absurd hw3.cur_level_zero (by assumption)

/-- Unframed small-footprint WP soundness proof for `kissat_resume_sparse_nosort`. -/
public theorem kissat_resume_sparse_nosort_wp (Γ : Env)
    (hFlushConn : Γ.Has "kissat_flush_large_connected" flushLargeConnectedSpec)
    (hWatchLarge : Γ.Has "kissat_watch_large_clauses" watchLargeClausesSpec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hFlush : Γ.Has "kissat_flush_trail" PropSearch.flushTrailSpec) :
    ∀ a m Q X, resumeSparseNosortSpec a m Q X →
      Func.wp Γ kissat_resume_sparse_nosort_body a m Q X :=
  fun a m Q X hs =>
    kissat_resume_sparse_nosort_wp_framed Γ true DenseHdrFrame denseHdrFrame_ops M6ExtW2aRel
      rsn_m6_refl rsn_m6_trans id denseEmpFrame
      (fun hp h h' hf => denseEmpFrame_cfgEq hp h h' hf.cfg)
      hFlushConn hWatchLarge
      (fun a' m' Q' X' hs' =>
        hProp a' m' Q' X' (searchPropagateL0SpecWith_of_spec a' m' Q' X' hs'))
      hFlush a m Q X (resumeSparseNosortSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Dense
