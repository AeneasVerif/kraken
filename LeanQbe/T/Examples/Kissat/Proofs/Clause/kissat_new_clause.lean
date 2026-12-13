/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_clause
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Clause.NewClausePhases
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_new_clause` (`Proofs.Clause.kissat_new_clause`)

Certifies `Src.Clause.kissat_new_clause` against both:
- `kissat_new_clause_wp_framed` (frame- and postcondition-branch-parameterized over arbitrary
  `ArrSet h newClauseArrs vs ⋆ F hp h`), reused by `Proof.Clause.Shim`, and
- canonical small-footprint `Spec.Clause.newClauseSpec` (`6` arrays).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Clause

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Grind
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Src.Clause


/-- Raw arena prefix and new-entry facts for `kissat_new_clause` `sz ≥ 3` postcondition. -/
@[expose] public def NewClauseArenaRaw (h h' : FullHdr) (vs vs' : ArrVals)
    (sz : BitVec 32) (r : BitVec 64) : Prop :=
  (∀ k < h.arena_len.toNat, vs'.arena[k]? = vs.arena[k]?) ∧
  (r = 0xFFFFFFFF#64 → h'.arena_len = h.arena_len) ∧
  (r = h.arena_len →
    h.arena_len.toNat + 3 + sz.toNat ≤ h.arena_cap.toNat ∧
    vs'.arena[h.arena_len.toNat]?.getD 0#32 &&& 8388608#32 = 0#32 ∧
    vs'.arena[h.arena_len.toNat]?.getD 0#32 &&& 524288#32 = 0#32 ∧
    (vs'.arena[h.arena_len.toNat + 2]?.getD 0#32).toNat = sz.toNat ∧
    ∀ k < sz.toNat, vs'.arena[h.arena_len.toNat + 3 + k]? = vs.tmp_lits[k]?)

/-- Framed WP theorem for `kissat_new_clause` polymorphic over frame `F`. -/
public theorem kissat_new_clause_wp_framed
    (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h1 h2, h1.CfgEq h2 → F hp h1 = F hp h2)
    (W : FullHdr → Prop := fun _ => True)
    (hAlloc : Γ.Has "kissat_allocate_clause" (allocClauseSpecWith newClauseArrs F W))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith newClauseArrs F W))
    (hPop : Γ.Has "kissat_pop_watch" (popWatchSpecWith newClauseArrs F W))
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {F_cur : List (List Nat)} {hp : BitVec 64} {sz glue : BitVec 32} {red : Bool}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hok : NewClauseOk F_cur h vs)
    (htmp : NewClauseTmpOk F_cur h vs sz)
    (hW : W h)
    (hW_alloc : ∀ h1 al, W h1 → al.toNat ≤ h1.arena_cap.toNat → W (h1.set_arena_len al))
    (hW_push : ∀ h1 wlen' wu', W h1 → wlen'.toNat ≤ h1.wcap.toNat →
      W (pushWatchHdr h1 wlen' wu'))
    (hm : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m)
    (hRet_lt2 : sz.toNat < 2 →
      (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m →
      Q (0xFFFFFFFF#64, ()) m)
    (hRet_bin : sz.toNat = 2 →
      ∀ (r wlen' wu' nb' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        NewClauseBinPost F_cur h (newClauseBinHdr h wlen' wu' nb') vs vs' r →
        (Eq ((newClauseBinHdr h wlen' wu' nb').At hp) ⋆
          ArrSet (newClauseBinHdr h wlen' wu' nb') newClauseArrs vs' ⋆
          F hp (newClauseBinHdr h wlen' wu' nb') ⋆ R) m' →
        Q (r, ()) m')
    (hRet_large : 3 ≤ sz.toNat →
      ∀ (r alen' wlen' wu' fred' ni' nr' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
        NewClauseLargePost F_cur h
          (newClauseLargeHdr h alen' wlen' wu' fred' ni' nr') vs vs' sz red r →
        NewClauseArenaRaw h (newClauseLargeHdr h alen' wlen' wu' fred' ni' nr') vs vs' sz r →
        (Eq ((newClauseLargeHdr h alen' wlen' wu' fred' ni' nr').At hp) ⋆
          ArrSet (newClauseLargeHdr h alen' wlen' wu' fred' ni' nr') newClauseArrs vs' ⋆
          F hp (newClauseLargeHdr h alen' wlen' wu' fred' ni' nr') ⋆ R) m' →
        Q (r, ()) m') :
    Func.wp Γ kissat_new_clause_body (hp, sz, glue, red, ()) m Q X := by
  have hmv_29 : h.max_vars.toNat < 2 ^ 29 := by
    have := hok.max_vars_lt; unfold dimacsBound at this; omega
  have hac_29 : h.arena_cap.toNat < 2 ^ 29 := by
    have := hok.arena_cap_lt; unfold dimacsBound at this; omega
  have hac_62 : h.arena_cap.toNat < 2 ^ 62 := by omega
  have htl_len : vs.tmp_lits.length = h.max_vars.toNat := hok.arr_lens .tmp_lits (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hok.arr_lens .arena (by decide)
  unfold Func.wp kissat_new_clause_body
  dsimp only
  have hm_b : (Eq (h.toBytes.At hp) ⋆ (ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R)) m := by
    simpa only [FullHdr.At, sep_assoc] using hm
  clear hm
  sym =>
    fstep
    fstep
    fstep
    fstep
    · ftactic =>
        have hsz2 : sz = 2#32 := by assumption
        have hbc := newClauseBinCase Γ F hF W hPush hPop hMark (glue := glue) (red := red) (X := X)
          hok htmp hW hW_push hsz2 (by simpa only [FullHdr.At, sep_assoc] using hm_b) hRet_bin
        simpa only [newClauseBinExpr, eNcToStop, eNcLd64, eNcJnzT, eNcCallBool,
          eNcLetSkip, ncDummyTup, ncDummyVal, kissat_new_clause_body] using hbc
    · ftactic =>
        sym =>
          fstep
          fstep
          · ftactic =>
              have hsz_lt3 : sz.toNat < 3 := by assumption
              have hsz_ne2 : sz ≠ 2#32 := by assumption
              have hsz_lt2 : sz.toNat < 2 := by c0_grind
              sym =>
                fsteps_nogrp
                ftactic => exact hRet_lt2 hsz_lt2 (by simpa only [FullHdr.At, sep_assoc] using hm_b)
          · ftactic =>
            have hsz_ge3 : 3 ≤ sz.toNat := by
              have : ¬ sz.toNat < 3 := by assumption
              omega
            have hmv_ge2 : 2 ≤ h.max_vars.toNat := by have := htmp.len_le; omega
            have h2_tl : 2 ≤ vs.tmp_lits.length := by omega
            obtain ⟨hlts, hnd, hent⟩ := htmp.on_ge2 (by omega)
            have ha_mem : vs.tmp_lits[0]?.getD 0#32 ∈ List.take sz.toNat vs.tmp_lits := by
              rw [List.getElem?_eq_getElem (by omega)]
              exact List.mem_take_iff_getElem.mpr ⟨0, by omega, rfl⟩
            have hb_mem : vs.tmp_lits[1]?.getD 0#32 ∈ List.take sz.toNat vs.tmp_lits := by
              rw [List.getElem?_eq_getElem (by omega)]
              exact List.mem_take_iff_getElem.mpr ⟨1, by omega, rfl⟩
            have ha_lt : (vs.tmp_lits[0]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
              hlts _ (List.mem_map_of_mem ha_mem)
            have hb_lt : (vs.tmp_lits[1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
              hlts _ (List.mem_map_of_mem hb_mem)
            have hne_ab : vs.tmp_lits[0]?.getD 0#32 ≠ vs.tmp_lits[1]?.getD 0#32 := by
              rcases htl_eq : vs.tmp_lits with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
              · simp [htl_eq] at h2_tl
              · simp [htl_eq] at h2_tl
              · have htk : List.take sz.toNat (x0 :: x1 :: xs) =
                    x0 :: x1 :: List.take (sz.toNat - 2) xs := by
                  cases sz_m2 : sz.toNat with
                  | zero => omega
                  | succ s1 => cases s1 with | zero => omega | succ s2 => simp
                rw [htl_eq, htk, List.map_cons, List.map_cons, List.nodup_cons] at hnd
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                intro heq; exact hnd.1 (by simp [heq])
            have hne_ab_nat : (vs.tmp_lits[0]?.getD 0#32).toNat ≠
                (vs.tmp_lits[1]?.getD 0#32).toNat := by c0_grind
            have hm_al : (Eq (h.At hp) ⋆ ArrSet h newClauseArrs vs ⋆ F hp h ⋆ R) m := by
              simpa only [FullHdr.At, sep_assoc] using hm_b
            refine wp_call_of_spec _ _ ?_
            dsimp only [LeanQbe.T.vals, Arg.val]
            apply hAlloc
            refine ⟨h, vs, R, hok.arena_len_le, har_len, hac_62, hok.max_vars_lt, hok.wcap_lt,
              hok.cur_vars_le, hok.wlen_le, hok.arr_lens, hW, hm_al, ?_⟩
            by_cases hoom : h.arena_cap.toNat - h.arena_len.toNat < 3 + sz.toNat
            · rw [ite_eq_left hoom]
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hid : newClauseLargeHdr h h.arena_len h.wlen h.wusable h.first_reducible
                      h.num_irred h.num_redundant = h := by cases h; rfl
                  have hne_oom : (0xFFFFFFFF#64 : BitVec 64) ≠ h.arena_len := by
                    have := hok.arena_len_le; c0_grind
                  have hpost_oom : NewClauseLargePost F_cur h h vs vs sz red 0xFFFFFFFF#64 :=
                    ⟨Or.inl rfl, hok, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
                      fun _ => ⟨rfl, rfl⟩, rfl,
                      fun _ _ => rfl, fun _ => rfl,
                      fun _ hr => ⟨hr, rfl, rfl⟩, fun hnd => hnd, id, fun hc => absurd hc hne_oom,
                      fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩,
                      fun hc => absurd hc hne_oom, fun hc => absurd hc hne_oom, rfl⟩
                  have hraw_oom : NewClauseArenaRaw h h vs vs sz 0xFFFFFFFF#64 :=
                    ⟨fun _ _ => rfl, fun _ => rfl, fun hc => absurd hc hne_oom⟩
                  have hpost_oom' := hpost_oom
                  rw [← hid] at hm_al hpost_oom' hraw_oom
                  exact hRet_large hsz_ge3 0xFFFFFFFF#64 h.arena_len h.wlen h.wusable
                    h.first_reducible h.num_irred h.num_redundant vs m hpost_oom' hraw_oom hm_al
            · rw [ite_eq_right hoom]
              intro ar1 m1 har1_len hpre1 hbit1_1 hbit2_1 hsrch_1 hsz_1 hm1
              let alen1 := h.arena_len + 3#64 + BitVec.setWidth 64 sz
              let h1 := h.set_arena_len alen1
              let vs1 := { vs with arena := ar1 }
              have hal1_nat : alen1.toNat = h.arena_len.toNat + 3 + sz.toNat := by
                dsimp only [alen1]; c0_grind
              have hne_cref : h.arena_len ≠ 0xFFFFFFFF#64 := by
                have := hok.arena_len_le; c0_grind
              have hm1_b : (Eq (h1.toBytes.At hp) ⋆
                  (ArrSet h1 newClauseArrs vs1 ⋆ F hp h1 ⋆ R)) m1 := by
                simpa only [FullHdr.At, sep_assoc] using hm1
              clear hm1
              sym =>
                fstep
                fstep
                fstep
                fstep
                ftactic =>
                  dsimp only
                  have hm1_pack : (Eq (h1.At hp) ⋆ ArrSet h1 newClauseArrs vs1 ⋆
                      F hp h1 ⋆ R) m1 := by
                    simpa only [FullHdr.At, sep_assoc] using hm1_b
                  have hlen1 := newClauseArrs_lens_arena hok.arr_lens rfl rfl rfl har1_len
                  have hlay1 : WatchStackLayout h1.cur_vars.toNat h1.wlen.toNat
                      vs1.watch_vec vs1.watch_stk := hok.watches.1
                  have h1_ar : h1.arena = h.arena := rfl
                  have h1_tl : h1.tmp_lits = h.tmp_lits := rfl
                  refine (fun (hcopy : wp Γ Q X
                      (newClauseCopyExpr hp sz glue red h1.tmp_lits h.arena_len h1.arena) m1) =>
                      ?_) ?_
                  · simp only [newClauseCopyExpr, eNcToStop, eNcLd64,
                      eNcJnzE, eNcCall64, eNcLetSkip, ncDummyTup, ncDummyVal,
                      kissat_new_clause_body] at hcopy
                    rw [h1_ar, h1_tl] at hcopy
                    exact hcopy
                  refine newClauseCopyLoop Γ F hF W hPush hPop hMark hok.max_vars_lt
                    hok.arena_cap_lt hok.wcap_lt hok.cur_vars_le hok.wlen_le hmv_ge2 hsz_ge3
                    htmp.len_le
                    (by rw [show h1.arena_cap = h.arena_cap from rfl]; omega)
                    hlen1 hlay1 (hW_alloc h alen1 hW (by omega)) hW_push ha_lt hb_lt hne_ab
                    hm1_pack ?_ ?_ ?_
                  · intro ar' wlen1 wu1 wvec1 wstk1 wsort1 m' har'_len hpre hcpy hpost1 hm'
                    let h' := (pushWatchHdr h1 wlen1 wu1).set_arena_len h.arena_len
                    let vs' := { vs1 with
                      arena := ar', watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
                    have hpre' : ∀ k < h.arena_len.toNat, ar'[k]? = vs.arena[k]? := fun k hk => by
                      rw [hpre k (by omega)]
                      exact hpre1 k hk
                    have hrb := arenaClausesInv_rollback hok.arena
                      (by omega) (by rw [har'_len]; exact hok.arena_len_le) hpre'
                    have href_sub : ∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
                        r ∈ arenaClauseRefs ar' h.arena_len.toNat := by
                      intro r hr; rw [hrb.1]; exact hr
                    have hwat' := watchesInv_of_push_fail rfl
                      (watchesInv_of_refs_subset hok.watches href_sub) hpost1
                    have hlen' : ArrLensOk h' newClauseArrs vs' :=
                      newClauseArrs_lens_arena
                        (newClauseArrs_lens_push hok.arr_lens rfl rfl rfl
                          hpost1.2.1 hpost1.2.2.1 hpost1.2.2.2.1) rfl rfl rfl har'_len
                    have hok' : NewClauseOk F_cur h' vs' :=
                      ⟨hok.max_vars_lt, hok.arena_cap_lt, hok.wcap_lt, hok.cur_vars_le,
                        hok.arena_len_le, hpost1.1, hok.dense_zero, hlen', hrb.2.2.1, hwat'⟩
                    have hpost_l : NewClauseLargePost F_cur h h' vs vs' sz red 0xFFFFFFFF#64 :=
                      ⟨Or.inl rfl, hok',
                        fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha,
                        fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
                        rfl, hpre', fun _ => rfl,
                        (fun r hr => ⟨by
                          dsimp only [vs', h', FullHdr.set_arena_len]
                          rw [hrb.1]; exact hr, hrb.2.1 r hr⟩),
                        (by dsimp only [vs', h', FullHdr.set_arena_len]; exact hrb.2.2.2),
                        (fun hfr => by
                          dsimp only [vs', h', FullHdr.set_arena_len]
                          exact hfr.imp id (fun hm => by rw [hrb.1]; exact hm)),
                        fun hc => absurd hc.symm hne_cref,
                        (fun _ l hl => pushFail_slices hpost1 l hl),
                        fun hc => absurd hc.symm hne_cref, fun hc => absurd hc.symm hne_cref, rfl⟩
                    have hraw_f1 : NewClauseArenaRaw h h' vs vs' sz 0xFFFFFFFF#64 :=
                      ⟨hpre', fun _ => rfl, fun hc => absurd hc.symm hne_cref⟩
                    dsimp only [h', h1] at hm' hpost_l hraw_f1
                    rw [← newClauseLargeHdr_push1_fail h alen1 wlen1 wu1]
                      at hm' hpost_l hraw_f1
                    exact hRet_large hsz_ge3 0xFFFFFFFF#64 h.arena_len wlen1 wu1
                      h.first_reducible h.num_irred h.num_redundant vs' m' hpost_l hraw_f1 hm'
                  · intro ar' wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wu3
                      wvec2 wstk2 wsort2 wvec3 wstk3 m' har'_len hpre hcpy hpost1 hpost2 hpop hm'
                    let h' := ((pushWatchHdr (pushWatchHdr h1 wlen1 wu1) wlen2 wu2).set_wusable
                      wu3).set_arena_len h.arena_len
                    let vs' := { vs1 with
                      arena := ar', watch_vec := wvec3, watch_stk := wstk3, wsort := wsort2 }
                    have hpre' : ∀ k < h.arena_len.toNat, ar'[k]? = vs.arena[k]? := fun k hk => by
                      rw [hpre k (by omega)]
                      exact hpre1 k hk
                    have hrb := arenaClausesInv_rollback hok.arena
                      (by omega) (by rw [har'_len]; exact hok.arena_len_le) hpre'
                    have href_sub : ∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
                        r ∈ arenaClauseRefs ar' h.arena_len.toNat := by
                      intro r hr; rw [hrb.1]; exact hr
                    have hwat' := watchesInv_of_push_fail_pop
                      (h := h1)
                      (h1 := pushWatchHdr h1 wlen1 wu1)
                      (h2 := pushWatchHdr (pushWatchHdr h1 wlen1 wu1) wlen2 wu2)
                      rfl rfl rfl rfl ha_lt hb_lt hne_ab_nat href_sub
                      hok.watches hpost1 hpost2 hpop
                    have hlen' : ArrLensOk h' newClauseArrs vs' :=
                      newClauseArrs_lens_arena
                        (newClauseArrs_lens_pop
                          (newClauseArrs_lens_push hok.arr_lens rfl rfl rfl
                            hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1)
                          rfl rfl rfl hpop.1 hpop.2.1)
                        rfl rfl rfl har'_len
                    have hok' : NewClauseOk F_cur h' vs' :=
                      ⟨hok.max_vars_lt, hok.arena_cap_lt, hok.wcap_lt, hok.cur_vars_le,
                        hok.arena_len_le, hpost2.1, hok.dense_zero, hlen', hrb.2.2.1, hwat'⟩
                    have hpost_l : NewClauseLargePost F_cur h h' vs vs' sz red 0xFFFFFFFF#64 :=
                      ⟨Or.inl rfl, hok',
                        fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha,
                        fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
                        rfl, hpre', fun _ => rfl,
                        (fun r hr => ⟨by
                          dsimp only [vs', h', FullHdr.set_arena_len]
                          rw [hrb.1]; exact hr, hrb.2.1 r hr⟩),
                        (by dsimp only [vs', h', FullHdr.set_arena_len]; exact hrb.2.2.2),
                        (fun hfr => by
                          dsimp only [vs', h', FullHdr.set_arena_len]
                          exact hfr.imp id (fun hm => by rw [hrb.1]; exact hm)),
                        fun hc => absurd hc.symm hne_cref,
                        (fun _ l hl =>
                          pushFailPop_slices (h := h1) (h1 := pushWatchHdr h1 wlen1 wu1)
                            (h2 := pushWatchHdr (pushWatchHdr h1 wlen1 wu1) wlen2 wu2)
                            rfl rfl rfl ha_lt hb_lt hne_ab_nat hpost1 hpost2 hpop l hl),
                        fun hc => absurd hc.symm hne_cref, fun hc => absurd hc.symm hne_cref, rfl⟩
                    have hraw_f2 : NewClauseArenaRaw h h' vs vs' sz 0xFFFFFFFF#64 :=
                      ⟨hpre', fun _ => rfl, fun hc => absurd hc.symm hne_cref⟩
                    dsimp only [h', h1] at hm' hpost_l hraw_f2
                    rw [← newClauseLargeHdr_pop_fail h alen1 wlen1 wu1 wlen2 wu2 wu3]
                      at hm' hpost_l hraw_f2
                    exact hRet_large hsz_ge3 0xFFFFFFFF#64 h.arena_len wlen2 wu3
                      h.first_reducible h.num_irred h.num_redundant vs' m' hpost_l hraw_f2 hm'
                  · intro ar' wlen1 wu1 wvec1 wstk1 wsort1 wlen2 wu2 wvec2 wstk2 wsort2
                      flags' glue_used' m' h' hfl_l hgu_l hred hact hgu23 har'_len hpre hcpy hpost1
                      hpost2 hm'
                    let h_pw := pushWatchHdr (pushWatchHdr h1 wlen1 wu1) wlen2 wu2
                    let vs' := { vs1 with
                      arena := ar', watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2,
                      flags := flags', glue_used := glue_used' }
                    have hpre' : ∀ k < h.arena_len.toNat, ar'[k]? = vs.arena[k]? := fun k hk => by
                      rw [hpre k (by omega)]
                      exact hpre1 k hk
                    have hbit1 : ar'[h.arena_len.toNat]?.getD 0#32 &&& 8388608#32 = 0#32 := by
                      rw [hpre h.arena_len.toNat (by omega)]; exact hbit1_1
                    have hbit2 : ar'[h.arena_len.toNat]?.getD 0#32 &&& 524288#32 = 0#32 := by
                      rw [hpre h.arena_len.toNat (by omega)]; exact hbit2_1
                    have hsrch_get : (ar'[h.arena_len.toNat + 1]?.getD 0#32).toNat = 2 := by
                      rw [hpre (h.arena_len.toNat + 1) (by omega)]; exact hsrch_1
                    have hsz_get : (ar'[h.arena_len.toNat + 2]?.getD 0#32).toNat = sz.toNat := by
                      rw [hpre (h.arena_len.toNat + 2) (by omega)]; exact hsz_1
                    have har'_cap : ar'.length = h.arena_cap.toNat := har'_len
                    have hsz_le_tl : sz.toNat ≤ vs.tmp_lits.length := by
                      have := htmp.len_le; omega
                    have happ := arenaClausesInv_append hok.arena
                      (by omega) hsz_ge3 (by omega) hsz_le_tl hlts hnd hent hpre'
                      hbit1 hbit2 hsz_get hcpy
                    have href_sub : ∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
                        r ∈ arenaClauseRefs ar' alen1.toNat := by
                      intro r hr
                      rw [hal1_nat, happ.1, List.mem_append]
                      exact Or.inl hr
                    have hcr_eq : (BitVec.setWidth 32 h.arena_len).toNat = h.arena_len.toNat := by
                      c0_grind
                    have hcr_mem : (BitVec.setWidth 32 h.arena_len).toNat ∈
                        arenaClauseRefs ar' alen1.toNat := by
                      rw [hcr_eq, hal1_nat, happ.1, List.mem_append]
                      exact Or.inr (List.mem_singleton_self _)
                    have hcr_32_lt : (BitVec.setWidth 32 h.arena_len).toNat < 2147483648 := by
                      c0_grind
                    have hcv_29 : h.cur_vars.toNat < 2 ^ 29 := by have := hok.cur_vars_le; omega
                    have hwb_lg := bv32_tag_large_props (l := vs.tmp_lits[1]?.getD 0#32)
                      (by omega)
                    have hwa_lg := bv32_tag_large_props (l := vs.tmp_lits[0]?.getD 0#32)
                      (by omega)
                    have hwat0 := watchesInv_of_refs_subset hok.watches href_sub
                    have hwat1 := watchesInv_of_push_large_ok rfl hwat0 hpost1
                      hwb_lg.1 hcr_32_lt hcr_mem
                    have hwat2 := watchesInv_of_push_large_ok rfl hwat1 hpost2
                      hwa_lg.1 hcr_32_lt hcr_mem
                    have hwat2' : WatchesInv F_cur h.cur_vars.toNat alen1.toNat wlen2.toNat
                        vs'.arena vs'.watch_vec vs'.watch_stk := hwat2
                    have hlen' : ArrLensOk h' newClauseArrs vs' :=
                      newClauseArrs_lens_arena
                        (newClauseArrs_lens_flags_gu
                          (newClauseArrs_lens_push hok.arr_lens rfl rfl rfl
                            hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1)
                          rfl rfl rfl hfl_l hgu_l)
                        rfl rfl rfl har'_len
                    have h_ac_eq : h'.arena_cap = h.arena_cap := by
                      cases red <;> simp only [h', largeRetHdr, Bool.false_eq_true, ↓reduceIte] <;>
                        rfl
                    have h_al_eq : h'.arena_len = alen1 := by
                      cases red <;> simp only [h', largeRetHdr, Bool.false_eq_true, ↓reduceIte] <;>
                        rfl
                    have h_wl_eq : h'.wlen = wlen2 := by
                      cases red <;> simp only [h', largeRetHdr, Bool.false_eq_true, ↓reduceIte] <;>
                        rfl
                    have h_cv_eq : h'.cur_vars = h.cur_vars := by
                      cases red <;> simp only [h', largeRetHdr, Bool.false_eq_true, ↓reduceIte] <;>
                        rfl
                    have hok' : NewClauseOk F_cur h' vs' :=
                      ⟨hok.max_vars_lt, hok.arena_cap_lt, hok.wcap_lt, hok.cur_vars_le,
                        (by rw [h_al_eq, h_ac_eq, hal1_nat]; omega),
                        (by rw [h_wl_eq]; exact hpost2.1),
                        hok.dense_zero, hlen',
                        (by rw [h_cv_eq, h_al_eq, hal1_nat]; exact happ.2.2.2.2.1),
                        (by rw [h_cv_eq, h_al_eq, h_wl_eq]; exact hwat2')⟩
                    have hmem_old : ∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
                        r ∈ arenaClauseRefs ar' h'.arena_len.toNat := by
                      intro r hr
                      rw [h_al_eq, hal1_nat, happ.1, List.mem_append]
                      exact Or.inl hr
                    have hmem_new : h.arena_len.toNat ∈ arenaClauseRefs ar' h'.arena_len.toNat := by
                      rw [h_al_eq, hal1_nat, happ.1, List.mem_append]
                      exact Or.inr (List.mem_singleton_self _)
                    let fred' := if red then
                      (if h_pw.first_reducible == 0xFFFFFFFF#64 then h.arena_len
                        else h_pw.first_reducible)
                      else h_pw.first_reducible
                    let ni' := if red then h_pw.num_irred else h_pw.num_irred + 1#64
                    let nr' := if red then h_pw.num_redundant + 1#64 else h_pw.num_redundant
                    have hh'_eq : newClauseLargeHdr h alen1 wlen2 wu2 fred' ni' nr' = h' := by
                      simpa only [h', largeRetHdr, fred', ni', nr', h_pw] using
                        newClauseLargeHdr_ok h alen1 wlen1 wu1 wlen2 wu2 fred' ni' nr'
                    have hfr_pres : FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena →
                        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena := by
                      intro hfr_in
                      have hfr_eq : h'.first_reducible = fred' := by rw [← hh'_eq]; rfl
                      have hpw_fr : h_pw.first_reducible = h.first_reducible := rfl
                      rw [hfr_eq]
                      dsimp only [fred', vs']
                      rw [hpw_fr]
                      cases red
                      · exact hfr_in.imp id (fun hm => hmem_old _ hm)
                      · by_cases hff : h.first_reducible == 0xFFFFFFFF#64
                        · rw [ite_eq_left hff]; exact Or.inr hmem_new
                        · rw [ite_eq_right hff]; exact hfr_in.imp id (fun hm => hmem_old _ hm)
                    have hpost_l : NewClauseLargePost F_cur h h' vs vs' sz red h.arena_len :=
                      ⟨Or.inr rfl, hok',
                        fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha,
                        hred, hact, fun hc => absurd hc hne_cref,
                        rfl, hpre', fun hc => absurd hc hne_cref,
                        (fun r hr => ⟨hmem_old r hr, happ.2.1 r hr⟩),
                        (fun hnd_in => by rw [h_al_eq, hal1_nat]; exact happ.2.2.2.2.2 hnd_in),
                        hfr_pres,
                        fun _ => ⟨by rw [h_al_eq, hal1_nat], hmem_new, happ.2.2.1, happ.2.2.2.1⟩,
                        fun hc => absurd hc hne_cref, fun _ => hsrch_get, fun _ => by
                          let a := vs.tmp_lits[0]?.getD 0#32
                          let b := vs.tmp_lits[1]?.getD 0#32
                          have hp1_ok := hpost1.2.2.2.2.2.2.1 rfl
                          have hp2_ok := hpost2.2.2.2.2.2.2.1 rfl
                          have h2c : (2#32 : BitVec 32).toNat = 2 := rfl
                          have hp2_a := hpost2.2.2.2.2.2.1 a.toNat ha_lt hne_ab_nat
                          have hp1_b := hpost1.2.2.2.2.2.1 b.toNat hb_lt (Ne.symm hne_ab_nat)
                          refine ⟨by dsimp [vs']; rw [hp2_a.1, hp1_ok.2.2.1, h2c],
                            fun i hi => by
                              dsimp [vs'] at *
                              rw [hp2_a.2 i (by rw [hp1_ok.2.2.1, h2c]; omega),
                                hp1_ok.2.2.2.1 i hi],
                            by dsimp [vs', a] at *
                               rw [hp2_a.2 _ (by rw [hp1_ok.2.2.1, h2c]; omega),
                                 hp1_ok.2.2.2.2.1],
                            by dsimp [vs', a] at *
                               rw [Nat.add_assoc, hp2_a.2 _ (by rw [hp1_ok.2.2.1, h2c]; omega),
                                 ← Nat.add_assoc, hp1_ok.2.2.2.2.2 rfl],
                            by dsimp [vs']; rw [hp2_ok.2.2.1, h2c, hp1_b.1],
                            fun i hi => by
                              dsimp [vs']
                              rw [hp2_ok.2.2.2.1 i (by rw [hp1_b.1]; exact hi), hp1_b.2 i hi],
                            by dsimp [vs']; rw [← hp1_b.1]; exact hp2_ok.2.2.2.2.1,
                            by dsimp [vs']; rw [← hp1_b.1]; exact hp2_ok.2.2.2.2.2 rfl,
                            fun l hl hla hlb => ?_⟩
                          have hp1_o := hpost1.2.2.2.2.2.1 l hl hla
                          have hp2_o := hpost2.2.2.2.2.2.1 l hl hlb
                          refine ⟨by dsimp [vs']; rw [hp2_o.1, hp1_o.1], fun i hi => ?_⟩
                          dsimp [vs']
                          rw [hp2_o.2 i (by rw [hp1_o.1]; exact hi), hp1_o.2 i hi],
                        hgu23⟩
                    have hraw_ok : NewClauseArenaRaw h h' vs vs' sz h.arena_len :=
                      ⟨hpre', fun hc => absurd hc hne_cref,
                        fun _ => ⟨by omega, hbit1, hbit2, hsz_get, hcpy⟩⟩
                    rw [← hh'_eq] at hm' hpost_l hraw_ok
                    exact hRet_large hsz_ge3 h.arena_len alen1 wlen2 wu2 fred' ni' nr'
                      vs' m' hpost_l hraw_ok hm'

/-- Canonical soundness proof for `kissat_new_clause` against `Spec.Clause.newClauseSpec`. -/
public theorem kissat_new_clause_wp (Γ : Env)
    (hAlloc : Γ.Has "kissat_allocate_clause" Arena.allocClauseSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hPop : Γ.Has "kissat_pop_watch" popWatchSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec) :
    ∀ a m Q X, newClauseSpec a m Q X → Func.wp Γ kissat_new_clause_body a m Q X := by
  rintro ⟨hp, sz, glue, red, ⟨⟩⟩ m Q X ⟨F_cur, h, vs, R, hok, htmp, hm, hQ⟩
  have hAlloc' : Γ.Has "kissat_allocate_clause"
      (allocClauseSpecWith newClauseArrs clauseEmpFrame) :=
    hAlloc.of_le (allocClauseSpecWith_of_spec newClauseArrs_nodup (by decide)
      clauseEmpFrame (fun _ _ _ _ => rfl))
  have hPush' : Γ.Has "kissat_push_watch" (pushWatchSpecWith newClauseArrs clauseEmpFrame) :=
    hPush.of_le (pushWatchSpecWith_of_spec newClauseArrs_nodup watchSortArrs_sub_newClause)
  have hPop' : Γ.Has "kissat_pop_watch" (popWatchSpecWith newClauseArrs clauseEmpFrame) :=
    hPop.of_le (popWatchSpecWith_of_spec newClauseArrs_nodup popWatchArrs_sub_newClause)
  refine kissat_new_clause_wp_framed Γ clauseEmpFrame (fun _ _ _ _ => rfl) (fun _ => True)
    hAlloc' hPush' hPop' hMark hok htmp trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (by simp only [clauseEmpFrame, sep_emp, sep_assoc] at hm ⊢; exact hm)
    (fun hlt _ => by simpa only [hlt, ↓reduceIte] using hQ)
    (fun h2 => by
      intro r wlen' wu' nb' vs' m' hpost hm'
      have hQ' := hQ
      simp only [↓reduceIte, h2] at hQ'
      exact hQ' r wlen' wu' nb' vs' m' hpost
        (by simpa only [clauseEmpFrame, sep_emp, sep_assoc] using hm'))
    (fun h3 => by
      have hlt : ¬ sz.toNat < 2 := by omega
      have h2 : ¬ sz.toNat = 2 := by omega
      intro r alen' wlen' wu' fred' ni' nr' vs' m' hpost _ hm'
      have hQ' := hQ
      simp only [hlt, h2, ↓reduceIte] at hQ'
      exact hQ' r alen' wlen' wu' fred' ni' nr' vs' m' hpost
        (by simpa only [clauseEmpFrame, sep_emp, sep_assoc] using hm'))

end LeanQbe.T.Examples.Kissat.Proofs.Clause
