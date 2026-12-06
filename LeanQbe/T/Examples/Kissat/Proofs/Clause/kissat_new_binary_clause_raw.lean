/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause_raw
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0Grind

/-!
# FrameCalc WP Proof of `kissat_new_binary_clause_raw`
(`Proofs.Clause.kissat_new_binary_clause_raw`)

Certifies `Src.Clause.kissat_new_binary_clause_raw` against canonical small-footprint
`Spec.Clause.addBinRawSpec` (`5` arrays).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Clause

open Std.Sat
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

private theorem arrSet_carve_addBinRaw_mark (h : FullHdr) (vs : ArrVals) :
    ArrSet h addBinRawArrs vs =
      (array (t := i32) h.flags vs.flags ⋆ array (t := i32) h.glue_used vs.glue_used ⋆
        ArrSet h [.watch_vec, .watch_stk, .wsort] vs) := by
  have h1 := ArrSet.carve (h := h) (as := addBinRawArrs) (vs := vs) [.flags, .glue_used]
    (by decide) (by decide) (by decide)
  have hf : addBinRawArrs.filter (· ∉ [.flags, .glue_used]) =
      [.watch_vec, .watch_stk, .wsort] := by decide
  rw [hf] at h1
  simpa only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] using h1

private theorem addBinRawArrs_lens_push {h h' : FullHdr} {vs : ArrVals}
    (_hlen : ArrLensOk h addBinRawArrs vs)
    (hmv : h'.max_vars = h.max_vars) (hwc : h'.wcap = h.wcap)
    {wvec' wstk' wsort' flags' glue_used' : List (BitVec 32)}
    (hwv : wvec'.length = 4 * h.max_vars.toNat) (hws : wstk'.length = h.wcap.toNat)
    (hwo : wsort'.length = 2 * h.max_vars.toNat) (hfl : flags'.length = h.max_vars.toNat)
    (hgu : glue_used'.length = 64) :
    ArrLensOk h' addBinRawArrs
      { vs with
          watch_vec := wvec', watch_stk := wstk', wsort := wsort',
          flags := flags', glue_used := glue_used' } := by
  intro a ha
  cases a with
  | flags =>
    simpa only [ArrLensOk, expectedArrLen, ArrVals.get, ArrayFieldTag.elemTy, Val, hmv] using hfl
  | glue_used =>
    simpa only [ArrLensOk, expectedArrLen, ArrVals.get, ArrayFieldTag.elemTy, Val] using hgu
  | watch_vec =>
    simpa only [ArrLensOk, expectedArrLen, ArrVals.get, ArrayFieldTag.elemTy, Val, hmv] using hwv
  | watch_stk =>
    simpa only [ArrLensOk, expectedArrLen, ArrVals.get, ArrayFieldTag.elemTy, Val, hwc] using hws
  | wsort =>
    simpa only [ArrLensOk, expectedArrLen, ArrVals.get, ArrayFieldTag.elemTy, Val, hmv] using hwo
  | _ => exact absurd ha (by decide)

private theorem addBinRawHdr_self (h : FullHdr) :
    addBinRawHdr h h.wlen h.wusable h.num_binary h.oom = h := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem addBinRawHdr_push1_oom (h : FullHdr) (wlen1 wu1 oom' : BitVec 64) :
    addBinRawHdr h wlen1 wu1 h.num_binary oom' = (pushWatchHdr h wlen1 wu1).set_oom oom' := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem addBinRawHdr_push2_oom (h : FullHdr) (wlen1 wu1 wlen2 wu2 oom' : BitVec 64) :
    addBinRawHdr h wlen2 wu2 h.num_binary oom' =
      (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_oom oom' := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem addBinRawHdr_push2_nb (h : FullHdr) (wlen1 wu1 wlen2 wu2 nb' : BitVec 64) :
    addBinRawHdr h wlen2 wu2 nb' h.oom =
      (pushWatchHdr (pushWatchHdr h wlen1 wu1) wlen2 wu2).set_num_binary nb' := by
  rcases h with ⟨⟨⟩⟩; rfl

private theorem extSet64List_24_get_other (gu : List (BitVec 32)) (v : BitVec 64)
    {i : Nat} (hi24 : i ≠ 24) (hi25 : i ≠ 25) :
    (extSet64List gu 24 v)[i]? = gu[i]? := by
  simp [extSet64List, List.getElem?_set_ne hi24.symm, List.getElem?_set_ne hi25.symm]

private theorem watchBinExtendOk_of_push_raw_fail (F_cur : List (List Nat)) {h : FullHdr}
    {vs : ArrVals} {lit w0 w1 cnt : BitVec 32} {wlen' : BitVec 64}
    {wvec' wstk' wsort' : List (BitVec 32)}
    (hpost : PushWatchPost h vs.watch_vec vs.watch_stk lit w0 w1 cnt false
      wlen' wvec' wstk' wsort') :
    WatchBinExtendOk F_cur h vs
      { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' } := by
  intro l hl
  by_cases hll : l = lit.toNat
  · have hfa := hpost.2.2.2.2.2.2.2 rfl (hll ▸ hl)
    subst hll
    refine ⟨by change watchSize vs.watch_vec lit.toNat ≤ watchSize wvec' lit.toNat; omega,
      hfa.2, fun _ hk1 hk2 => by change _ < watchSize wvec' lit.toNat at hk2; omega⟩
  · have hot := hpost.2.2.2.2.2.1 l hl hll
    refine ⟨by change watchSize vs.watch_vec l ≤ watchSize wvec' l; omega,
      hot.2, fun _ hk1 hk2 => by change _ < watchSize wvec' l at hk2; omega⟩

/-- Canonical soundness proof for `kissat_new_binary_clause_raw` against
`Spec.Clause.addBinRawSpec`. -/
public theorem kissat_new_binary_clause_raw_wp (Γ : Env)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec) :
    ∀ p m Q X, addBinRawSpec p m Q X →
      Func.wp Γ kissat_new_binary_clause_raw_body p m Q X := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨F_cur, h, vs, R, hok, hmw, hent, hm, hQ⟩
  have hPush' : Γ.Has "kissat_push_watch" (pushWatchSpecWith addBinRawArrs clauseEmpFrame) :=
    hPush.of_le (pushWatchSpecWith_of_spec (by decide) (by decide))
  have hmv_29 : h.max_vars.toNat < 2 ^ 29 := by
    have := hok.max_vars_lt; unfold dimacsBound at this; omega
  have hcv_29 : h.cur_vars.toNat < 2 ^ 29 := by have := hok.cur_vars_le; omega
  have hcv_32 : h.cur_vars.toNat < 2 ^ 32 := by omega
  have hflg_len : vs.flags.length = h.max_vars.toNat := hok.arr_lens .flags (by decide)
  have hgu_len : vs.glue_used.length = 64 := hok.arr_lens .glue_used (by decide)
  unfold Func.wp kissat_new_binary_clause_raw_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hpost : AddBinRawPost F_cur h h vs vs 0#64 :=
          ⟨Or.inl rfl, hok, fun _ _ => rfl, watchBinExtendOk_refl F_cur h vs, id,
            fun hc => absurd hc (by decide), rfl, fun _ _ _ _ => rfl⟩
        rw [← addBinRawHdr_self h] at hm hpost
        exact hQ 0#64 _ _ _ _ vs m hpost hm
    · ftactic =>
        have hpost : AddBinRawPost F_cur h h vs vs 0#64 :=
          ⟨Or.inl rfl, hok, fun _ _ => rfl, watchBinExtendOk_refl F_cur h vs, id,
            fun hc => absurd hc (by decide), rfl, fun _ _ _ _ => rfl⟩
        rw [← addBinRawHdr_self h] at hm hpost
        exact hQ 0#64 _ _ _ _ vs m hpost hm
    · ftactic =>
        have hlt_a : a.toNat < 2 * h.cur_vars.toNat := by c0_grind
        have hlt_b : b.toNat < 2 * h.cur_vars.toNat := by c0_grind
        let wb := (b &&& 0x7FFFFFFF#32) ||| 0x80000000#32
        let wa := (a &&& 0x7FFFFFFF#32) ||| 0x80000000#32
        have hwb_ne : wb ≠ 0xFFFFFFFF#32 := (bv32_tag_bin_props (l := b) (by omega)).1
        have hwa_ne : wa ≠ 0xFFFFFFFF#32 := (bv32_tag_bin_props (l := a) (by omega)).1
        have hm_f : (Eq (h.At hp) ⋆ ArrSet h addBinRawArrs vs ⋆ clauseEmpFrame hp h ⋆ R) m := by
          simpa only [clauseEmpFrame, sep_emp, sep_assoc] using hm
        refine wp_join_group
          (fun _ m_o => ∃ h_o vs_o,
            h.CfgEq h_o ∧
            (Eq (h_o.At hp) ⋆ ArrSet h_o addBinRawArrs vs_o ⋆ R) m_o ∧
            ∀ m_end,
              (Eq ((h_o.set_oom 1#64).At hp) ⋆
                ArrSet (h_o.set_oom 1#64) addBinRawArrs vs_o ⋆ R) m_end →
              Q (2#64, ()) m_end) ?_ ?_
        · rintro J2 ⟨⟨⟩⟩ m_o ⟨h_o, vs_o, hcfg_o, hm_o, hQ_o⟩
          rw [Blocks.get_here]
          dsimp only [FullHdr.At] at hm_o
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m_end hm_end
              rw [← FullHdr.At, ArrSet.congr_hdr (h := h_o) (h' := h_o.set_oom 1#64) rfl] at hm_end
              exact hQ_o m_end (by simpa only [sep_assoc] using hm_end)
        · intro J2 hJ2
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_call_of_spec _ _ ?_
              dsimp only [LeanQbe.T.vals, Arg.val]
              apply hPush'
              refine ⟨h, vs, R, hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hok.wlen_le,
                hok.arr_lens, hok.layout, (fun _ => hwb_ne), (fun h2 => absurd h2 (by decide)),
                trivial, hm_f, ?_⟩
              intro ok1 wlen1 wu1 wvec1 wstk1 wsort1 m1 hpost1 hm1
              let h1 := pushWatchHdr h wlen1 wu1
              let vs1 := { vs with watch_vec := wvec1, watch_stk := wstk1, wsort := wsort1 }
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hok1_eq : ok1 = true := by assumption
                    subst ok1
                    have hlen1 := addBinRawArrs_lens_push hok.arr_lens rfl rfl
                      hpost1.2.1 hpost1.2.2.1 hpost1.2.2.2.1 hflg_len hgu_len
                    refine wp_call_of_spec _ _ ?_
                    dsimp only [LeanQbe.T.vals, Arg.val]
                    apply hPush'
                    refine ⟨h1, vs1, R, hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hpost1.1,
                      hlen1, hpost1.2.2.2.2.1, (fun _ => hwa_ne),
                      (fun h2 => absurd h2 (by decide)), trivial, hm1, ?_⟩
                    intro ok2 wlen2 wu2 wvec2 wstk2 wsort2 m2 hpost2 hm2
                    let h2 := pushWatchHdr h1 wlen2 wu2
                    let vs2 : ArrVals :=
                      { vs1 with watch_vec := wvec2, watch_stk := wstk2, wsort := wsort2 }
                    sym =>
                      fstep
                      · ftactic =>
                          have hok2_eq : ok2 = true := by assumption
                          subst ok2
                          have h2_cv : h2.cur_vars = h.cur_vars := rfl
                          have hcv_le_fl : h2.cur_vars.toNat ≤ vs2.flags.length := by
                            rw [h2_cv, hflg_len]; exact hok.cur_vars_le
                          have hm2' : (Eq (h2.At hp) ⋆ array (t := i32) h2.flags vs2.flags ⋆
                              array (t := i32) h2.glue_used vs2.glue_used ⋆
                              ArrSet h2 [.watch_vec, .watch_stk, .wsort] vs2 ⋆ R) m2 := by
                            have h2_eq := hm2
                            rw [← FullHdr.At, arrSet_carve_addBinRaw_mark h2 vs2] at h2_eq
                            simpa only [h2, vs2, clauseEmpFrame, sep_emp, sep_assoc] using h2_eq
                          refine wp_call_of_spec _ _ ?_
                          dsimp only [LeanQbe.T.vals, Arg.val]
                          apply hMark
                          refine ⟨h2, vs2.flags, vs2.glue_used,
                            (ArrSet h2 [.watch_vec, .watch_stk, .wsort] vs2 ⋆ R),
                            (by rw [h2_cv]; exact hcv_32), hcv_le_fl, hgu_len,
                            (by simpa only [sep_assoc] using hm2'), ?_⟩
                          have hnot_a : ¬ h2.cur_vars.toNat ≤ a.toNat / 2 := by
                            rw [h2_cv]; omega
                          rw [ite_eq_right hnot_a]
                          intro m4
                          dsimp only
                          intro hm4
                          let fl1 := vs2.flags.set (a.toNat / 2)
                            ((vs2.flags[a.toNat / 2]?.getD 0#32) ||| 8#32 |||
                              if (a &&& 1#32) ≠ 0#32 then 64#32 else 32#32)
                          let gu1 := if ((vs2.flags[a.toNat / 2]?.getD 0#32) &&&
                              (if (a &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
                            then extSet64List vs2.glue_used 24 (extGet64Val vs2.glue_used 24 + 1#64)
                            else vs2.glue_used
                          have hfl1_len : fl1.length = h.max_vars.toNat := by
                            dsimp [fl1]; rw [List.length_set, hflg_len]
                          have hgu1_len : gu1.length = 64 := by
                            dsimp [gu1]
                            by_cases hc1 : ((vs2.flags[a.toNat / 2]?.getD 0#32) &&&
                                (if (a &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
                            · rw [ite_eq_left hc1]; dsimp [extSet64List]
                              rw [List.length_set, List.length_set, hgu_len]
                            · rw [ite_eq_right hc1]; exact hgu_len
                          have hgu1_other : ∀ i < 64, i ≠ 24 → i ≠ 25 →
                              gu1[i]? = vs.glue_used[i]? := fun i _ h24 h25 => by
                            dsimp [gu1]
                            by_cases hc1 : ((vs2.flags[a.toNat / 2]?.getD 0#32) &&&
                                (if (a &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
                            · rw [ite_eq_left hc1, extSet64List_24_get_other _ _ h24 h25]
                            · rw [ite_eq_right hc1]
                          have hcv_le_fl1 : h2.cur_vars.toNat ≤ fl1.length := by
                            rw [h2_cv, hfl1_len]; exact hok.cur_vars_le
                          refine wp_call_of_spec _ _ ?_
                          dsimp only [LeanQbe.T.vals, Arg.val]
                          apply hMark
                          refine ⟨h2, fl1, gu1,
                            (ArrSet h2 [.watch_vec, .watch_stk, .wsort] vs2 ⋆ R),
                            (by rw [h2_cv]; exact hcv_32), hcv_le_fl1, hgu1_len,
                            (by simpa only [sep_assoc] using hm4), ?_⟩
                          have hnot_b : ¬ h2.cur_vars.toNat ≤ b.toNat / 2 := by
                            rw [h2_cv]; omega
                          rw [ite_eq_right hnot_b]
                          intro m5
                          dsimp only
                          intro hm5
                          let gu2 := if ((fl1[b.toNat / 2]?.getD 0#32) &&&
                              (if (b &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
                            then extSet64List gu1 24 (extGet64Val gu1 24 + 1#64)
                            else gu1
                          have hgu2_len : gu2.length = 64 := by
                            dsimp [gu2]
                            by_cases hc2 : ((fl1[b.toNat / 2]?.getD 0#32) &&&
                                (if (b &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
                            · rw [ite_eq_left hc2]; dsimp [extSet64List]
                              rw [List.length_set, List.length_set, hgu1_len]
                            · rw [ite_eq_right hc2]; exact hgu1_len
                          have hgu2_other : ∀ i < 64, i ≠ 24 → i ≠ 25 →
                              gu2[i]? = vs.glue_used[i]? := fun i hi h24 h25 => by
                            rw [← hgu1_other i hi h24 h25]
                            dsimp [gu2]
                            by_cases hc2 : ((fl1[b.toNat / 2]?.getD 0#32) &&&
                                (if (b &&& 1#32) ≠ 0#32 then 64#32 else 32#32)) = 0#32
                            · rw [ite_eq_left hc2, extSet64List_24_get_other _ _ h24 h25]
                            · rw [ite_eq_right hc2]
                          rw [FullHdr.At] at hm5
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i pk hpk_eq hpk_len hm6
                              let h3 := h2.set_num_binary (h2.num_binary + 1#64)
                              let vs3 : ArrVals := { vs2 with flags := pk, glue_used := gu2 }
                              have hlen3 := addBinRawArrs_lens_push (h := h) (h' := h3) hok.arr_lens
                                rfl rfl hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1
                                (hpk_len.trans hfl1_len) hgu2_len
                              have hok3 : AddBinRawOk h3 vs3 :=
                                ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hpost2.1, hlen3,
                                  hpost2.2.2.2.2.1⟩
                              have hun3 : ∀ x, x ∉ addBinRawArrs → vs3 x = vs x := fun x hx => by
                                dsimp only [vs3, vs2, vs1, ArrVals.get]
                                cases x <;> first | rfl | exact absurd (by decide) hx
                              have hent_ab := hent hlt_a hlt_b
                              have hb_prop := bv32_tag_bin_props (l := b) (by omega)
                              have ha_prop := bv32_tag_bin_props (l := a) (by omega)
                              have hok1_p := hpost1.2.2.2.2.2.2.1 rfl
                              have hok2_p := hpost2.2.2.2.2.2.2.1 rfl
                              have hw1_ext : WatchBinExtendOk F_cur h vs vs1 :=
                                watchBinExtendOk_of_push_bin hpost1.2.2.2.2.2.1 hok1_p.2.2.1
                                  hok1_p.2.2.2.1 hok1_p.2.2.2.2.1 hb_prop.2.1 hb_prop.1
                                  (by rw [show
                                      ((b &&& 2147483647 ||| 2147483648) &&& 2147483647#32).toNat =
                                      b.toNat from hb_prop.2.2]; exact hlt_b)
                                  (by rw [show
                                      ((b &&& 2147483647 ||| 2147483648) &&& 2147483647#32).toNat =
                                      b.toNat from hb_prop.2.2]; exact hent_ab)
                              have hw2_ext : WatchBinExtendOk F_cur h1 vs1 vs2 :=
                                watchBinExtendOk_of_push_bin hpost2.2.2.2.2.2.1 hok2_p.2.2.1
                                  hok2_p.2.2.2.1 hok2_p.2.2.2.2.1 ha_prop.2.1 ha_prop.1
                                  (by rw [show
                                      ((a &&& 2147483647 ||| 2147483648) &&& 2147483647#32).toNat =
                                      a.toNat from ha_prop.2.2]; exact hlt_a)
                                  (by rw [show
                                      ((a &&& 2147483647 ||| 2147483648) &&& 2147483647#32).toNat =
                                      a.toNat from ha_prop.2.2]; exact entails_swap2 hent_ab)
                              have hw12 : WatchBinExtendOk F_cur h vs vs3 :=
                                watchBinExtendOk_trans (hcv := rfl) hw1_ext hw2_ext
                              have hpost : AddBinRawPost F_cur h h3 vs vs3 1#64 :=
                                ⟨Or.inr (Or.inl rfl), hok3, hun3, hw12, id,
                                  fun hc => absurd hc (by decide),
                                  hgu2_other 23 (by decide) (by decide) (by decide), hgu2_other⟩
                              have hh3 : addBinRawHdr h wlen2 wu2 (h2.num_binary + 1#64) h.oom =
                                  h3 :=
                                addBinRawHdr_push2_nb h wlen1 wu1 wlen2 wu2 (h2.num_binary + 1#64)
                              rw [← hh3] at hpost
                              refine hQ 1#64 _ _ _ _ vs3 _ hpost ?_
                              rw [hh3]
                              have hcfg3 : h2.CfgEq h3 := rfl
                              rw [arrSet_carve_addBinRaw_mark h3 vs3, ← ArrSet.congr_hdr hcfg3]
                              have hun : ArrSet h2 [.watch_vec, .watch_stk, .wsort] vs3 =
                                  ArrSet h2 [.watch_vec, .watch_stk, .wsort] vs2 :=
                                ArrSet.congr_vals fun c hc => by
                                  cases c with
                                  | flags | glue_used => simp at hc
                                  | _ => rfl
                              rw [hun]
                              have h3_flg : h3.flags = h2.flags := rfl
                              have h3_gu : h3.glue_used = h2.glue_used := rfl
                              rw [h3_flg, h3_gu]
                              simpa only [FullHdr.At, sep_assoc] using hm6
                      · fsteps_nogrp
                        ftactic =>
                          have hok2_eq : ok2 = false := by assumption
                          subst ok2
                          refine ⟨h2, vs2, rfl,
                            (by simpa only [clauseEmpFrame, sep_emp, sep_assoc] using hm2),
                            fun m_end hm_end => ?_⟩
                          let h2o := h2.set_oom 1#64
                          have hlen2 := addBinRawArrs_lens_push (h := h) (h' := h2o) hok.arr_lens
                            rfl rfl hpost2.2.1 hpost2.2.2.1 hpost2.2.2.2.1 hflg_len hgu_len
                          have hok2 : AddBinRawOk h2o vs2 :=
                            ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hpost2.1, hlen2,
                              hpost2.2.2.2.2.1⟩
                          have hun2 : ∀ x, x ∉ addBinRawArrs → vs2 x = vs x := fun x hx => by
                            dsimp only [vs2, vs1, ArrVals.get]
                            cases x <;> first | rfl | exact absurd (by decide) hx
                          have hent_ab := hent hlt_a hlt_b
                          have hb_prop := bv32_tag_bin_props (l := b) (by omega)
                          have hok1_p := hpost1.2.2.2.2.2.2.1 rfl
                          have hw1_ext : WatchBinExtendOk F_cur h vs vs1 :=
                            watchBinExtendOk_of_push_bin hpost1.2.2.2.2.2.1 hok1_p.2.2.1
                              hok1_p.2.2.2.1 hok1_p.2.2.2.2.1 hb_prop.2.1 hb_prop.1
                              (by rw [show
                                  ((b &&& 2147483647 ||| 2147483648) &&& 2147483647#32).toNat =
                                  b.toNat from hb_prop.2.2]; exact hlt_b)
                              (by rw [show
                                  ((b &&& 2147483647 ||| 2147483648) &&& 2147483647#32).toNat =
                                  b.toNat from hb_prop.2.2]; exact hent_ab)
                          have hw2_ext : WatchBinExtendOk F_cur h1 vs1 vs2 :=
                            watchBinExtendOk_of_push_raw_fail F_cur hpost2
                          have hpost : AddBinRawPost F_cur h h2o vs vs2 2#64 :=
                            ⟨Or.inr (Or.inr rfl), hok2, hun2,
                              watchBinExtendOk_trans (hcv := rfl) hw1_ext hw2_ext,
                              (fun hc => absurd hc (by change (1#64 : BitVec 64) ≠ 0#64; decide)),
                              (fun _ => by change (1#64 : BitVec 64) ≠ 0#64; decide),
                              rfl, fun _ _ _ _ => rfl⟩
                          have hh2 : addBinRawHdr h wlen2 wu2 h.num_binary 1#64 = h2.set_oom 1#64 :=
                            addBinRawHdr_push2_oom h wlen1 wu1 wlen2 wu2 1#64
                          rw [← FullHdr.At] at hm_end
                          dsimp only [h2o] at hpost
                          rw [← hh2] at hm_end hpost
                          exact hQ 2#64 _ _ _ _ vs2 m_end hpost hm_end
                · ftactic =>
                    have hok1_eq : ok1 = false := by assumption
                    subst ok1
                    refine ⟨h1, vs1, rfl,
                      (by simpa only [clauseEmpFrame, sep_emp, sep_assoc] using hm1),
                      fun m_end hm_end => ?_⟩
                    let h1o := h1.set_oom 1#64
                    have hlen1 := addBinRawArrs_lens_push (h := h) (h' := h1o) hok.arr_lens rfl rfl
                      hpost1.2.1 hpost1.2.2.1 hpost1.2.2.2.1 hflg_len hgu_len
                    have hok1 : AddBinRawOk h1o vs1 :=
                      ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hpost1.1, hlen1,
                        hpost1.2.2.2.2.1⟩
                    have hun1 : ∀ x, x ∉ addBinRawArrs → vs1 x = vs x := fun x hx => by
                      dsimp only [vs1, ArrVals.get]
                      cases x <;> first | rfl | exact absurd (by decide) hx
                    have hw1_ext : WatchBinExtendOk F_cur h vs vs1 :=
                      watchBinExtendOk_of_push_raw_fail F_cur hpost1
                    have hpost : AddBinRawPost F_cur h h1o vs vs1 2#64 :=
                      ⟨Or.inr (Or.inr rfl), hok1, hun1, hw1_ext,
                        (fun hc => absurd hc (by change (1#64 : BitVec 64) ≠ 0#64; decide)),
                        (fun _ => by change (1#64 : BitVec 64) ≠ 0#64; decide),
                        rfl, fun _ _ _ _ => rfl⟩
                    have hh1 : addBinRawHdr h wlen1 wu1 h.num_binary 1#64 = h1.set_oom 1#64 :=
                      addBinRawHdr_push1_oom h wlen1 wu1 1#64
                    rw [← FullHdr.At] at hm_end
                    dsimp only [h1o] at hpost
                    rw [← hh1] at hm_end hpost
                    exact hQ 2#64 _ _ _ _ vs1 m_end hpost hm_end

end LeanQbe.T.Examples.Kissat.Proofs.Clause
