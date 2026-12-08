/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Sym.Proofs1
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `Vibesat.Sym.Proofs2`: FrameCalc WP Proofs for `VSB1` Generator & SBP Emitter Primitives

Proves `Func.wp` (`set_option framecalc.check true`, `<= std3`, `0` sorry) for:
`vsb1_check_gen_clauses`, `vsb1_check_ord_prefix`, and `vsb1_emit_sbp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Sym

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Vibesat.Xor

fc_unfold Vsb1WorkSlices

/-! ## 1. Pure Helpers for `vsb1_check_gen_clauses` -/

private theorem evalPerm_eq_self_of_fix {permFn : Nat → Nat} {l : Nat}
    (hfix : permFn (l / 2) = 2 * (l / 2)) :
    evalPerm permFn l = l := by
  unfold evalPerm
  rw [hfix]
  have h01 : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases h01 with h0 | h1
  · rw [h0, Nat.xor_zero]; omega
  · have hodd : (2 * (l / 2)) ^^^ 1 = 2 * (l / 2) + 1 := by
      have hdiv := nat_xor1_div2 (2 * (l / 2))
      have hmod := nat_xor1_mod2 (2 * (l / 2))
      omega
    rw [h1, hodd]; omega

private theorem untouched_clause_subsumes_self {permFn : Nat → Nat} {suppWs : List (BitVec 32)}
    {nv : Nat} {c : List Nat}
    (hlits : ∀ l ∈ c, l < 2 * nv)
    (hid : ∀ v < nv, suppWs.getD v 0#32 = 0#32 → permFn v = 2 * v)
    (hzero : ∀ l ∈ c, suppWs.getD (l / 2) 0#32 = 0#32) :
    ∀ q ∈ c, q ∈ c.map (evalPerm permFn) := by
  intro q hq
  have hqLt := hlits q hq
  have hfix : permFn (q / 2) = 2 * (q / 2) := hid (q / 2) (by omega) (hzero q hq)
  have heq : evalPerm permFn q = q := evalPerm_eq_self_of_fix hfix
  rw [← heq]
  exact List.mem_map_of_mem hq

public theorem vsb1_check_gen_clauses_wp (Γ : Env)
    (hSub : Γ.Has "vsb1_check_subsumed" vsb1CheckSubsumedSpec)
    (hUnt : Γ.Has "vsb1_check_untouched" vsb1CheckUntouchedSpec) :
    ∀ xs m Q X, vsb1CheckGenClausesSpec xs m Q X →
      Func.wp Γ vsb1_check_gen_clauses_body xs m Q X := by
  rintro ⟨cnf, nCls, cert, tpos, nTouch, work, ⟨⟩⟩ mem Q X
    ⟨cs, certs, outWs, offsWs, ordWs, suppWs, permWs, markWs, seenWs,
      nv, totW, F0, R, hm, hlens, hnv, hnCls, htot4, htotCs, hcs32,
      htposLen, hcert60, hscan, hpermBnd, hidSupp, hmarkZero, hQ⟩
  rcases hlens with ⟨houtL, hoffsL, hordL, hsuppL, hpermL, hmarkL, hseenL⟩
  let permFn : Nat → Nat := fun v => (permWs.getD v 0#32).toNat
  have hscanB := scanClausesRel_bounds (by omega) hscan
  have htkOffsLen : (offsWs.take nCls.toNat).length = nCls.toNat :=
    List.length_take_of_le (by omega)
  have hF0Len : F0.length = nCls.toNat := by rw [← hscanB.2.2.1, htkOffsLen]
  have hLookup : ∀ k < nCls.toNat,
      let off := (offsWs.getD k 0#32).toNat
      off < cs.length ∧
      off + 1 + (cs.getD off 0#32).toNat ≤ cs.length ∧
      (∀ l ∈ decodeClauseAt cs off, l < 2 * nv) ∧
      decodeClauseAt cs off ∈ F0 ∧
      F0.getD k [] = decodeClauseAt cs off := by
    intro k hk
    have hkTk : k < (offsWs.take nCls.toNat).length := by rw [htkOffsLen]; exact hk
    have hlk := scanClausesRel_lookup hscan hkTk
    have htkGet : (offsWs.take nCls.toNat)[k]'hkTk = offsWs.getD k 0#32 := by
      rw [List.getElem_take, getElem_eq_getD_u32 offsWs k (by omega)]
    rw [htkGet] at hlk
    exact ⟨hlk.2.2.1, hlk.2.2.2.2.1, hscanB.2.2.2 _ hlk.2.2.2.2.2.1,
      hlk.2.2.2.2.2.1, hlk.2.2.2.2.2.2⟩
  let fail0 : ∀ markWs' m', markWs'.length = 16384 →
      (∀ x < 2 * nv, markWs'.getD x 0#32 = 0#32) →
      (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
        Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs' seenWs ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun markWs' m' hml hmz hm' =>
      hQ 0#64 markWs' m' hml (Or.inl rfl) hmz hm' (fun h => absurd h (by decide))
  unfold Func.wp vsb1_check_gen_clauses_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (tp, ci, ()) ml => ∃ markWs' : List (BitVec 32),
          markWs'.length = 16384 ∧
          tp.toNat ≤ nTouch.toNat ∧
          ci.toNat ≤ nCls.toNat ∧
          (∀ x < 2 * nv, markWs'.getD x 0#32 = 0#32) ∧
          (∀ k < ci.toNat, ∃ w ∈ F0, ∀ q ∈ w, q ∈ (F0.getD k []).map (evalPerm permFn)) ∧
          (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
            Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs' seenWs ⋆ R) ml)
        (fun (_, ci, ()) _ => nCls.toNat - ci.toNat)
        (fun J hJ => ?_) (fun J (tp, ci, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨markWs, hmarkL, Nat.zero_le _, Nat.zero_le _, hmarkZero,
              fun _ hk => by simp at hk, hm⟩
      · rcases hi with ⟨markWs', hmlen, htpLe, hciLe, hmz, hpres, hml⟩
        by_cases hciLt : ci.toNat < nCls.toNat
        · have hciIdx : (ci * 4#64).toNat / 4 = ci.toNat := idx32_bv ci (by omega)
          have hciLoad : (ci * 4#64).toNat / 4 < offsWs.length := by rw [hciIdx]; omega
          have hciLk := hLookup ci.toNat hciLt
          have hci1 : (ci + 1).toNat = ci.toNat + 1 := by bv_omega
          have hcOffEq :
              (BitVec.setWidth 64 (offsWs[(ci * 4#64).toNat / 4]'hciLoad)).toNat =
                (offsWs.getD ci.toNat 0#32).toNat := by
            rw [bv_setWidth64_toNat, getElem_idx_eq_getD offsWs hciLoad (by omega) hciIdx]
          by_cases htpLt : tp.toNat < nTouch.toNat
          · have hmulTp : (tp * 2#64).toNat = 2 * tp.toNat := by bv_omega
            have hidxT0 : ((tpos + tp * 2#64) * 4#64).toNat / 4 = tpos.toNat + 2 * tp.toNat := by
              rw [idx32_add_bv tpos (tp * 2#64) (by omega), hmulTp]
            have hidxT1 : ((tpos + tp * 2#64 + 1#64) * 4#64).toNat / 4 =
                tpos.toNat + 2 * tp.toNat + 1 := by
              rw [idx32_add3_bv tpos (tp * 2#64) 1#64
                (by change tpos.toNat + (tp * 2#64).toNat + 1 < 2 ^ 60; omega), hmulTp]
              rfl
            have hloadT0 : ((tpos + tp * 2#64) * 4#64).toNat / 4 < certs.length := by omega
            have hloadT1 : ((tpos + tp * 2#64 + 1#64) * 4#64).toNat / 4 < certs.length := by omega
            have htp1 : (tp + 1).toNat = tp.toNat + 1 := by bv_omega
            sym =>
              fsteps_nogrp
              fstep
              fsteps_nogrp
              fstep
              fsteps_nogrp
              · tactic => exact fail0 markWs' ml hmlen hmz hml
              · ftactic =>
                  have hwiCond := hc
                  have hidxT1N :
                      (tpos.toNat + tp.toNat * (2 % 2 ^ 64) + 1) % 2 ^ 64 *
                        (4 % 2 ^ 64) % 2 ^ 64 / 4 = tpos.toNat + 2 * tp.toNat + 1 := by omega
                  simp only [getElem_eq_getD_u32, bv32_toNat_mod64, hidxT1N] at hwiCond
                  have hwiLt : (certs.getD (tpos.toNat + 2 * tp.toNat + 1) 0#32).toNat <
                      nCls.toNat := by omega
                  let wiBv := BitVec.setWidth 64 (certs[((tpos + tp * 2#64 + 1#64) * 4#64).toNat /
                    4]'hloadT1)
                  have hwiBvEq : wiBv.toNat =
                      (certs.getD (tpos.toNat + 2 * tp.toNat + 1) 0#32).toNat := by
                    dsimp only [wiBv]
                    rw [bv_setWidth64_toNat, getElem_idx_eq_getD certs hloadT1 (by omega) hidxT1]
                  have hwiIdx : (wiBv * 4#64).toNat / 4 = wiBv.toNat :=
                    idx32_bv wiBv (by rw [hwiBvEq]; omega)
                  have hwiLoad : (wiBv * 4#64).toNat / 4 < offsWs.length := by
                    rw [hwiIdx, hwiBvEq]; omega
                  have hwiLk := hLookup wiBv.toNat (by rw [hwiBvEq]; exact hwiLt)
                  have hwiLoad' :
                      (certs[((tpos + tp * 2#64 + 1#64) * 4#64).toNat / 4]'hloadT1).toNat <
                        offsWs.length := by
                    rw [getElem_idx_eq_getD certs hloadT1 (by omega) hidxT1]; omega
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hwOffEq :
                          (BitVec.setWidth 64
                            (offsWs[(certs[((tpos + tp * 2#64 + 1#64) * 4#64).toNat / 4]'
                              hloadT1).toNat]'hwiLoad')).toNat =
                            (offsWs.getD wiBv.toNat 0#32).toNat := by
                        rw [bv_setWidth64_toNat, getElem_eq_getD_u32 offsWs _ hwiLoad', hwiBvEq,
                          getElem_idx_eq_getD certs hloadT1 (by omega) hidxT1]
                      refine wp_call_of_spec _ _ (hSub
                        (cnf, BitVec.setWidth 64 (offsWs[(ci * 4#64).toNat / 4]'hciLoad),
                          BitVec.setWidth 64
                            (offsWs[(certs[((tpos + tp * 2#64 + 1#64) * 4#64).toNat / 4]'
                              hloadT1).toNat]'hwiLoad'),
                          work + 262144#64, work + 327680#64, ()) ml _ X
                        ⟨cs, permWs, markWs', nv,
                          array (t := i32) cert certs ⋆ array (t := i32) work outWs ⋆
                            array (t := i32) (work + 65536#64) offsWs ⋆
                            array (t := i32) (work + 131072#64) ordWs ⋆
                            array (t := i32) (work + 196608#64) suppWs ⋆
                            array (t := i32) (work + 393216#64) seenWs ⋆ R,
                          by framecalc, by rw [hcOffEq]; exact hciLk.1,
                          by rw [hcOffEq]; exact hciLk.2.1,
                          by rw [hwOffEq]; exact hwiLk.1,
                          by rw [hwOffEq]; exact hwiLk.2.1,
                          by rw [hcOffEq]; exact hciLk.2.2.1,
                          by rw [hwOffEq]; exact hwiLk.2.2.1,
                          by omega, by omega, by omega, by omega, by omega,
                          hpermBnd, hmz, ?_⟩)
                      intro r markWs'' m2 hml2 hr01 hmz2 hm2 hrSub
                      have hm2Pack : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
                          Vsb1WorkSlices work outWs offsWs ordWs suppWs permWs markWs'' seenWs ⋆
                            R) m2 := by framecalc
                      sym =>
                        fsteps
                        · tactic => exact fail0 markWs'' m2 (hml2.trans hmlen) hmz2 hm2Pack
                        · tactic => omega
                        · tactic =>
                            have hr1 : r = 1#64 := by
                              rcases hr01 with rfl | rfl; exact absurd rfl hc; rfl
                            have hsubOk := hrSub hr1
                            rw [hcOffEq, hwOffEq] at hsubOk
                            refine ⟨markWs'', hml2.trans hmlen, by omega, by omega, hmz2,
                              fun k hk => ?_, hm2Pack⟩
                            rw [hci1] at hk
                            by_cases hkci : k = ci.toNat
                            · subst hkci
                              rw [hciLk.2.2.2.2]
                              exact ⟨decodeClauseAt cs (offsWs.getD wiBv.toNat 0#32).toNat,
                                hwiLk.2.2.2.1, hsubOk⟩
                            · exact hpres k (by omega)
              · ftactic =>
                  refine wp_call_of_spec _ _ (hUnt
                    (cnf, BitVec.setWidth 64 (offsWs[(ci * 4#64).toNat / 4]'hciLoad),
                      work + 196608#64, ()) ml _ X
                    ⟨cs, suppWs, nv,
                      array (t := i32) cert certs ⋆ array (t := i32) work outWs ⋆
                        array (t := i32) (work + 65536#64) offsWs ⋆
                        array (t := i32) (work + 131072#64) ordWs ⋆
                        array (t := i32) (work + 262144#64) permWs ⋆
                        array (t := i32) (work + 327680#64) markWs' ⋆
                        array (t := i32) (work + 393216#64) seenWs ⋆ R,
                      by framecalc, by rw [hcOffEq]; exact hciLk.1,
                      by rw [hcOffEq]; exact hciLk.2.1,
                      by rw [hcOffEq]; exact hciLk.2.2.1,
                      by omega, by omega, by omega, ?_⟩)
                  intro r hr01 hrOk
                  sym =>
                    fsteps
                    · tactic => exact fail0 markWs' ml hmlen hmz hml
                    · tactic => omega
                    · tactic =>
                        have hr1 : r = 1#64 := by
                          rcases hr01 with rfl | rfl; exact absurd rfl hc; rfl
                        have hunt := hrOk hr1
                        rw [hcOffEq] at hunt
                        refine ⟨markWs', hmlen, htpLe, by omega, hmz, fun k hk => ?_, hml⟩
                        rw [hci1] at hk
                        by_cases hkci : k = ci.toNat
                        · subst hkci
                          rw [hciLk.2.2.2.2]
                          exact ⟨decodeClauseAt cs (offsWs.getD ci.toNat 0#32).toNat, hciLk.2.2.2.1,
                            untouched_clause_subsumes_self hciLk.2.2.1 hidSupp hunt⟩
                        · exact hpres k (by omega)
          · sym =>
              fsteps_nogrp
              fstep
              fsteps_nogrp
              fstep
              fsteps_nogrp
              ftactic =>
                refine wp_call_of_spec _ _ (hUnt
                  (cnf, BitVec.setWidth 64 (offsWs[(ci * 4#64).toNat / 4]'hciLoad),
                    work + 196608#64, ()) ml _ X
                  ⟨cs, suppWs, nv,
                    array (t := i32) cert certs ⋆ array (t := i32) work outWs ⋆
                      array (t := i32) (work + 65536#64) offsWs ⋆
                      array (t := i32) (work + 131072#64) ordWs ⋆
                      array (t := i32) (work + 262144#64) permWs ⋆
                      array (t := i32) (work + 327680#64) markWs' ⋆
                      array (t := i32) (work + 393216#64) seenWs ⋆ R,
                    by framecalc, by rw [hcOffEq]; exact hciLk.1,
                    by rw [hcOffEq]; exact hciLk.2.1,
                    by rw [hcOffEq]; exact hciLk.2.2.1,
                    by omega, by omega, by omega, ?_⟩)
                intro r hr01 hrOk
                sym =>
                  fsteps
                  · tactic => exact fail0 markWs' ml hmlen hmz hml
                  · tactic => omega
                  · tactic =>
                      have hr1 : r = 1#64 := by rcases hr01 with rfl | rfl; exact absurd rfl hc; rfl
                      have hunt := hrOk hr1
                      rw [hcOffEq] at hunt
                      refine ⟨markWs', hmlen, htpLe, by omega, hmz, fun k hk => ?_, hml⟩
                      rw [hci1] at hk
                      by_cases hkci : k = ci.toNat
                      · subst hkci
                        rw [hciLk.2.2.2.2]
                        exact ⟨decodeClauseAt cs (offsWs.getD ci.toNat 0#32).toNat, hciLk.2.2.2.1,
                          untouched_clause_subsumes_self hciLk.2.2.1 hidSupp hunt⟩
                      · exact hpres k (by omega)
        · sym =>
            fsteps
            · tactic => exact fail0 markWs' ml hmlen hmz hml
            · tactic =>
                have hciEq : ci.toNat = nCls.toNat := by omega
                refine hQ 1#64 markWs' ml hmlen (Or.inr rfl) hmz hml (fun _ c hc => ?_)
                obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
                have hkLt : k < ci.toNat := by rw [hciEq, ← hF0Len]; exact hk
                have hget : F0.getD k [] = F0[k]'hk := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
                rw [← hget]
                exact hpres k hkLt

/-! ## 2. `vsb1_check_ord_prefix` -/

private def OrdPrefixAt (permFn : Nat → Nat) (ordList : List Nat) (q : Nat)
    (pairs : List (Nat × Nat)) : Prop :=
  q ≤ ordList.length ∧
  ∀ tail, OrdPrefixPairs permFn (ordList.drop q) tail →
    OrdPrefixPairs permFn ordList (pairs ++ tail)

private theorem ordPrefixAt_zero (permFn : Nat → Nat) (ordList : List Nat) :
    OrdPrefixAt permFn ordList 0 [] :=
  ⟨Nat.zero_le _, fun _ h => by simpa using h⟩

private theorem ordPrefixAt_skip {permFn : Nat → Nat} {ordList : List Nat} {q : Nat}
    {pairs : List (Nat × Nat)} (h : OrdPrefixAt permFn ordList q pairs)
    (hq : q < ordList.length) (hfix : permFn (ordList[q]'hq) = 2 * (ordList[q]'hq)) :
    OrdPrefixAt permFn ordList (q + 1) pairs := by
  refine ⟨by omega, fun tail htail => h.2 tail ?_⟩
  rw [List.drop_eq_getElem_cons hq]
  exact .skip hfix htail

private theorem ordPrefixAt_take {permFn : Nat → Nat} {ordList : List Nat} {idx : Nat}
    {pairs : List (Nat × Nat)} (h : OrdPrefixAt permFn ordList idx pairs)
    (hidx : idx < ordList.length) :
    let u := ordList[idx]'hidx
    OrdPrefixAt permFn ordList (idx + 1) (pairs ++ [(u, permFn u)]) := by
  refine ⟨by omega, fun tail htail => ?_⟩
  rw [List.append_assoc]
  apply h.2
  rw [List.drop_eq_getElem_cons hidx]
  exact .take htail

private theorem ordPrefixAt_finish {permFn : Nat → Nat} {ordList : List Nat} {q : Nat}
    {pairs : List (Nat × Nat)} (h : OrdPrefixAt permFn ordList q pairs) :
    OrdPrefixPairs permFn ordList pairs := by
  simpa using h.2 [] (.done (ordList.drop q))

private theorem decodeSbpPairs_snoc (ordWs certs permWs : List (BitVec 32)) (ipos t : Nat)
    (ht : ipos + t < certs.length) :
    decodeSbpPairs ordWs certs permWs ipos (t + 1) =
      decodeSbpPairs ordWs certs permWs ipos t ++
        [let u := (ordWs.getD (certs[ipos + t]'ht).toNat 0#32).toNat
         (u, (permWs.getD u 0#32).toNat)] := by
  unfold decodeSbpPairs
  rw [slice32_snoc certs ipos t ht, List.map_append, List.map_cons, List.map_nil]

public theorem vsb1_check_ord_prefix_wp (Γ : Env) :
    ∀ xs m Q X, vsb1CheckOrdPrefixSpec xs m Q X →
      Func.wp Γ vsb1_check_ord_prefix_body xs m Q X := by
  rintro ⟨ordArr, nOrd, cert, ipos, sbpLen, supp, ⟨⟩⟩ mem Q X
    ⟨ordWs, certs, suppWs, permWs, nv, R, hm, hordLen, hcertLen, hsuppLen, hpermLen,
      hfOrd, hfCert, hfSupp, hordBnd, hidSupp, hQ⟩
  let permFn : Nat → Nat := fun v => (permWs.getD v 0#32).toNat
  let ordList : List Nat := (ordWs.take nOrd.toNat).map BitVec.toNat
  have hordListLen : ordList.length = nOrd.toNat := by
    simp [ordList, List.length_take, Nat.min_eq_left hordLen]
  have hordElem : ∀ k (hk : k < ordList.length),
      ordList[k]'hk = (ordWs.getD k 0#32).toNat := by
    intro k hk
    have hkN : k < nOrd.toNat := by rw [← hordListLen]; exact hk
    dsimp only [ordList]
    rw [List.getElem_map, List.getElem_take, getElem_eq_getD_u32 ordWs k (by omega)]
  unfold Func.wp vsb1_check_ord_prefix_body
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl rfl
    · tactic => intro h; exact absurd h (by decide)
    · tactic => exact Or.inl rfl
    · tactic => intro h; exact absurd h (by decide)
    · ftactic =>
        have hsbpNe0 : ¬ sbpLen = 0#64 := ‹_›
        have hsbpLe : ¬ nOrd.toNat < sbpLen.toNat := hc
        have hsbpPos : 1 ≤ sbpLen.toNat := by
          refine Classical.byContradiction fun h0 => hsbpNe0 ?_
          apply BitVec.eq_of_toNat_eq
          rw [show (0#64).toNat = 0 from rfl]; omega
        refine wp_loop_inv (ts := [i64, i64])
          (fun (q, t, ()) ml => ml = mem ∧
            t.toNat ≤ sbpLen.toNat ∧
            q.toNat ≤ nOrd.toNat ∧
            (∀ idx ∈ slice32 certs ipos.toNat t.toNat, idx.toNat < nOrd.toNat) ∧
            OrdPrefixAt permFn ordList q.toNat
              (decodeSbpPairs ordWs certs permWs ipos.toNat t.toNat))
          (fun (_, t, ()) _ => sbpLen.toNat - t.toNat)
          (fun J hJ => ?_) (fun J (q, t, ()) ml ht ih => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ h => by simp [slice32] at h,
                ordPrefixAt_zero permFn ordList⟩
        · rcases ht with ⟨rfl, htLe, hqLe, hidxBnd, hpref⟩
          by_cases htLt : t.toNat < sbpLen.toNat
          · have hidxCert : ((ipos + t) * 4#64).toNat / 4 = ipos.toNat + t.toNat :=
              idx32_add_bv ipos t (by omega)
            have hloadCert : ((ipos + t) * 4#64).toNat / 4 < certs.length := by
              rw [hidxCert]; omega
            have ht1 : (t + 1).toNat = t.toNat + 1 := by bv_omega
            sym =>
              fsteps_nogrp
              · tactic => exact Or.inl rfl
              · tactic => intro h; exact absurd h (by decide)
              · tactic => exact Or.inl rfl
              · tactic => intro h; exact absurd h (by decide)
              · ftactic =>
                  have hidxCertN : (ipos.toNat + t.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                      ipos.toNat + t.toNat := by omega
                  have hqLeIdx0 : ¬ (certs[(ipos.toNat + t.toNat) % 2 ^ 64 *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidxCertN]; omega)).toNat % 2 ^ 64 <
                      q.toNat := ‹_›
                  have hidxLtN0 := hc
                  simp only [getElem_eq_getD_u32, bv32_toNat_mod64, hidxCertN] at hqLeIdx0 hidxLtN0
                  let idxNat := (certs.getD (ipos.toNat + t.toNat) 0#32).toNat
                  have hqLeIdx : q.toNat ≤ idxNat := by dsimp only [idxNat]; omega
                  have hidxLtN : idxNat < nOrd.toNat := by dsimp only [idxNat]; omega
                  refine wp_loop_inv (ts := [i64])
                    (fun (q', ()) mlQ => mlQ = ml ∧ q'.toNat ≤ idxNat ∧
                      OrdPrefixAt permFn ordList q'.toNat
                        (decodeSbpPairs ordWs certs permWs ipos.toNat t.toNat))
                    (fun (q', ()) _ => idxNat - q'.toNat)
                    (fun Jq hJq => ?_) (fun Jq (q', ()) mlQ hqLoop ihQ => ?_)
                  · sym =>
                      fsteps
                      tactic => exact ⟨rfl, hqLeIdx, hpref⟩
                  · rcases hqLoop with ⟨rfl, hq'Le, hpref'⟩
                    by_cases hq'Lt : q'.toNat < idxNat
                    · have hq'CondB :
                          q'.toNat < (certs[((ipos + t) * 4#64).toNat / 4]'hloadCert).toNat %
                            2 ^ 64 := by
                        rw [getElem_idx_eq_getD certs hloadCert (by omega) hidxCert,
                          bv32_toNat_mod64]
                        exact hq'Lt
                      have hq'Idx : (q' * 4#64).toNat / 4 = q'.toNat := idx32_bv q' (by omega)
                      have hloadOrdQ : (q' * 4#64).toNat / 4 < ordWs.length := by
                        rw [hq'Idx]; omega
                      have hvQ : (ordWs[(q' * 4#64).toNat / 4]'hloadOrdQ).toNat < nv := by
                        rw [getElem_idx_eq_getD ordWs hloadOrdQ (by omega) hq'Idx]
                        exact hordBnd q'.toNat (by omega)
                      have hloadSuppQ :
                          ((BitVec.setWidth 64 (ordWs[(q' * 4#64).toNat / 4]'hloadOrdQ)) *
                            4#64).toNat / 4 < suppWs.length := by
                        rw [idx32_bv _ (by rw [bv_setWidth64_toNat]; omega), bv_setWidth64_toNat]
                        omega
                      have hq'1 : (q' + 1).toNat = q'.toNat + 1 := by bv_omega
                      sym =>
                        fsteps
                        · tactic => exact Or.inl rfl
                        · tactic => intro h; exact absurd h (by decide)
                        · tactic => omega
                        · tactic =>
                            have hsuppZ := hc
                            have hq'IdxN : q'.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = q'.toNat :=
                              idx32_nat q'.toNat (by omega)
                            simp only [getElem_eq_getD_u32, hq'IdxN] at hsuppZ
                            have hq'InOrd : q'.toNat < ordList.length := by
                              rw [hordListLen]; omega
                            have hfix : permFn (ordList[q'.toNat]'hq'InOrd) =
                                2 * (ordList[q'.toNat]'hq'InOrd) := by
                              rw [hordElem q'.toNat hq'InOrd]
                              exact hidSupp _ (hordBnd q'.toNat (by omega)) hsuppZ
                            exact ⟨rfl, by omega, hq'1 ▸ ordPrefixAt_skip hpref' hq'InOrd hfix⟩
                    · have hq'Eq : q'.toNat = idxNat := by omega
                      let idxBv := BitVec.setWidth 64
                        (certs[((ipos + t) * 4#64).toNat / 4]'hloadCert)
                      have hidxBvNat : idxBv.toNat = idxNat := by
                        dsimp only [idxBv, idxNat]
                        rw [bv_setWidth64_toNat,
                          getElem_idx_eq_getD certs hloadCert (by omega) hidxCert]
                      have hidxOrd : (idxBv * 4#64).toNat / 4 = idxNat := by
                        rw [idx32_bv idxBv (by rw [hidxBvNat]; omega), hidxBvNat]
                      have hloadOrdI : (idxBv * 4#64).toNat / 4 < ordWs.length := by
                        rw [hidxOrd]; omega
                      have hvI : (ordWs[(idxBv * 4#64).toNat / 4]'hloadOrdI).toNat < nv := by
                        rw [getElem_idx_eq_getD ordWs hloadOrdI (by omega) hidxOrd]
                        exact hordBnd idxNat hidxLtN
                      have hloadSuppI :
                          ((BitVec.setWidth 64 (ordWs[(idxBv * 4#64).toNat / 4]'hloadOrdI)) *
                            4#64).toNat / 4 < suppWs.length := by
                        rw [idx32_bv _ (by rw [bv_setWidth64_toNat]; omega), bv_setWidth64_toNat]
                        omega
                      have hidx1 : (idxBv + 1).toNat = idxNat + 1 := by
                        rw [BitVec.toNat_add, hidxBvNat, show (1 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      sym =>
                        fsteps
                        · tactic => exact Or.inl rfl
                        · tactic => intro h; exact absurd h (by decide)
                        · tactic => omega
                        · tactic =>
                            have hidxInOrd : idxNat < ordList.length := by
                              rw [hordListLen]; exact hidxLtN
                            have hprefIdx : OrdPrefixAt permFn ordList idxNat
                                (decodeSbpPairs ordWs certs permWs ipos.toNat t.toNat) :=
                              hq'Eq ▸ hpref'
                            have htake := ordPrefixAt_take hprefIdx hidxInOrd
                            rw [hordElem idxNat hidxInOrd] at htake
                            have hcertIn : ipos.toNat + t.toNat < certs.length := by omega
                            have hsnoc := decodeSbpPairs_snoc ordWs certs permWs ipos.toNat
                              t.toNat hcertIn
                            rw [getElem_eq_getD_u32 certs _ hcertIn] at hsnoc
                            dsimp only [idxBv] at hidx1
                            refine ⟨rfl, by omega, by omega, fun x hx => ?_, ?_⟩
                            · rw [ht1, slice32_snoc certs ipos.toNat t.toNat hcertIn,
                                List.mem_append] at hx
                              rcases hx with hx1 | hx2
                              · exact hidxBnd x hx1
                              · rw [List.mem_singleton] at hx2; subst hx2
                                rw [getElem_eq_getD_u32 certs _ hcertIn]; exact hidxLtN
                            · rw [hidx1, ht1, hsnoc]; exact htake
          · sym =>
              fsteps
              · tactic => exact Or.inr rfl
              · tactic =>
                  intro _
                  have htEq : t.toNat = sbpLen.toNat := by omega
                  exact ⟨hsbpPos, by omega, htEq ▸ hidxBnd, ordPrefixAt_finish (htEq ▸ hpref)⟩

/-! ## 3. `vsb1_emit_sbp` -/

private theorem decodeClauseAt_congr_ge_s {ws1 ws2 : List (BitVec 32)} {pos posEnd : Nat}
    (hp : pos < posEnd) (hb : pos + 1 + (ws1.getD pos 0#32).toNat ≤ posEnd)
    (hle1 : posEnd ≤ ws1.length) (hle2 : posEnd ≤ ws2.length)
    (heq : ∀ k, pos ≤ k → k < posEnd → ws1.getD k 0#32 = ws2.getD k 0#32) :
    decodeClauseAt ws1 pos = decodeClauseAt ws2 pos := by
  have hlen : ws1.getD pos 0#32 = ws2.getD pos 0#32 := heq pos (Nat.le_refl _) hp
  unfold decodeClauseAt
  rw [← hlen]
  congr 1
  apply List.ext_getElem
  · simp only [slice32, List.length_take, List.length_drop]
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
  · intro j hj1 hj2
    have hjLt : j < (ws1.getD pos 0#32).toNat := by
      simp only [slice32, List.length_take, List.length_drop] at hj1; omega
    rw [slice32_getElem ws1 (pos + 1) _ j hj1,
      slice32_getElem ws2 (pos + 1) _ j hj2,
      getElem_eq_getD_u32 ws1 (pos + 1 + j) (by omega),
      getElem_eq_getD_u32 ws2 (pos + 1 + j) (by omega)]
    exact heq (pos + 1 + j) (by omega) (by omega)

private theorem scanClausesRel_congr_ge_s {ws1 ws2 : List (BitVec 32)} {twoNv pos posEnd : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)}
    (h : ScanClausesRel ws1 twoNv pos posEnd offs cls)
    (hle2 : posEnd ≤ ws2.length)
    (heq : ∀ k, pos ≤ k → k < posEnd → ws1.getD k 0#32 = ws2.getD k 0#32) :
    ScanClausesRel ws2 twoNv pos posEnd offs cls := by
  induction h with
  | nil p => exact .nil p
  | @cons p pEnd os cs hp hlen hp32 hlits hrest ih =>
    have hb_rest := scanClausesRel_bounds hlen hrest
    have hpLt : p < pEnd := by omega
    have hlenLe : p + 1 + (ws1.getD p 0#32).toNat ≤ pEnd := by omega
    have hgetEq : ws2.getD p 0#32 = ws1.getD p 0#32 := (heq p (Nat.le_refl _) hpLt).symm
    have hdecEq : decodeClauseAt ws2 p = decodeClauseAt ws1 p :=
      (decodeClauseAt_congr_ge_s hpLt hlenLe hb_rest.2.1 hle2 heq).symm
    rw [← hdecEq]
    refine .cons (by omega) (by rw [hgetEq]; omega) hp32
      (by rw [hdecEq]; exact hlits)
      (by rw [hgetEq]; exact ih hle2 (fun k hk1 hk2 => heq k (by omega) hk2))

private theorem scanClausesRel_snoc2 {ws : List (BitVec 32)} {twoNv p : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)} (a b : BitVec 32)
    (h : ScanClausesRel ws twoNv 4 p offs cls)
    (hp4 : 4 ≤ p) (hfit : p + 3 ≤ ws.length) (hwlen : ws.length ≤ 16384)
    (ha : a.toNat < twoNv) (hb : b.toNat < twoNv) :
    let ws' := ((ws.set p 2#32).set (p + 1) a).set (p + 2) b
    ws'.take 4 = ws.take 4 ∧
    ScanClausesRel ws' twoNv 4 (p + 3) (offs ++ [BitVec.ofNat 32 p])
      (cls ++ [[a.toNat, b.toNat]]) := by
  let ws' := ((ws.set p 2#32).set (p + 1) a).set (p + 2) b
  have hws'L : ws'.length = ws.length := by
    dsimp only [ws']; simp only [List.length_set]
  have h1L : (ws.set p 2#32).length = ws.length := List.length_set
  have h2L : ((ws.set p 2#32).set (p + 1) a).length = ws.length := by
    simp only [List.length_set]
  have htkP : ws'.take p = ws.take p := by
    dsimp only [ws']
    rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega),
      List.take_set_of_le (Nat.le_refl _)]
  have htk4 : ws'.take 4 = ws.take 4 := by
    dsimp only [ws']
    rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega),
      List.take_set_of_le hp4]
  have hhdr : ws'.getD p 0#32 = 2#32 := by
    dsimp only [ws']
    rw [getD_set_ne _ _ _ (by omega), getD_set_ne _ _ _ (by omega),
      getD_set_self _ _ _ _ (by omega)]
  have hsl : slice32 ws' (p + 1) 2 = [a, b] := by
    apply List.ext_getElem
    · simp only [slice32, List.length_take, List.length_drop, hws'L, List.length_cons,
        List.length_nil]
      omega
    · intro j hj1 hj2
      have hjLt : j < 2 := by simpa using hj2
      rw [slice32_getElem ws' (p + 1) 2 j hj1,
        getElem_eq_getD_u32 ws' _ (by rw [hws'L]; omega)]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · dsimp only [ws']
        rw [getD_set_ne _ _ _ (by omega), getD_set_self _ _ _ _ (by omega)]; rfl
      · dsimp only [ws']
        rw [getD_set_self _ _ _ _ (by omega)]; rfl
  have hbnd : ∀ l ∈ ([a, b] : List (BitVec 32)).map BitVec.toNat, l < twoNv := by
    intro l hl; simp at hl; rcases hl with rfl | rfl <;> assumption
  have hsn := scanClausesRel_snoc (lits := [a, b]) h (by omega)
    (show 2 < 2 ^ 32 by decide) (by rw [hws'L]; exact hfit) htkP hhdr hsl hbnd
  exact ⟨htk4, hsn⟩

private theorem scanClausesRel_snoc3 {ws : List (BitVec 32)} {twoNv p : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)} (a b c : BitVec 32)
    (h : ScanClausesRel ws twoNv 4 p offs cls)
    (hp4 : 4 ≤ p) (hfit : p + 4 ≤ ws.length) (hwlen : ws.length ≤ 16384)
    (ha : a.toNat < twoNv) (hb : b.toNat < twoNv) (hc : c.toNat < twoNv) :
    let ws' := (((ws.set p 3#32).set (p + 1) a).set (p + 2) b).set (p + 3) c
    ws'.take 4 = ws.take 4 ∧
    ScanClausesRel ws' twoNv 4 (p + 4) (offs ++ [BitVec.ofNat 32 p])
      (cls ++ [[a.toNat, b.toNat, c.toNat]]) := by
  let ws' := (((ws.set p 3#32).set (p + 1) a).set (p + 2) b).set (p + 3) c
  have hws'L : ws'.length = ws.length := by
    dsimp only [ws']; simp only [List.length_set]
  have h1L : (ws.set p 3#32).length = ws.length := List.length_set
  have h2L : ((ws.set p 3#32).set (p + 1) a).length = ws.length := by
    simp only [List.length_set]
  have h3L : (((ws.set p 3#32).set (p + 1) a).set (p + 2) b).length = ws.length := by
    simp only [List.length_set]
  have htkP : ws'.take p = ws.take p := by
    dsimp only [ws']
    rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega),
      List.take_set_of_le (by omega), List.take_set_of_le (Nat.le_refl _)]
  have htk4 : ws'.take 4 = ws.take 4 := by
    dsimp only [ws']
    rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega),
      List.take_set_of_le (by omega), List.take_set_of_le hp4]
  have hhdr : ws'.getD p 0#32 = 3#32 := by
    dsimp only [ws']
    rw [getD_set_ne _ _ _ (by omega), getD_set_ne _ _ _ (by omega),
      getD_set_ne _ _ _ (by omega), getD_set_self _ _ _ _ (by omega)]
  have hsl : slice32 ws' (p + 1) 3 = [a, b, c] := by
    apply List.ext_getElem
    · simp only [slice32, List.length_take, List.length_drop, hws'L, List.length_cons,
        List.length_nil]
      omega
    · intro j hj1 hj2
      have hjLt : j < 3 := by simpa using hj2
      rw [slice32_getElem ws' (p + 1) 3 j hj1,
        getElem_eq_getD_u32 ws' _ (by rw [hws'L]; omega)]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · dsimp only [ws']
        rw [getD_set_ne _ _ _ (by omega), getD_set_ne _ _ _ (by omega),
          getD_set_self _ _ _ _ (by omega)]; rfl
      · dsimp only [ws']
        rw [getD_set_ne _ _ _ (by omega), getD_set_self _ _ _ _ (by omega)]; rfl
      · dsimp only [ws']
        rw [getD_set_self _ _ _ _ (by omega)]; rfl
  have hbnd : ∀ l ∈ ([a, b, c] : List (BitVec 32)).map BitVec.toNat, l < twoNv := by
    intro l hl; simp at hl; rcases hl with rfl | rfl | rfl <;> assumption
  have hsn := scanClausesRel_snoc (lits := [a, b, c]) h (by omega)
    (show 3 < 2 ^ 32 by decide) (by rw [hws'L]; exact hfit) htkP hhdr hsl hbnd
  exact ⟨htk4, hsn⟩

private theorem bv32_shl1_toNat (u : BitVec 32) (hu : u.toNat < 2 ^ 30) :
    (u <<< (1 : BitVec 32)).toNat = 2 * u.toNat := by
  change (u <<< (1 : BitVec 32).toNat).toNat = 2 * u.toNat
  rw [BitVec.toNat_shiftLeft, show (1 : BitVec 32).toNat = 1 from rfl, Nat.shiftLeft_eq]
  omega

private theorem bv32_shl1_or1_toNat (u : BitVec 32) (hu : u.toNat < 2 ^ 30) :
    ((u <<< (1 : BitVec 32)) ||| 1#32).toNat = 2 * u.toNat + 1 := by
  have hsh := bv32_shl1_toNat u hu
  rw [BitVec.toNat_or, hsh]
  change (2 * u.toNat) ||| 1 = 2 * u.toNat + 1
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h1 : 1 / 2 = 0 := by decide
    rw [h1, Nat.zero_testBit, Bool.or_false]
    congr 1
    omega

private theorem decodeSbpPairs_cons (ordWs certs permWs : List (BitVec 32)) (pos len : Nat)
    (hlen : 1 ≤ len) (hfit : pos + len ≤ certs.length) :
    decodeSbpPairs ordWs certs permWs pos len =
      (let u := (ordWs.getD (certs.getD pos 0#32).toNat 0#32).toNat
       (u, (permWs.getD u 0#32).toNat)) ::
        decodeSbpPairs ordWs certs permWs (pos + 1) (len - 1) := by
  unfold decodeSbpPairs slice32
  have hposLt : pos < certs.length := by omega
  rw [List.drop_eq_getElem_cons hposLt]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : len ≠ 0) with ⟨k, rfl⟩
  simp only [List.take_succ_cons, List.map_cons,
    getElem_eq_getD_u32 certs pos hposLt]
  rfl

private theorem sbpAuxCount_decode (ordWs certs permWs : List (BitVec 32)) (ipos sbpLen : Nat)
    (h1 : 1 ≤ sbpLen) (hfit : ipos + sbpLen ≤ certs.length) :
    sbpAuxCount (decodeSbpPairs ordWs certs permWs ipos sbpLen) = sbpLen - 1 := by
  rw [decodeSbpPairs_cons ordWs certs permWs ipos sbpLen h1 hfit]
  unfold sbpAuxCount decodeSbpPairs slice32
  simp only [List.length_map, List.length_take, List.length_drop]
  omega

private theorem bv64_add_toNat_s (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_sub1_toNat_s (a : BitVec 64) (h : 1 ≤ a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by change 1 ≤ a.toNat; exact h)]; rfl

private theorem emit_sbp_mid_t1 {wsT : List (BitVec 32)} {newMv wpos auxNat : Nat}
    {offsT : List (BitVec 32)} {Femit : List (List Nat)}
    (prevU prevL auxBv : BitVec 32)
    (hwsTLen : wsT.length = 16384) (hw4 : 4 ≤ wpos) (hwFit6 : wpos + 6 ≤ 16384)
    (hnewMv : newMv ≤ 65536)
    (hprevU : prevU.toNat < newMv) (hprevL : prevL.toNat < 2 * newMv)
    (hauxLt : auxNat < newMv)
    (hposY : (auxBv <<< (1 : BitVec 32)).toNat = 2 * auxNat)
    (hscanT : ScanClausesRel wsT (2 * newMv) 4 wpos offsT Femit)
    {pk6 : List (BitVec 32)}
    (hpk6 : pk6 =
      (((((wsT.set wpos 2#32).set (wpos + 1) prevL).set (wpos + 2)
        (auxBv <<< (1 : BitVec 32))).set (wpos + 3) 2#32).set (wpos + 4)
        ((prevU <<< (1 : BitVec 32)) ||| 1#32)).set (wpos + 5)
        (auxBv <<< (1 : BitVec 32))) :
    pk6.take 4 = wsT.take 4 ∧
    ScanClausesRel pk6 (2 * newMv) 4 (wpos + 6)
      ((offsT ++ [BitVec.ofNat 32 wpos]) ++ [BitVec.ofNat 32 (wpos + 3)])
      ((Femit ++ [[prevL.toNat, 2 * auxNat]]) ++ [[2 * prevU.toNat + 1, 2 * auxNat]]) := by
  let s3 := ((wsT.set wpos 2#32).set (wpos + 1) prevL).set (wpos + 2) (auxBv <<< (1 : BitVec 32))
  have hs3L : s3.length = 16384 := by dsimp only [s3]; simp [hwsTLen]
  have hsn1 := scanClausesRel_snoc2 prevL (auxBv <<< (1 : BitVec 32))
    hscanT hw4 (by omega) (by omega) hprevL (by rw [hposY]; omega)
  change s3.take 4 = _ ∧ ScanClausesRel s3 _ _ _ _ _ at hsn1
  rw [hposY] at hsn1
  have hsn2 := scanClausesRel_snoc2 ((prevU <<< (1 : BitVec 32)) ||| 1#32)
    (auxBv <<< (1 : BitVec 32)) hsn1.2 (by omega) (by omega) (by omega)
    (by rw [bv32_shl1_or1_toNat prevU (by omega)]; omega) (by rw [hposY]; omega)
  have hpkEq : pk6 = ((s3.set (wpos + 3) 2#32).set (wpos + 3 + 1)
      ((prevU <<< (1 : BitVec 32)) ||| 1#32)).set (wpos + 3 + 2)
      (auxBv <<< (1 : BitVec 32)) := hpk6
  rw [← hpkEq, bv32_shl1_or1_toNat prevU (by omega), hposY,
    show wpos + 3 + 3 = wpos + 6 by omega] at hsn2
  exact ⟨hsn2.1.trans hsn1.1, hsn2.2⟩

private theorem emit_sbp_mid_tge2 {wsT : List (BitVec 32)} {newMv wpos auxNat prevY : Nat}
    {offsT : List (BitVec 32)} {Femit : List (List Nat)}
    (prevU prevL auxBv pny : BitVec 32)
    (hwsTLen : wsT.length = 16384) (hw4 : 4 ≤ wpos) (hwFit8 : wpos + 8 ≤ 16384)
    (hnewMv : newMv ≤ 65536)
    (hprevU : prevU.toNat < newMv) (hprevL : prevL.toNat < 2 * newMv)
    (hauxLt : auxNat < newMv) (hpyLt : prevY < newMv)
    (hpny : pny.toNat = 2 * prevY + 1)
    (hposY : (auxBv <<< (1 : BitVec 32)).toNat = 2 * auxNat)
    (hscanT : ScanClausesRel wsT (2 * newMv) 4 wpos offsT Femit)
    {pk8 : List (BitVec 32)}
    (hpk8 : pk8 =
      (((((((wsT.set wpos 3#32).set (wpos + 1) pny).set (wpos + 2) prevL).set (wpos + 3)
        (auxBv <<< (1 : BitVec 32))).set (wpos + 4) 3#32).set (wpos + 5) pny).set (wpos + 6)
        ((prevU <<< (1 : BitVec 32)) ||| 1#32)).set (wpos + 7)
        (auxBv <<< (1 : BitVec 32))) :
    pk8.take 4 = wsT.take 4 ∧
    ScanClausesRel pk8 (2 * newMv) 4 (wpos + 8)
      ((offsT ++ [BitVec.ofNat 32 wpos]) ++ [BitVec.ofNat 32 (wpos + 4)])
      ((Femit ++ [[2 * prevY + 1, prevL.toNat, 2 * auxNat]]) ++
        [[2 * prevY + 1, 2 * prevU.toNat + 1, 2 * auxNat]]) := by
  let s4 := (((wsT.set wpos 3#32).set (wpos + 1) pny).set (wpos + 2) prevL).set (wpos + 3)
    (auxBv <<< (1 : BitVec 32))
  have hs4L : s4.length = 16384 := by dsimp only [s4]; simp [hwsTLen]
  have hsn1 := scanClausesRel_snoc3 pny prevL (auxBv <<< (1 : BitVec 32))
    hscanT hw4 (by omega) (by omega) (by rw [hpny]; omega) hprevL (by rw [hposY]; omega)
  change s4.take 4 = _ ∧ ScanClausesRel s4 _ _ _ _ _ at hsn1
  rw [hpny, hposY] at hsn1
  have hsn2 := scanClausesRel_snoc3 pny ((prevU <<< (1 : BitVec 32)) ||| 1#32)
    (auxBv <<< (1 : BitVec 32)) hsn1.2 (by omega) (by omega) (by omega)
    (by rw [hpny]; omega) (by rw [bv32_shl1_or1_toNat prevU (by omega)]; omega)
    (by rw [hposY]; omega)
  have hpkEq : pk8 = (((s4.set (wpos + 4) 3#32).set (wpos + 4 + 1) pny).set (wpos + 4 + 2)
      ((prevU <<< (1 : BitVec 32)) ||| 1#32)).set (wpos + 4 + 3)
      (auxBv <<< (1 : BitVec 32)) := hpk8
  rw [← hpkEq, hpny, bv32_shl1_or1_toNat prevU (by omega), hposY,
    show wpos + 4 + 4 = wpos + 8 by omega] at hsn2
  exact ⟨hsn2.1.trans hsn1.1, hsn2.2⟩

private theorem emit_sbp_tail_step (ordWs certs permWs : List (BitVec 32))
    (ipos sbpLen curMv tNat prevUNat prevLNat : Nat)
    (Femit : List (List Nat))
    (ht1Ge : 1 ≤ tNat) (htLt : tNat < sbpLen) (hcertLen : ipos + sbpLen ≤ certs.length) :
    let uVal := ordWs.getD (certs.getD (ipos + tNat) 0#32).toNat 0#32
    let lVal := permWs.getD uVal.toNat 0#32
    let auxNat := curMv + (tNat - 1)
    let Fmid := (Femit ++
      (if tNat = 1 then [[prevLNat, 2 * auxNat]]
       else [[2 * (curMv + (tNat - 2)) + 1, prevLNat, 2 * auxNat]])) ++
      (if tNat = 1 then [[2 * prevUNat + 1, 2 * auxNat]]
       else [[2 * (curMv + (tNat - 2)) + 1, 2 * prevUNat + 1, 2 * auxNat]])
    (Fmid ++ [[2 * auxNat + 1, 2 * uVal.toNat + 1, lVal.toNat]]) ++
      sbpTailClauses (curMv + ((tNat + 1) - 1)) uVal.toNat lVal.toNat
        (if tNat + 1 = 1 then none else some (curMv + ((tNat + 1) - 2)))
        (decodeSbpPairs ordWs certs permWs (ipos + (tNat + 1)) (sbpLen - (tNat + 1))) =
    Femit ++ sbpTailClauses (curMv + (tNat - 1)) prevUNat prevLNat
      (if tNat = 1 then none else some (curMv + (tNat - 2)))
      (decodeSbpPairs ordWs certs permWs (ipos + tNat) (sbpLen - tNat)) := by
  intro uVal lVal auxNat Fmid
  have hrem := decodeSbpPairs_cons ordWs certs permWs (ipos + tNat) (sbpLen - tNat)
    (by omega) (by omega)
  rw [hrem]
  dsimp only [Fmid, auxNat, uVal, lVal]
  by_cases ht1 : tNat = 1
  · subst ht1
    simp only [↓reduceIte, show ¬ (1 + 1 = 1) by decide,
      show 1 + 1 - 1 = 1 from rfl, show 1 + 1 - 2 = 0 from rfl,
      Nat.add_zero, sbpTailClauses,
      List.append_assoc, List.cons_append, List.nil_append,
      show ipos + 1 + 1 = ipos + (1 + 1) by omega,
      show sbpLen - 1 - 1 = sbpLen - (1 + 1) by omega]
  · have ht1Ne : tNat + 1 ≠ 1 := by omega
    simp only [ht1, ht1Ne, ↓reduceIte, sbpTailClauses,
      show curMv + (tNat - 1) + 1 = curMv + (tNat + 1 - 1) by omega,
      show curMv + (tNat + 1 - 2) = curMv + (tNat - 1) by omega,
      show ipos + tNat + 1 = ipos + (tNat + 1) by omega,
      show sbpLen - tNat - 1 = sbpLen - (tNat + 1) by omega,
      List.append_assoc, List.cons_append, List.nil_append]

private theorem emit_sbp_finalize_decoded
    {outWs wsT offsT pkMv pkNc pkW : List (BitVec 32)}
    {curMv tailLen wposNat : Nat} {sbpLen : BitVec 64}
    {Femit : List (List Nat)}
    (houtL : outWs.length = 16384) (hwsTLen : wsT.length = 16384)
    (hmagic : outWs.getD 0 0#32 = cnf1Magic)
    (hmvEq : curMv = (outWs.getD 1 0#32).toNat)
    (htailEq : tailLen = sbpLen.toNat - 1) (hsbp1 : 1 ≤ sbpLen.toNat)
    (hmvFit : curMv + tailLen ≤ 65536)
    (hncFit : (outWs.getD 2 0#32).toNat + 1 + tailLen * 3 ≤ 16384)
    (hw4 : 4 ≤ wposNat) (hwFitW : wposNat ≤ 16384)
    (htk4 : wsT.take 4 = outWs.take 4)
    (hoffsL : offsT.length = (outWs.getD 2 0#32).toNat + 1 + 3 * tailLen)
    (hscanT : ScanClausesRel wsT (2 * (curMv + tailLen)) 4 wposNat offsT Femit)
    (hpkMv : pkMv = wsT.set 1 (BitVec.setWidth 32
      (BitVec.setWidth 64 (outWs[1]'(by omega)) + (sbpLen - 1#64))))
    (hpkNc : pkNc = pkMv.set 2 (BitVec.setWidth 32
      (BitVec.setWidth 64 (outWs[2]'(by omega)) + 1#64 + (sbpLen - 1#64) * 3#64)))
    (hpkW : pkW = pkNc.set 3 (BitVec.setWidth 32 (BitVec.ofNat 64 wposNat))) :
    pkW.length = 16384 ∧ Cnf1Decoded pkW (curMv + tailLen) Femit := by
  have hpkMvL : pkMv.length = 16384 := by rw [hpkMv]; simp [hwsTLen]
  have hpkNcL : pkNc.length = 16384 := by rw [hpkNc]; simp [hpkMvL]
  have hpkWL : pkW.length = 16384 := by rw [hpkW]; simp [hpkNcL]
  have htailBv : (sbpLen - 1#64).toNat = tailLen := by
    rw [bv64_sub1_toNat_s sbpLen hsbp1, htailEq]
  have hscanEnd : ScanClausesRel pkW (2 * (curMv + tailLen)) 4 wposNat offsT Femit :=
    scanClausesRel_congr_ge_s hscanT (by omega) (fun k hk4 _ => by
      rw [hpkW, getD_set_ne _ _ _ (by omega), hpkNc, getD_set_ne _ _ _ (by omega),
        hpkMv, getD_set_ne _ _ _ (by omega)])
  have hget0 : pkW.getD 0 0#32 = cnf1Magic := by
    rw [hpkW, getD_set_ne _ _ _ (by decide), hpkNc, getD_set_ne _ _ _ (by decide),
      hpkMv, getD_set_ne _ _ _ (by decide)]
    have h0 : (wsT.take 4)[0]? = (outWs.take 4)[0]? := congrArg (·[0]?) htk4
    rw [List.getElem?_take_of_lt (by decide), List.getElem?_take_of_lt (by decide)] at h0
    simpa [List.getD_eq_getElem?_getD, h0] using hmagic
  have hget1 : (pkW.getD 1 0#32).toNat = curMv + tailLen := by
    rw [hpkW, getD_set_ne _ _ _ (by decide), hpkNc, getD_set_ne _ _ _ (by decide),
      hpkMv, getD_set_self _ _ _ _ (by omega), BitVec.toNat_setWidth, BitVec.toNat_add,
      bv_setWidth64_toNat, getElem_eq_getD_u32 outWs 1 (by omega), ← hmvEq, htailBv]
    omega
  have hget2 : (pkW.getD 2 0#32).toNat = (outWs.getD 2 0#32).toNat + 1 + 3 * tailLen := by
    rw [hpkW, getD_set_ne _ _ _ (by decide), hpkNc, getD_set_self _ _ _ _ (by omega)]
    have hm3 : ((sbpLen - 1#64) * 3#64).toNat = tailLen * 3 := by
      rw [BitVec.toNat_mul, htailBv, show (3#64).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, bv_setWidth64_toNat,
      getElem_eq_getD_u32 outWs 2 (by omega), hm3, show (1#64).toNat = 1 from rfl]
    omega
  have hget3 : (pkW.getD 3 0#32).toNat = wposNat := by
    rw [hpkW, getD_set_self _ _ _ _ (by omega), BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  refine ⟨hpkWL, by omega, hget0, hget1.symm, by omega, ?_, ?_, offsT, ?_, ?_⟩
  · rw [hget3]; exact hw4
  · rw [hget3, hpkWL]; exact hwFitW
  · rw [hget2, hoffsL]
  · rw [hget3]; exact scanClausesRel_take_self (by rw [hpkWL]; exact hwFitW) hscanEnd

private def EmitSbpLoopInv (outCnf ordArr cert permVar ipos sbpLen : BitVec 64)
    (outWs ordWs certs permWs : List (BitVec 32))
    (mv0 curMv curNc wpos0 : Nat) (Facc : List (List Nat)) (R : Mem 64 → Prop) :
    Tup Val [i64, i32, i32, i64] → Mem 64 → Prop :=
  fun (wpos, prevU, prevL, t, ()) ml =>
    ∃ (wsT offsT : List (BitVec 32)) (Femit : List (List Nat)),
      wsT.length = 16384 ∧
      1 ≤ t.toNat ∧ t.toNat ≤ sbpLen.toNat ∧
      4 ≤ wpos.toNat ∧
      wpos.toNat ≤ wpos0 + 3 + 12 * (t.toNat - 1) ∧
      offsT.length = curNc + 1 + 3 * (t.toNat - 1) ∧
      prevU.toNat < mv0 ∧ prevL.toNat < 2 * mv0 ∧
      wsT.take 4 = outWs.take 4 ∧
      ScanClausesRel wsT (2 * (curMv + (sbpLen.toNat - 1))) 4 wpos.toNat offsT Femit ∧
      Femit ++ sbpTailClauses (curMv + (t.toNat - 1)) prevU.toNat prevL.toNat
        (if t.toNat = 1 then none else some (curMv + (t.toNat - 2)))
        (decodeSbpPairs ordWs certs permWs (ipos.toNat + t.toNat)
          (sbpLen.toNat - t.toNat)) =
        Facc ++ sbpGenClauses curMv (decodeSbpPairs ordWs certs permWs ipos.toNat sbpLen.toNat) ∧
      (array (t := i32) outCnf wsT ⋆ array (t := i32) ordArr ordWs ⋆
        array (t := i32) cert certs ⋆ array (t := i32) permVar permWs ⋆ R) ml

private def EmitSbpMidInv (outCnf ordArr cert permVar wpos t : BitVec 64)
    (prevU prevL : BitVec 32) (wsT offsT ordWs certs permWs : List (BitVec 32))
    (curMv newMv : Nat) (Femit : List (List Nat)) (R : Mem 64 → Prop) :
    Tup Val [i64] → Mem 64 → Prop :=
  fun (wposMid, ()) mMid =>
    let auxNat := curMv + (t.toNat - 1)
    ∃ (wsMid offsMid : List (BitVec 32)) (Fmid : List (List Nat)),
      wsMid.length = 16384 ∧
      wposMid.toNat = wpos.toNat + (if t.toNat = 1 then 6 else 8) ∧
      offsMid.length = offsT.length + 2 ∧
      wsMid.take 4 = wsT.take 4 ∧
      ScanClausesRel wsMid (2 * newMv) 4 wposMid.toNat offsMid Fmid ∧
      Fmid = (Femit ++
        (if t.toNat = 1 then [[prevL.toNat, 2 * auxNat]]
         else [[2 * (curMv + (t.toNat - 2)) + 1, prevL.toNat, 2 * auxNat]])) ++
        (if t.toNat = 1 then [[2 * prevU.toNat + 1, 2 * auxNat]]
         else [[2 * (curMv + (t.toNat - 2)) + 1, 2 * prevU.toNat + 1, 2 * auxNat]]) ∧
      (array (t := i32) outCnf wsMid ⋆ array (t := i32) ordArr ordWs ⋆
        array (t := i32) cert certs ⋆ array (t := i32) permVar permWs ⋆ R) mMid

private theorem emit_sbp_lookup_pair {certs ordWs permWs : List (BitVec 32)}
    {idxBv : BitVec 64} {idxNat mv0 nOrd : Nat}
    (hidx : (idxBv * 4#64).toNat / 4 = idxNat)
    (hidxC : idxNat < certs.length) (hordL : nOrd ≤ ordWs.length) (hpermL : mv0 ≤ permWs.length)
    (hidxOrd : (certs.getD idxNat 0#32).toNat < nOrd)
    (hordBnd : ∀ i < nOrd, (ordWs.getD i 0#32).toNat < mv0)
    (hpermBnd : ∀ v < mv0, (permWs.getD v 0#32).toNat < 2 * mv0) :
    ∃ (hloadC : (idxBv * 4#64).toNat / 4 < certs.length)
      (hloadOrd : (certs[(idxBv * 4#64).toNat / 4]'hloadC).toNat < ordWs.length)
      (hloadPerm :
        (ordWs[(certs[(idxBv * 4#64).toNat / 4]'hloadC).toNat]'hloadOrd).toNat < permWs.length),
      (ordWs[(certs[(idxBv * 4#64).toNat / 4]'hloadC).toNat]'hloadOrd) =
        ordWs.getD (certs.getD idxNat 0#32).toNat 0#32 ∧
      (ordWs[(certs[(idxBv * 4#64).toNat / 4]'hloadC).toNat]'hloadOrd).toNat < mv0 ∧
      (permWs[(ordWs[(certs[(idxBv * 4#64).toNat / 4]'hloadC).toNat]'hloadOrd).toNat]'hloadPerm) =
        permWs.getD (ordWs.getD (certs.getD idxNat 0#32).toNat 0#32).toNat 0#32 ∧
      (permWs[(ordWs[(certs[(idxBv * 4#64).toNat / 4]'hloadC).toNat]'hloadOrd).toNat]'hloadPerm
        ).toNat < 2 * mv0 := by
  have hloadC : (idxBv * 4#64).toNat / 4 < certs.length := by rw [hidx]; exact hidxC
  have hloadOrd : (certs[(idxBv * 4#64).toNat / 4]'hloadC).toNat < ordWs.length := by
    rw [getElem_idx_eq_getD certs hloadC hidxC hidx]; omega
  have huEq : (ordWs[(certs[(idxBv * 4#64).toNat / 4]'hloadC).toNat]'hloadOrd) =
      ordWs.getD (certs.getD idxNat 0#32).toNat 0#32 := by
    rw [getElem_eq_getD_u32 ordWs _ hloadOrd, getElem_idx_eq_getD certs hloadC hidxC hidx]
  have huLt : (ordWs[(certs[(idxBv * 4#64).toNat / 4]'hloadC).toNat]'hloadOrd).toNat < mv0 := by
    rw [huEq]; exact hordBnd _ hidxOrd
  have hloadPerm :
      (ordWs[(certs[(idxBv * 4#64).toNat / 4]'hloadC).toNat]'hloadOrd).toNat < permWs.length := by
    omega
  have hlEq :
      (permWs[(ordWs[(certs[(idxBv * 4#64).toNat / 4]'hloadC).toNat]'hloadOrd).toNat]'hloadPerm) =
      permWs.getD (ordWs.getD (certs.getD idxNat 0#32).toNat 0#32).toNat 0#32 := by
    rw [getElem_eq_getD_u32 permWs _ hloadPerm, huEq]
  have hlLt :
      (permWs[(ordWs[(certs[(idxBv * 4#64).toNat / 4]'hloadC).toNat]'hloadOrd).toNat]'hloadPerm
        ).toNat < 2 * mv0 := by
    rw [hlEq]; exact hpermBnd _ (hordBnd _ hidxOrd)
  exact ⟨hloadC, hloadOrd, hloadPerm, huEq, huLt, hlEq, hlLt⟩

private theorem emit_sbp_idx_fit (wpos : BitVec 64) (ws : List (BitVec 32)) (k : Nat)
    (hk : wpos.toNat + k ≤ ws.length) (hws : ws.length ≤ 16384) :
    ∀ d < k,
      ((wpos + BitVec.ofNat 64 d) * 4#64).toNat / 4 = wpos.toNat + d ∧
      ((wpos + BitVec.ofNat 64 d) * 4#64).toNat / 4 < ws.length := by
  intro d hd
  have h1 : ((wpos + BitVec.ofNat 64 d) * 4#64).toNat / 4 = wpos.toNat + d := by
    rw [idx32_add_bv wpos (BitVec.ofNat 64 d)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨h1, by rw [h1]; omega⟩

private theorem emit_sbp_post_join_step
    {outCnf ordArr cert permVar ipos sbpLen wpos wposMid t : BitVec 64}
    {prevU prevL auxBv uBv lBv : BitVec 32}
    {outWs wsT wsMid offsT offsMid ordWs certs permWs pk1 pk2 pk3 pk4 : List (BitVec 32)}
    {mv0 curMv curNc wpos0 : Nat} {Facc Femit Fmid : List (List Nat)}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hcertLen : ipos.toNat + sbpLen.toNat ≤ certs.length)
    (hmvLe : mv0 ≤ curMv) (hmvFit : curMv + (sbpLen.toNat - 1) ≤ 65536)
    (hwFit : wpos0 + 3 + (sbpLen.toNat - 1) * 12 ≤ 16384)
    (ht1Ge : 1 ≤ t.toNat) (htLt : t.toNat < sbpLen.toNat) (hw4 : 4 ≤ wpos.toNat)
    (hwBnd : wpos.toNat ≤ wpos0 + 3 + 12 * (t.toNat - 1))
    (hoffsTLen : offsT.length = curNc + 1 + 3 * (t.toNat - 1))
    (htk4 : wsT.take 4 = outWs.take 4)
    (htailEq : Femit ++ sbpTailClauses (curMv + (t.toNat - 1)) prevU.toNat prevL.toNat
      (if t.toNat = 1 then none else some (curMv + (t.toNat - 2)))
      (decodeSbpPairs ordWs certs permWs (ipos.toNat + t.toNat) (sbpLen.toNat - t.toNat)) =
      Facc ++ sbpGenClauses curMv (decodeSbpPairs ordWs certs permWs ipos.toNat sbpLen.toNat))
    (hwsMidL : wsMid.length = 16384)
    (hwMidEq : wposMid.toNat = wpos.toNat + (if t.toNat = 1 then 6 else 8))
    (hoffsMidL : offsMid.length = offsT.length + 2)
    (htkMid : wsMid.take 4 = wsT.take 4)
    (hscanMid : ScanClausesRel wsMid (2 * (curMv + (sbpLen.toNat - 1))) 4 wposMid.toNat
      offsMid Fmid)
    (hFmidEq : Fmid = (Femit ++
      (if t.toNat = 1 then [[prevL.toNat, 2 * (curMv + (t.toNat - 1))]]
       else [[2 * (curMv + (t.toNat - 2)) + 1, prevL.toNat, 2 * (curMv + (t.toNat - 1))]])) ++
      (if t.toNat = 1 then [[2 * prevU.toNat + 1, 2 * (curMv + (t.toNat - 1))]]
       else [[2 * (curMv + (t.toNat - 2)) + 1, 2 * prevU.toNat + 1,
              2 * (curMv + (t.toNat - 1))]]))
    (huEq : uBv = ordWs.getD (certs.getD (ipos.toNat + t.toNat) 0#32).toNat 0#32)
    (hlEq : lBv = permWs.getD uBv.toNat 0#32)
    (huLt : uBv.toNat < mv0) (hlLt : lBv.toNat < 2 * mv0)
    (hnegYNat : ((auxBv <<< (1 : BitVec 32)) ||| 1#32).toNat = 2 * (curMv + (t.toNat - 1)) + 1)
    (ht1Step : (t + 1).toNat = t.toNat + 1)
    (hpk1 : pk1 = wsMid.set wposMid.toNat 3#32)
    (hpk2 : pk2 = pk1.set (wposMid.toNat + 1) ((auxBv <<< (1 : BitVec 32)) ||| 1#32))
    (hpk3 : pk3 = pk2.set (wposMid.toNat + 2) ((uBv <<< (1 : BitVec 32)) ||| 1#32))
    (hpk4 : pk4 = pk3.set (wposMid.toNat + 3) lBv)
    (hl1 : pk1.length = wsMid.length) (hl2 : pk2.length = pk1.length)
    (hl3 : pk3.length = pk2.length) (hl4 : pk4.length = pk3.length)
    (hmem4 : (array (t := i32) outCnf pk4 ⋆ array (t := i32) ordArr ordWs ⋆
      array (t := i32) cert certs ⋆ array (t := i32) permVar permWs ⋆ R) m4) :
    EmitSbpLoopInv outCnf ordArr cert permVar ipos sbpLen outWs ordWs certs permWs
      mv0 curMv curNc wpos0 Facc R (wposMid + 4, uBv, lBv, t + 1, ()) m4 := by
  have huValLt : uBv.toNat < curMv + (sbpLen.toNat - 1) := by omega
  have hlValLt : lBv.toNat < 2 * (curMv + (sbpLen.toNat - 1)) := by omega
  have hsn3 := scanClausesRel_snoc3
    ((auxBv <<< (1 : BitVec 32)) ||| 1#32) ((uBv <<< (1 : BitVec 32)) ||| 1#32) lBv
    hscanMid (by split at hwMidEq <;> omega)
    (by rw [hwsMidL]; split at hwMidEq <;> omega) (by split at hwMidEq <;> omega)
    (by rw [hnegYNat]; omega) (by rw [bv32_shl1_or1_toNat uBv (by omega)]; omega) hlValLt
  have hpk4Eq : pk4 = (((wsMid.set wposMid.toNat 3#32).set (wposMid.toNat + 1)
      ((auxBv <<< (1 : BitVec 32)) ||| 1#32)).set (wposMid.toNat + 2)
      ((uBv <<< (1 : BitVec 32)) ||| 1#32)).set (wposMid.toNat + 3) lBv := by
    rw [hpk4, hpk3, hpk2, hpk1]
  rw [← hpk4Eq, hnegYNat, bv32_shl1_or1_toNat uBv (by omega)] at hsn3
  have hwEndNat : (wposMid + 4).toNat = wposMid.toNat + 4 :=
    bv64_add_toNat_s wposMid 4
      (by show wposMid.toNat + 4 < 2 ^ 64; split at hwMidEq <;> omega)
  refine ⟨pk4, offsMid ++ [BitVec.ofNat 32 wposMid.toNat],
    Fmid ++ [[2 * (curMv + (t.toNat - 1)) + 1, 2 * uBv.toNat + 1, lBv.toNat]],
    by rw [hl4, hl3, hl2, hl1, hwsMidL], by omega, by omega,
    by rw [hwEndNat]; split at hwMidEq <;> omega,
    by rw [hwEndNat, ht1Step]; split at hwMidEq <;> omega,
    by rw [List.length_append, List.length_singleton, hoffsMidL, hoffsTLen, ht1Step]; omega,
    huLt, hlLt, hsn3.1.trans (htkMid.trans htk4), by rw [hwEndNat]; exact hsn3.2, ?_, hmem4⟩
  rw [← htailEq, hFmidEq, ht1Step, hlEq, huEq]
  exact emit_sbp_tail_step ordWs certs permWs ipos.toNat sbpLen.toNat
    curMv t.toNat prevU.toNat prevL.toNat Femit ht1Ge htLt hcertLen

private theorem emit_sbp_mid_t1_inv
    {outCnf ordArr cert permVar wpos t : BitVec 64} {prevU prevL auxBv : BitVec 32}
    {wsT offsT ordWs certs permWs pk1 pk2 pk3 pk4 pk5 pk6 : List (BitVec 32)}
    {mv0 curMv sbpLenNat : Nat} {Femit : List (List Nat)} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hwsTLen : wsT.length = 16384) (hw4 : 4 ≤ wpos.toNat) (hwFit6 : wpos.toNat + 6 ≤ 16384)
    (hmvLe : mv0 ≤ curMv) (hmvFit : curMv + (sbpLenNat - 1) ≤ 65536)
    (hprevU : prevU.toNat < mv0) (hprevL : prevL.toNat < 2 * mv0)
    (htLt : t.toNat < sbpLenNat) (htEq1 : t = 1#64)
    (hposYNat : (auxBv <<< (1 : BitVec 32)).toNat = 2 * (curMv + (t.toNat - 1)))
    (hscanT : ScanClausesRel wsT (2 * (curMv + (sbpLenNat - 1))) 4 wpos.toNat offsT Femit)
    (hpk1 : pk1 = wsT.set wpos.toNat 2#32)
    (hpk2 : pk2 = pk1.set (wpos.toNat + 1) prevL)
    (hpk3 : pk3 = pk2.set (wpos.toNat + 2) (auxBv <<< (1 : BitVec 32)))
    (hpk4 : pk4 = pk3.set (wpos.toNat + 3) 2#32)
    (hpk5 : pk5 = pk4.set (wpos.toNat + 4) ((prevU <<< (1 : BitVec 32)) ||| 1#32))
    (hpk6 : pk6 = pk5.set (wpos.toNat + 5) (auxBv <<< (1 : BitVec 32)))
    (hl1 : pk1.length = wsT.length) (hl2 : pk2.length = pk1.length)
    (hl3 : pk3.length = pk2.length) (hl4 : pk4.length = pk3.length)
    (hl5 : pk5.length = pk4.length) (hl6 : pk6.length = pk5.length)
    (hmem6 : (array (t := i32) outCnf pk6 ⋆ array (t := i32) ordArr ordWs ⋆
      array (t := i32) cert certs ⋆ array (t := i32) permVar permWs ⋆ R) m6) :
    EmitSbpMidInv outCnf ordArr cert permVar wpos t prevU prevL wsT offsT ordWs certs permWs
      curMv (curMv + (sbpLenNat - 1)) Femit R (wpos + 6, ()) m6 := by
  have htNat1 : t.toNat = 1 := by subst htEq1; rfl
  have hsnM := emit_sbp_mid_t1 prevU prevL auxBv hwsTLen hw4 hwFit6 hmvFit
    (by omega) (by omega) (by omega) hposYNat hscanT (pk6 := pk6)
    (by rw [hpk6, hpk5, hpk4, hpk3, hpk2, hpk1])
  have hw6 : (wpos + 6).toNat = wpos.toNat + 6 :=
    bv64_add_toNat_s wpos 6 (by show wpos.toNat + 6 < 2 ^ 64; omega)
  exact ⟨pk6,
    (offsT ++ [BitVec.ofNat 32 wpos.toNat]) ++ [BitVec.ofNat 32 (wpos.toNat + 3)],
    (Femit ++ [[prevL.toNat, 2 * (curMv + (t.toNat - 1))]]) ++
      [[2 * prevU.toNat + 1, 2 * (curMv + (t.toNat - 1))]],
    by rw [hl6, hl5, hl4, hl3, hl2, hl1, hwsTLen],
    by simp only [htNat1, ↓reduceIte]; exact hw6,
    by simp only [List.length_append, List.length_singleton],
    hsnM.1, by rw [hw6]; exact hsnM.2, by simp only [htNat1, ↓reduceIte], hmem6⟩

private theorem emit_sbp_mid_tge2_inv
    {outCnf ordArr cert permVar wpos t : BitVec 64} {prevU prevL auxBv : BitVec 32}
    {wsT offsT ordWs certs permWs pk1 pk2 pk3 pk4 pk5 pk6 pk7 pk8 : List (BitVec 32)}
    {mv0 curMv sbpLenNat : Nat} {Femit : List (List Nat)} {R : Mem 64 → Prop} {m8 : Mem 64}
    (hwsTLen : wsT.length = 16384) (hw4 : 4 ≤ wpos.toNat) (hwFit8 : wpos.toNat + 8 ≤ 16384)
    (hmvLe : mv0 ≤ curMv) (hmvFit : curMv + (sbpLenNat - 1) ≤ 65536)
    (hprevU : prevU.toNat < mv0) (hprevL : prevL.toNat < 2 * mv0)
    (htGe2 : 2 ≤ t.toNat) (htLt : t.toNat < sbpLenNat)
    (hauxNat : auxBv.toNat = curMv + (t.toNat - 1))
    (hposYNat : (auxBv <<< (1 : BitVec 32)).toNat = 2 * (curMv + (t.toNat - 1)))
    (hscanT : ScanClausesRel wsT (2 * (curMv + (sbpLenNat - 1))) 4 wpos.toNat offsT Femit)
    (hpk1 : pk1 = wsT.set wpos.toNat 3#32)
    (hpk2 : pk2 = pk1.set (wpos.toNat + 1) (((auxBv - 1#32) <<< (1 : BitVec 32)) ||| 1#32))
    (hpk3 : pk3 = pk2.set (wpos.toNat + 2) prevL)
    (hpk4 : pk4 = pk3.set (wpos.toNat + 3) (auxBv <<< (1 : BitVec 32)))
    (hpk5 : pk5 = pk4.set (wpos.toNat + 4) 3#32)
    (hpk6 : pk6 = pk5.set (wpos.toNat + 5) (((auxBv - 1#32) <<< (1 : BitVec 32)) ||| 1#32))
    (hpk7 : pk7 = pk6.set (wpos.toNat + 6) ((prevU <<< (1 : BitVec 32)) ||| 1#32))
    (hpk8 : pk8 = pk7.set (wpos.toNat + 7) (auxBv <<< (1 : BitVec 32)))
    (hl1 : pk1.length = wsT.length) (hl2 : pk2.length = pk1.length)
    (hl3 : pk3.length = pk2.length) (hl4 : pk4.length = pk3.length)
    (hl5 : pk5.length = pk4.length) (hl6 : pk6.length = pk5.length)
    (hl7 : pk7.length = pk6.length) (hl8 : pk8.length = pk7.length)
    (hmem8 : (array (t := i32) outCnf pk8 ⋆ array (t := i32) ordArr ordWs ⋆
      array (t := i32) cert certs ⋆ array (t := i32) permVar permWs ⋆ R) m8) :
    EmitSbpMidInv outCnf ordArr cert permVar wpos t prevU prevL wsT offsT ordWs certs permWs
      curMv (curMv + (sbpLenNat - 1)) Femit R (wpos + 8, ()) m8 := by
  let pny := ((auxBv - 1#32) <<< (1 : BitVec 32)) ||| 1#32
  have hprevYNat : pny.toNat = 2 * (curMv + (t.toNat - 2)) + 1 := by
    dsimp only [pny]
    have hsub1 : (auxBv - 1#32).toNat = curMv + (t.toNat - 2) := by
      have hge1 : 1 ≤ auxBv.toNat := by omega
      rw [BitVec.toNat_sub_of_le (by change 1 ≤ auxBv.toNat; exact hge1),
        hauxNat, show (1#32).toNat = 1 from rfl]; omega
    rw [bv32_shl1_or1_toNat (auxBv - 1#32) (by rw [hsub1]; omega), hsub1]
  have hsnM := emit_sbp_mid_tge2 prevU prevL auxBv pny hwsTLen hw4 hwFit8 hmvFit
    (by omega) (by omega) (by omega) (by omega) hprevYNat hposYNat hscanT (pk8 := pk8)
    (by rw [hpk8, hpk7, hpk6, hpk5, hpk4, hpk3, hpk2, hpk1])
  have hw8 : (wpos + 8).toNat = wpos.toNat + 8 :=
    bv64_add_toNat_s wpos 8 (by show wpos.toNat + 8 < 2 ^ 64; omega)
  have htNe1 : t.toNat ≠ 1 := by omega
  exact ⟨pk8,
    (offsT ++ [BitVec.ofNat 32 wpos.toNat]) ++ [BitVec.ofNat 32 (wpos.toNat + 4)],
    (Femit ++ [[2 * (curMv + (t.toNat - 2)) + 1, prevL.toNat, 2 * (curMv + (t.toNat - 1))]]) ++
      [[2 * (curMv + (t.toNat - 2)) + 1, 2 * prevU.toNat + 1, 2 * (curMv + (t.toNat - 1))]],
    by rw [hl8, hl7, hl6, hl5, hl4, hl3, hl2, hl1, hwsTLen],
    by simp only [htNe1, ↓reduceIte]; exact hw8,
    by simp only [List.length_append, List.length_singleton],
    hsnM.1, by rw [hw8]; exact hsnM.2, by simp only [htNe1, ↓reduceIte], hmem8⟩

public theorem vsb1_emit_sbp_wp (Γ : Env) :
    ∀ xs m Q X, vsb1EmitSbpSpec xs m Q X → Func.wp Γ vsb1_emit_sbp_body xs m Q X := by
  rintro ⟨outCnf, ordArr, cert, ipos, sbpLen, permVar, ⟨⟩⟩ mem Q X
    ⟨outWs, ordWs, certs, permWs, mv0, curMv, nOrd, Facc, R, hm,
      houtL, hordL, hpermL, hnOrd, hcertLen, hfCert, hsbp1, hmvLe, hmv8192,
      hdec, hordBnd, hpermBnd, hidxSlice, hQ⟩
  rcases hdec with ⟨_, hmagic, hmvEq, hmv28, htot4, htotLe, offs0, hoffs0Len, hscanTk⟩
  let curNc := (outWs.getD 2 0#32).toNat
  let wpos0 := (outWs.getD 3 0#32).toNat
  let tailLen := sbpLen.toNat - 1
  let newMv := curMv + tailLen
  let fullPairs := decodeSbpPairs ordWs certs permWs ipos.toNat sbpLen.toNat
  have hscan0 : ScanClausesRel outWs (2 * newMv) 4 wpos0 offs0 Facc :=
    scanClausesRel_mono_twoNv (by omega) (scanClausesRel_untake htotLe hscanTk)
  have hIdxAt : ∀ k < sbpLen.toNat, (certs.getD (ipos.toNat + k) 0#32).toNat < nOrd := by
    intro k hk
    have hltSl : k < (slice32 certs ipos.toNat sbpLen.toNat).length := by
      simp only [slice32, List.length_take, List.length_drop]; omega
    have h1 := hidxSlice _ (List.getElem_mem hltSl)
    rwa [slice32_getElem certs ipos.toNat sbpLen.toNat k hltSl,
      getElem_eq_getD_u32 certs (ipos.toNat + k) (by omega)] at h1
  let fail0 : Q (0#64, ()) mem :=
    hQ 0#64 outWs mem houtL (Or.inl rfl) hm (fun h => absurd h (by decide))
  unfold Func.wp vsb1_emit_sbp_body
  sym =>
    fsteps_nogrp
    · tactic => exact fail0
    · tactic => exact fail0
    · tactic => exact fail0
    · tactic => exact fail0
    · ftactic =>
        rename_i hc1 hc2 hc3
        have h4_4 : (4 : Nat) / 4 = 1 := rfl
        have h8_4 : (8 : Nat) / 4 = 2 := rfl
        have h12_4 : (12 : Nat) / 4 = 3 := rfl
        have htailBv : (sbpLen - 1#64).toNat = tailLen := bv64_sub1_toNat_s sbpLen hsbp1
        simp only [getElem_eq_getD_u32, h4_4, h8_4, h12_4, ← hmvEq,
          show (1 : BitVec 64).toNat = 1 from rfl, show (3 : BitVec 64).toNat = 3 from rfl,
          show (12 : BitVec 64).toNat = 12 from rfl, show (64 : BitVec 64).toNat = 64 from rfl,
          show (16384 : BitVec 64).toNat = 16384 from rfl,
          show (65536 : BitVec 64).toNat = 65536 from rfl] at hc1 hc2 hc3 hc
        have hsbp64 : sbpLen.toNat ≤ 64 := by omega
        have hmvFit : curMv + tailLen ≤ 65536 := by dsimp only [tailLen]; omega
        have hncFit : curNc + 1 + tailLen * 3 ≤ 16384 := by
          have := (outWs.getD 2 0#32).isLt; dsimp only [curNc, tailLen]; omega
        have hwFit : wpos0 + 3 + tailLen * 12 ≤ 16384 := by
          have := (outWs.getD 3 0#32).isLt; dsimp only [wpos0, tailLen] at htotLe ⊢; omega
        obtain ⟨hloadC0, hloadOrd0, hloadPerm0, hu0Eq, hu0Lt, hl0Eq, hl0Lt⟩ :=
          emit_sbp_lookup_pair (certs := certs) (ordWs := ordWs) (permWs := permWs)
            (idx32_bv ipos (by omega)) (by omega) (by omega) (by omega)
            (by simpa [Nat.add_zero] using hIdxAt 0 (by omega)) hordBnd hpermBnd
        have hw3Nat : (BitVec.setWidth 64 (outWs[3]'(by omega))).toNat = wpos0 := by
          dsimp only [wpos0]; rw [bv_setWidth64_toNat, getElem_eq_getD_u32 outWs 3 (by omega)]
        have hw0Fit := emit_sbp_idx_fit (BitVec.setWidth 64 (outWs[3]'(by omega))) outWs 3
          (by rw [hw3Nat, houtL]; omega) (by omega)
        have hst0_0' : ((BitVec.setWidth 64 (outWs[12 / 4]'(by omega)) + 0#64) * 4#64).toNat / 4 <
            outWs.length := (hw0Fit 0 (by decide)).2
        have hst0_1' : ((BitVec.setWidth 64 (outWs[12 / 4]'(by omega)) + 1#64) * 4#64).toNat / 4 <
            outWs.length := (hw0Fit 1 (by decide)).2
        have hst0_2' : ((BitVec.setWidth 64 (outWs[12 / 4]'(by omega)) + 2#64) * 4#64).toNat / 4 <
            outWs.length := (hw0Fit 2 (by decide)).2
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i mA pkA hpkeqA hlenA hsepA mB pkB hpkeqB hlenB hsepB mC pkC hpkeqC hlenC hmemC
            let u0Val := ordWs.getD (certs.getD ipos.toNat 0#32).toNat 0#32
            let l0Val := permWs.getD u0Val.toNat 0#32
            have hu0ValLt : u0Val.toNat < mv0 := hordBnd _ (hIdxAt 0 (by omega))
            have hl0ValLt : l0Val.toNat < 2 * mv0 := hpermBnd _ hu0ValLt
            have hsn0 := scanClausesRel_snoc2 ((u0Val <<< (1 : BitVec 32)) ||| 1#32) l0Val
              hscan0 htot4 (by omega) (by omega)
              (by rw [bv32_shl1_or1_toNat u0Val (by omega)]; dsimp only [newMv]; omega)
              (by dsimp only [newMv]; omega)
            have hpkCEq : pkC = ((outWs.set wpos0 2#32).set (wpos0 + 1)
                ((u0Val <<< (1 : BitVec 32)) ||| 1#32)).set (wpos0 + 2) l0Val := by
              rw [hpkeqC, hpkeqB, hpkeqA, (hw0Fit 0 (by decide)).1, (hw0Fit 1 (by decide)).1,
                (hw0Fit 2 (by decide)).1, hw3Nat, hl0Eq, hu0Eq]; rfl
            rw [← hpkCEq, bv32_shl1_or1_toNat u0Val (by omega)] at hsn0
            refine wp_loop_inv (ts := [i64, i32, i32, i64])
              (EmitSbpLoopInv outCnf ordArr cert permVar ipos sbpLen outWs ordWs certs permWs
                mv0 curMv curNc wpos0 Facc R)
              (fun (_, _, _, t, ()) _ => sbpLen.toNat - t.toNat)
              (fun J hJ => ?_) (fun J (wpos, prevU, prevL, t, ()) ml ht ih => ?_)
            · sym =>
                fsteps
                tactic =>
                  have hw0Add3 : (BitVec.setWidth 64 (outWs[12 / 4]'(by omega)) + 3).toNat =
                      wpos0 + 3 := by
                    change (BitVec.setWidth 64 (outWs[3]'(by omega)) + 3#64).toNat = wpos0 + 3
                    rw [BitVec.toNat_add, hw3Nat, show (3#64).toNat = 3 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hfullCons := decodeSbpPairs_cons ordWs certs permWs ipos.toNat
                    sbpLen.toNat hsbp1 hcertLen
                  refine ⟨pkC, offs0 ++ [BitVec.ofNat 32 wpos0],
                    Facc ++ [[2 * u0Val.toNat + 1, l0Val.toNat]],
                    by rw [hlenC, hlenB, hlenA, houtL], by decide, hsbp1,
                    by rw [hw0Add3]; omega, by rw [hw0Add3]; omega,
                    by rw [List.length_append, hoffs0Len]; rfl, hu0Lt, hl0Lt, hsn0.1,
                    by rw [hw0Add3]; exact hsn0.2, ?_, by framecalc⟩
                  rw [hfullCons, hl0Eq, hu0Eq]
                  simp only [show (1 : BitVec 64).toNat = 1 from rfl, Nat.sub_self,
                    Nat.add_zero, ↓reduceIte, sbpGenClauses, List.append_assoc,
                    List.singleton_append]
                  rfl
            · clear mA pkA hpkeqA hlenA hsepA mB pkB hpkeqB hlenB hsepB mC pkC hpkeqC hlenC hmemC
                hpkCEq hsn0 hw0Fit hst0_0' hst0_1' hst0_2' hw3Nat hl0Lt hl0Eq hloadPerm0
                hu0Lt hu0Eq hloadOrd0 hloadC0 hu0ValLt hl0ValLt u0Val l0Val
              rcases ht with ⟨wsT, offsT, Femit, hwsTLen, ht1Ge, htLe, hw4, hwBnd,
                hoffsTLen, hprevU, hprevL, htk4, hscanT, htailEq, hml⟩
              by_cases htLt : t.toNat < sbpLen.toNat
              · obtain ⟨hloadCT, hloadOrdT, hloadPermT, huEq, huLt, hlEq, hlLt⟩ :=
                  emit_sbp_lookup_pair (certs := certs) (ordWs := ordWs) (permWs := permWs)
                    (idx32_add_bv ipos t (by omega)) (by omega) (by omega)
                    (by omega) (hIdxAt t.toNat htLt) hordBnd hpermBnd
                have hstFit := emit_sbp_idx_fit wpos wsT 12
                  (by dsimp only [tailLen] at hwFit; omega) (by omega)
                have hst0 := (hstFit 0 (by decide)).2
                have hst1 := (hstFit 1 (by decide)).2
                have hst2 := (hstFit 2 (by decide)).2
                have hst3 := (hstFit 3 (by decide)).2
                have hst4 := (hstFit 4 (by decide)).2
                have hst5 := (hstFit 5 (by decide)).2
                have hst6 := (hstFit 6 (by decide)).2
                have hst7 := (hstFit 7 (by decide)).2
                let auxBv := BitVec.setWidth 32
                  (BitVec.setWidth 64 (outWs[1]'(by omega)) + (t - 1#64))
                have hauxNat : auxBv.toNat = curMv + (t.toNat - 1) := by
                  dsimp only [auxBv]
                  rw [BitVec.toNat_setWidth, BitVec.toNat_add, bv_setWidth64_toNat,
                    getElem_eq_getD_u32 outWs 1 (by omega), ← hmvEq, bv64_sub1_toNat_s t ht1Ge]
                  dsimp only [tailLen] at hmvFit; omega
                have hposYNat : (auxBv <<< (1 : BitVec 32)).toNat =
                    2 * (curMv + (t.toNat - 1)) := by
                  rw [bv32_shl1_toNat auxBv (by dsimp only [tailLen] at hmvFit; omega), hauxNat]
                have hnegYNat : ((auxBv <<< (1 : BitVec 32)) ||| 1#32).toNat =
                    2 * (curMv + (t.toNat - 1)) + 1 := by
                  rw [bv32_shl1_or1_toNat auxBv (by dsimp only [tailLen] at hmvFit; omega),
                    hauxNat]
                have ht1Step : (t + 1).toNat = t.toNat + 1 :=
                  bv64_add_toNat_s t 1#64 (by show t.toNat + 1 < 2 ^ 64; omega)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group
                      (EmitSbpMidInv outCnf ordArr cert permVar wpos t prevU prevL wsT offsT
                        ordWs certs permWs curMv newMv Femit R)
                      (fun Jg (wposMid, ()) mMid hMid => ?_) (fun Jg hJg => ?_)
                    · clear hst0 hst1 hst2 hst3 hst4 hst5 hst6 hst7 hstFit hml
                      rcases hMid with ⟨wsMid, offsMid, Fmid, hwsMidL, hwMidEq, hoffsMidL,
                        htkMid, hscanMid, hFmidEq, hmMid⟩
                      have hwMidFit := emit_sbp_idx_fit wposMid wsMid 4
                        (by split at hwMidEq <;> (dsimp only [tailLen] at hwFit; omega)) (by omega)
                      have hwm0 := (hwMidFit 0 (by decide)).2
                      have hwm1 := (hwMidFit 1 (by decide)).2
                      have hwm2 := (hwMidFit 2 (by decide)).2
                      have hwm3 := (hwMidFit 3 (by decide)).2
                      sym =>
                        fsteps
                        · tactic => omega
                        · tactic =>
                            rename_i m1 pk1 hpk1 hl1 hs1 m2 pk2 hpk2 hl2 hs2
                              m3 pk3 hpk3 hl3 hs3 m4 pk4 hpk4 hl4 hmem4
                            rw [(hwMidFit 0 (by decide)).1] at hpk1
                            rw [(hwMidFit 1 (by decide)).1] at hpk2
                            rw [(hwMidFit 2 (by decide)).1] at hpk3
                            rw [(hwMidFit 3 (by decide)).1] at hpk4
                            exact emit_sbp_post_join_step hcertLen hmvLe hmvFit hwFit ht1Ge htLt
                              hw4 hwBnd hoffsTLen htk4 htailEq hwsMidL hwMidEq hoffsMidL htkMid
                              hscanMid hFmidEq huEq (by rw [hlEq, huEq]) huLt hlLt hnegYNat ht1Step
                              hpk1 hpk2 hpk3 hpk4 hl1 hl2 hl3 hl4 (by framecalc)
                    · by_cases htEq1 : t = 1#64
                      · sym =>
                          fsteps
                          tactic =>
                            rename_i m1 pk1 hpk1 hl1 hs1 m2 pk2 hpk2 hl2 hs2
                              m3 pk3 hpk3 hl3 hs3 m4 pk4 hpk4 hl4 hs4
                              m5 pk5 hpk5 hl5 hs5 m6 pk6 hpk6 hl6 hmem6
                            rw [(hstFit 0 (by decide)).1] at hpk1
                            rw [(hstFit 1 (by decide)).1] at hpk2
                            rw [(hstFit 2 (by decide)).1] at hpk3
                            rw [(hstFit 3 (by decide)).1] at hpk4
                            rw [(hstFit 4 (by decide)).1] at hpk5
                            rw [(hstFit 5 (by decide)).1] at hpk6
                            exact emit_sbp_mid_t1_inv hwsTLen hw4
                              (by dsimp only [tailLen] at hwFit; omega) hmvLe hmvFit hprevU hprevL
                              htLt htEq1 hposYNat hscanT hpk1 hpk2 hpk3 hpk4 hpk5 hpk6
                              hl1 hl2 hl3 hl4 hl5 hl6 (by framecalc)
                      · have htGe2 : 2 ≤ t.toNat := by
                          have hne1 : t.toNat ≠ 1 := fun h =>
                            htEq1 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
                          omega
                        sym =>
                          fsteps
                          tactic =>
                            rename_i m1 pk1 hpk1 hl1 hs1 m2 pk2 hpk2 hl2 hs2
                              m3 pk3 hpk3 hl3 hs3 m4 pk4 hpk4 hl4 hs4
                              m5 pk5 hpk5 hl5 hs5 m6 pk6 hpk6 hl6 hs6
                              m7 pk7 hpk7 hl7 hs7 m8 pk8 hpk8 hl8 hmem8
                            rw [(hstFit 0 (by decide)).1] at hpk1
                            rw [(hstFit 1 (by decide)).1] at hpk2
                            rw [(hstFit 2 (by decide)).1] at hpk3
                            rw [(hstFit 3 (by decide)).1] at hpk4
                            rw [(hstFit 4 (by decide)).1] at hpk5
                            rw [(hstFit 5 (by decide)).1] at hpk6
                            rw [(hstFit 6 (by decide)).1] at hpk7
                            rw [(hstFit 7 (by decide)).1] at hpk8
                            exact emit_sbp_mid_tge2_inv hwsTLen hw4
                              (by dsimp only [tailLen] at hwFit; omega) hmvLe hmvFit hprevU hprevL
                              htGe2 htLt hauxNat hposYNat hscanT hpk1 hpk2 hpk3 hpk4 hpk5 hpk6
                              hpk7 hpk8 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 (by framecalc)
              · have hws1 : 1 < wsT.length := by omega
                have hws2 : 2 < wsT.length := by omega
                have hws3 : 3 < wsT.length := by omega
                sym =>
                  fsteps
                  tactic =>
                    rename_i mMv pkMv hpkMv hlMv hsMv mNc pkNc hpkNc hlNc hsNc
                      mEnd pkW hpkW hlW hmemEnd
                    have htEq : t.toNat = sbpLen.toNat := by omega
                    have hremEmpty : decodeSbpPairs ordWs certs permWs (ipos.toNat + t.toNat)
                        (sbpLen.toNat - t.toNat) = [] := by rw [htEq, Nat.sub_self]; rfl
                    rw [hremEmpty, sbpTailClauses, List.append_nil] at htailEq
                    have hwBv : BitVec.ofNat 64 wpos.toNat = wpos :=
                      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wpos.isLt])
                    have ⟨hpkWL, hdecEnd⟩ := emit_sbp_finalize_decoded (pkW := pkW)
                      houtL hwsTLen hmagic hmvEq rfl hsbp1 hmvFit hncFit hw4
                      (by dsimp only [tailLen] at hwFit; omega) htk4
                      (by rw [hoffsTLen, htEq]) hscanT hpkMv hpkNc
                      (by rw [← hwBv] at hpkW; exact hpkW)
                    have hauxEq := sbpAuxCount_decode ordWs certs permWs ipos.toNat sbpLen.toNat
                      hsbp1 hcertLen
                    refine hQ 1#64 pkW mEnd hpkWL (Or.inr rfl) (by framecalc) (fun _ => ?_)
                    dsimp only
                    change Cnf1Decoded pkW (curMv + sbpAuxCount fullPairs)
                      (Facc ++ sbpGenClauses curMv fullPairs)
                    rwa [hauxEq, ← htailEq]

end LeanQbe.T.Examples.Vibesat.Sym
