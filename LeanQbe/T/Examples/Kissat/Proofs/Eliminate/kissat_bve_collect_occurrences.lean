/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_bve_collect_occurrences`
(`Proofs.Eliminate.kissat_bve_collect_occurrences`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem collect_garb_false {x : BitVec 32}
    (h : (x &&& (524288#32 ||| 4194304#32)) = 0#32) : (x &&& 0x00080000#32) = 0#32 := by
  have hsub : ((524288#32 ||| 4194304#32) &&& 0x00080000#32) = 0x00080000#32 := by decide
  calc (x &&& 0x00080000#32)
      = (x &&& ((524288#32 ||| 4194304#32) &&& 0x00080000#32)) := by rw [hsub]
    _ = ((x &&& (524288#32 ||| 4194304#32)) &&& 0x00080000#32) := by rw [BitVec.and_assoc]
    _ = 0#32 := by rw [h]; decide

private theorem collect_bveEntryOk_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {lit : Nat} {w0 : BitVec 32}
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    BveEntryOk F_cur cv al ar lit w0 := by
  unfold BveEntryOk
  rw [ite_eq_left hbin]
  exact ⟨hlt, hent⟩

private theorem collect_bveEntryOk_large {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {lit : Nat} {cr : BitVec 32}
    (hlt : cr.toNat < 2 ^ 31) (href : cr.toNat ∈ arenaClauseRefs ar al)
    (hng : arenaClauseGarb ar cr.toNat = false) :
    BveEntryOk F_cur cv al ar lit cr := by
  unfold BveEntryOk
  have h0 : (cr &&& 0x80000000#32) = 0#32 := elim_bv32_and_msb_zero_of_lt hlt
  simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
  exact ⟨href, hng⟩

private theorem collect_scr_set_inv {F_cur : List (List Nat)} {cv al scap out_off cap cnt : Nat}
    {ar scr scrC : List (BitVec 32)} {lit : Nat} {val : BitVec 32}
    (hcap_bd : out_off + cap ≤ scap) (hcnt_lt : cnt < cap) (hlen : scrC.length = scap)
    (hout : ∀ i < scap, (i < out_off ∨ out_off + cap ≤ i) → scrC[i]? = scr[i]?)
    (hent : ∀ i < cnt, BveEntryOk F_cur cv al ar lit (scrC[out_off + i]?.getD 0#32))
    (hval : BveEntryOk F_cur cv al ar lit val) :
    let scr' := scrC.set (out_off + cnt) val
    scr'.length = scap ∧
    (∀ i < scap, (i < out_off ∨ out_off + cap ≤ i) → scr'[i]? = scr[i]?) ∧
    (∀ i < cnt + 1, BveEntryOk F_cur cv al ar lit (scr'[out_off + i]?.getD 0#32)) := by
  intro scr'
  refine ⟨by rw [List.length_set]; exact hlen, ?_, ?_⟩
  · intro i hi hne
    rw [List.getElem?_set_ne (by omega)]
    exact hout i hi hne
  · intro i hi
    by_cases heq : i = cnt
    · subst heq
      rw [List.getElem?_set_self (by omega), Option.getD_some]
      exact hval
    · rw [List.getElem?_set_ne (by omega)]
      exact hent i (by omega)

/-- Canonical FrameCalc WP soundness proof for `kissat_bve_collect_occurrences`. -/
public theorem kissat_bve_collect_occurrences_wp (Γ : Env) :
    ∀ a m Q X, bveCollectOccurrencesSpec a m Q X →
      Func.wp Γ kissat_bve_collect_occurrences_body a m Q X := by
  rintro ⟨hp, lit, out_ptr, cap, ⟨⟩⟩ m Q X
    ⟨h, F_cur, vals, ar, wvec, wstk, scr, out_off, R, hok, ha, hw, hlit, hout_ptr, hcap_bd, hm, hQ⟩
  subst hout_ptr
  have hmx : h.max_vars.toNat < 2 * dimacsBound := hok.max_vars_lt
  have hac : h.arena_cap.toNat < 2 * dimacsBound := hok.arena_cap_lt
  have hwc : h.wcap.toNat < 2 * dimacsBound := hok.wcap_lt
  have hsc : h.scratch_cap.toNat < dimacsBound := hok.scratch_cap_lt
  unfold dimacsBound at hmx hac hwc hsc
  have hcv : h.cur_vars.toNat ≤ h.max_vars.toNat := hok.cur_vars_le
  have hal : h.arena_len.toNat ≤ h.arena_cap.toNat := hok.arena_len_le
  have hwl : h.wlen.toNat ≤ h.wcap.toNat := hok.wlen_le
  have hva_len : vals.length = 2 * h.max_vars.toNat := hok.vals_len
  have har_len : ar.length = h.arena_cap.toNat := hok.ar_len
  have hwv_len : wvec.length = 4 * h.max_vars.toNat := hok.wvec_len
  have hws_len : wstk.length = h.wcap.toNat := hok.wstk_len
  have hscr_len : scr.length = h.scratch_cap.toNat := hok.scr_len
  have h2lit_lt : 2 * lit.toNat < wvec.length := by omega
  have h2lit1_lt : 2 * lit.toNat + 1 < wvec.length := by omega
  have hoff_eq : (wvec[2 * lit.toNat]).toNat = watchOff wvec lit.toNat := by
    unfold watchOff; rw [List.getElem?_eq_getElem h2lit_lt, Option.getD_some]
  have hsz_eq : (wvec[2 * lit.toNat + 1]).toNat = watchSize wvec lit.toNat := by
    unfold watchSize; rw [List.getElem?_eq_getElem h2lit1_lt, Option.getD_some]
  have hlay_bd := hw.layout.bounds lit.toNat hlit
  have hslice0 := hw.slices lit.toNat hlit
  let offv : BitVec 64 := BitVec.setWidth 64 wvec[2 * lit.toNat]
  let szv : BitVec 64 := BitVec.setWidth 64 wvec[2 * lit.toNat + 1]
  let endv : BitVec 64 := offv + szv
  have hoffv_n : offv.toNat = watchOff wvec lit.toNat := by
    dsimp only [offv]; rw [Dense.bv32_setWidth64_toNat, hoff_eq]
  have hszv_n : szv.toNat = watchSize wvec lit.toNat := by
    dsimp only [szv]; rw [Dense.bv32_setWidth64_toNat, hsz_eq]
  have hendv_n : endv.toNat = watchOff wvec lit.toNat + watchSize wvec lit.toNat := by
    dsimp only [endv]; rw [BitVec.toNat_add, hoffv_n, hszv_n, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp kissat_bve_collect_occurrences_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let Heap : List (BitVec 32) → Mem 64 → Prop := fun scrC mC =>
        (Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.arena ar ⋆
          array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.watch_stk wstk ⋆
          array (t := i32) h.scratch_buf scrC ⋆ R) mC
      let ScrOk : BitVec 32 → List (BitVec 32) → Prop := fun cnt scrC =>
        cnt.toNat ≤ cap.toNat ∧
        scrC.length = h.scratch_cap.toNat ∧
        (∀ i < h.scratch_cap.toNat, (i < out_off ∨ out_off + cap.toNat ≤ i) →
          scrC[i]? = scr[i]?) ∧
        (∀ i < cnt.toNat,
          BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat ar lit.toNat
            (scrC[out_off + i]?.getD 0#32))
      let LpSt := BitVec 64 × BitVec 32 × List (BitVec 32)
      let LpInv : LpSt → Mem 64 → Prop := fun (p, cnt, scrC) mC =>
        p.toNat ≤ endv.toNat ∧
        DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk lit.toNat
          p.toNat (endv.toNat - p.toNat) ∧
        ScrOk cnt scrC ∧ Heap scrC mC
      let BrkSt := BitVec 64 × BitVec 32 × List (BitVec 32)
      let BrkPost : BrkSt → Mem 64 → Prop := fun (_p, cnt, scrC) mC =>
        ScrOk cnt scrC ∧ Heap scrC mC
      refine wp_while_break_state (β := BrkSt) (α := LpSt)
        (fun s => (s.1, s.2.1, ())) BrkPost
        (fun s => (s.1, s.2.1, ()))
        (fun s => endv.toNat - s.1.toNat) LpInv ?_ ?_ ?_
      · rintro _ ⟨_p, cnt, scrC⟩ mC ⟨⟨hcnt_le, hlenC, houtC, hentC⟩, hmC⟩
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic => exact hQ cnt scrC mC hlenC houtC (Or.inr ⟨hcnt_le, hentC⟩) hmC
      · rintro _ _ ⟨p, cnt, scrC⟩ mC hB hL ⟨hp_le, hslice, ⟨hcnt_le, hlenC, houtC, hentC⟩, hmC⟩
        dsimp only [Heap] at hmC
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hp_lt : p.toNat < endv.toNat := by
                have hc0 : p.toNat < (wvec[2 * lit.toNat].toNat + wvec[2 * lit.toNat + 1].toNat) %
                    2 ^ 64 := by assumption
                rw [Nat.mod_eq_of_lt (by omega)] at hc0
                rw [hendv_n, ← hoff_eq, ← hsz_eq]; exact hc0
              have hp_ws : p.toNat < wstk.length := by omega
              have hp1_n : (p + 1#64).toNat = p.toNat + 1 := by
                rw [BitVec.toNat_add]; simp; omega
              have hbin0 : (wstk[p.toNat] &&& 0x80000000#32) ≠ 0#32 := by
                intro heq
                exact (by assumption : ¬(wstk[p.toNat] &&& 2147483648) = 0) (by simpa using heq)
              generalize hrem_eq : endv.toNat - p.toNat = rem at hslice
              cases hslice with
              | empty => omega
              | @occ _ _ _ _ hp0 _ hnb _ _ _ _ =>
                rw [List.getElem?_eq_getElem hp_ws] at hp0
                have := Option.some.inj hp0; subst this; exact absurd hnb hbin0
              | @bin _ rem1 w0 hp0 _ _ hot_lt hent0 hrest =>
                rw [List.getElem?_eq_getElem hp_ws] at hp0
                have := Option.some.inj hp0; subst this
                have hot_va : (wstk[p.toNat] &&& 0x7FFFFFFF#32).toNat < vals.length := by omega
                have hrest1 : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar
                    wstk lit.toNat (p + 1#64).toNat (endv.toNat - (p + 1#64).toNat) := by
                  rw [hp1_n]
                  simpa only [show endv.toNat - (p.toNat + 1) = rem1 by omega] using hrest
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hL (p + 1#64, cnt, scrC) mC (by dsimp only; rw [hp1_n]; omega)
                        ⟨by rw [hp1_n]; omega, hrest1, ⟨hcnt_le, hlenC, houtC, hentC⟩, hmC⟩
                  · ftactic =>
                      exact hQ 0xFFFFFFFF#32 scrC mC hlenC houtC (Or.inl rfl) hmC
                  · ftactic =>
                      rename_i m1 scr1 hscr1 _ hm1
                      have hcnt_lt : cnt.toNat < cap.toNat := by omega
                      have hcnt1_n : (cnt + 1#32).toNat = cnt.toNat + 1 := by
                        rw [BitVec.toNat_add]; simp; omega
                      have hval : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat ar
                          lit.toNat wstk[p.toNat] :=
                        collect_bveEntryOk_bin hbin0 hot_lt hent0
                      have hinv := collect_scr_set_inv hcap_bd hcnt_lt hlenC houtC hentC hval
                      refine hL (p + 1#64, cnt + 1#32, scr1) m1
                        (by dsimp only; rw [hp1_n]; omega)
                        ⟨by rw [hp1_n]; omega, hrest1,
                         ⟨by rw [hcnt1_n]; omega, ?_, ?_, ?_⟩,
                         by simpa only [Heap, sep_assoc] using hm1⟩
                      · rw [hscr1]; exact hinv.1
                      · rw [hscr1]; exact hinv.2.1
                      · rw [hscr1, hcnt1_n]; exact hinv.2.2
          · ftactic =>
              exact hB (p + 1#64, cnt, scrC) mC ⟨⟨hcnt_le, hlenC, houtC, hentC⟩, hmC⟩
          · ftactic =>
              have hp_lt : p.toNat < endv.toNat := by
                have hc0 : p.toNat < (wvec[2 * lit.toNat].toNat + wvec[2 * lit.toNat + 1].toNat) %
                    2 ^ 64 := by assumption
                rw [Nat.mod_eq_of_lt (by omega)] at hc0
                rw [hendv_n, ← hoff_eq, ← hsz_eq]; exact hc0
              have hp_ws : p.toNat < wstk.length := by omega
              have hp1_n : (p + 1#64).toNat = p.toNat + 1 := by
                rw [BitVec.toNat_add]; simp; omega
              have hnb0 : (wstk[p.toNat] &&& 0x80000000#32) = 0#32 := by
                simpa using (by assumption : (wstk[p.toNat] &&& 2147483648) = 0)
              generalize hrem_eq : endv.toNat - p.toNat = rem at hslice
              cases hslice with
              | empty => omega
              | @bin _ _ _ hp0 hbin _ _ _ _ =>
                rw [List.getElem?_eq_getElem hp_ws] at hp0
                have := Option.some.inj hp0; subst this; exact absurd hnb0 hbin
              | @occ _ rem2 _ cr hp0 hp1 _ _ hcr_lt href hrest =>
                have hp1_lt : p.toNat + 1 < endv.toNat := by omega
                have hp1_ws : p.toNat + 1 < wstk.length := by omega
                have hcr_eq : wstk[p.toNat + 1] = cr := by
                  rw [List.getElem?_eq_getElem hp1_ws] at hp1
                  exact Option.some.inj hp1
                have hwf := ha.refs_wf cr.toNat href
                have hcr_ar : cr.toNat < ar.length := by omega
                have hcr2_ar : cr.toNat + 2 < ar.length := by omega
                have hp2_n : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by
                  rw [BitVec.toNat_add, hp1_n]; simp; omega
                have hrest2 : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar
                    wstk lit.toNat (p + 1#64 + 1#64).toNat
                    (endv.toNat - (p + 1#64 + 1#64).toNat) := by
                  rw [hp2_n]
                  simpa only [show endv.toNat - (p.toNat + 2) = rem2 by omega] using hrest
                have hcr_ar' : wstk[p.toNat + 1].toNat < ar.length := by rw [hcr_eq]; exact hcr_ar
                have hcr2_ar' : wstk[p.toNat + 1].toNat + 2 < ar.length := by
                  rw [hcr_eq]; exact hcr2_ar
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hL (p + 1#64 + 1#64, cnt, scrC) mC
                        (by dsimp only; rw [hp2_n]; omega)
                        ⟨by rw [hp2_n]; omega, hrest2, ⟨hcnt_le, hlenC, houtC, hentC⟩, hmC⟩
                  · ftactic =>
                      exact hQ 0xFFFFFFFF#32 scrC mC hlenC houtC (Or.inl rfl) hmC
                  · ftactic =>
                      exact hQ 0xFFFFFFFF#32 scrC mC hlenC houtC (Or.inl rfl) hmC
                  · ftactic =>
                      rename_i m1 scr1 hscr1 _ hm1
                      have hcnt_lt : cnt.toNat < cap.toNat := by omega
                      have hcnt1_n : (cnt + 1#32).toNat = cnt.toNat + 1 := by
                        rw [BitVec.toNat_add]; simp; omega
                      have hgarb_f : arenaClauseGarb ar cr.toNat = false := by
                        unfold arenaClauseGarb arenaHdr
                        rw [List.getElem?_eq_getElem hcr_ar, Option.getD_some]
                        have h0 : (ar[cr.toNat] &&& 0x00080000#32) = 0#32 :=
                          collect_garb_false (by
                            have hm0 :
                                (ar[wstk[p.toNat + 1].toNat] &&&
                                  (524288#32 ||| 4194304#32)) = 0#32 := by assumption
                            have har_eq : ar[wstk[p.toNat + 1].toNat] = ar[cr.toNat] := by
                              congr 1; rw [hcr_eq]
                            rw [har_eq] at hm0
                            simpa using hm0)
                        rw [h0]; decide
                      have hval : BveEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat ar
                          lit.toNat cr :=
                        collect_bveEntryOk_large (by omega : cr.toNat < 2 ^ 31) href hgarb_f
                      have hinv := collect_scr_set_inv hcap_bd hcnt_lt hlenC houtC hentC hval
                      refine hL (p + 1#64 + 1#64, cnt + 1#32, scr1) m1
                        (by dsimp only; rw [hp2_n]; omega)
                        ⟨by rw [hp2_n]; omega, hrest2,
                         ⟨by rw [hcnt1_n]; omega, ?_, ?_, ?_⟩,
                         by simpa only [Heap, sep_assoc] using hm1⟩
                      · rw [hscr1, hcr_eq]; exact hinv.1
                      · rw [hscr1, hcr_eq]; exact hinv.2.1
                      · rw [hscr1, hcnt1_n, hcr_eq]; exact hinv.2.2
          · ftactic =>
              exact hB (p, cnt, scrC) mC ⟨⟨hcnt_le, hlenC, houtC, hentC⟩, hmC⟩
      · intro _ _ _ hL
        sym =>
          fsteps_nogrp
          ftactic =>
            refine hL (offv, 0#32, scr) m ⟨by rw [hoffv_n, hendv_n]; omega, ?_,
              ⟨by simp, hscr_len, fun _ _ _ => rfl, fun _ hi => by simp at hi⟩, hm⟩
            rw [hoffv_n, hendv_n, show watchOff wvec lit.toNat + watchSize wvec lit.toNat -
              watchOff wvec lit.toNat = watchSize wvec lit.toNat by omega]
            exact hslice0

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
