/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.Basic
public import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.PassHelpers
public import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.StageExprs
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proofs for Pass 2 (Flatten & Clique Check) and Pass 3 (Hole Count)
(`Vibesat.Proofs.Cardinality.Pass23`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.Cardinality

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Spec.Cardinality

private structure Pass2St where
  u : BitVec 64
  par : List (BitVec 32)
  csz : List (BitVec 32)

private structure Pass3St where
  u : BitVec 64
  holes : BitVec 64

/-- FrameCalc WP proof for Pass 2 (`cardPass2Expr`): flattens `par[0..cv)` via
`vibesat_card_uf_find`, invalidates any component root `r` failing `deg[u] == csz[r] - 1`, and
establishes `CardFlatInv F_cur cv par' csz'`. -/
public theorem card_pass2_wp {Γ : Env}
    (hFind : Γ.Has "vibesat_card_uf_find" vibesatCardUfFindSpec)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {par0 csz0 deg seen pused : List (BitVec 32)} {Frm : Mem 64 → Prop} {m0 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hb : SearchHdrBounds h)
    (hparL0 : par0.length = 2 * h.max_vars.toNat)
    (hcszL0 : csz0.length = 2 * h.max_vars.toNat)
    (hdegL : deg.length = 2 * h.max_vars.toNat)
    (hFor0 : CardUfForest h.cur_vars.toNat par0)
    (hCsz0 : CardCszInv h.cur_vars.toNat par0 csz0)
    (hDeg0 : ∀ w < h.cur_vars.toNat, CardDegSound F_cur h.cur_vars.toNat par0 deg w)
    (hm0 : (CardMem hp h vs par0 csz0 deg seen pused ⋆ Frm) m0)
    (hafter : ∀ par' csz' m',
      par'.length = 2 * h.max_vars.toNat →
      csz'.length = 2 * h.max_vars.toNat →
      CardFlatInv F_cur h.cur_vars.toNat par' csz' →
      (CardMem hp h vs par' csz' deg seen pused ⋆ Frm) m' →
      wp Γ Q X
        (cardPass3Sub hp h.cur_vars (h.cur_vars <<< (1 : Nat)) h.values
          h.work_stk1 h.work_stk2 (h.tarjan_reach + h.cur_vars * 4#64)) m') :
    wp Γ Q X
      (cardPass2Sub hp h.cur_vars (h.cur_vars <<< (1 : Nat)) h.values
        h.work_stk1 h.work_stk2 h.wsort (h.tarjan_reach + h.cur_vars * 4#64)) m0 := by
  have hMvLt : h.max_vars.toNat < 2 * dimacsBound := hb.dense.max_vars_lt
  have hCvLe : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have hCvLt31 : h.cur_vars.toNat < 2 ^ 31 := by unfold dimacsBound at hMvLt; omega
  have hMvLt60 : 2 * h.max_vars.toNat < 2 ^ 60 := by unfold dimacsBound at hMvLt; omega
  dsimp only [cardPass2Sub]
  refine wp_while_state (fun st : Pass2St => (st.u, ()))
    (fun st => h.cur_vars.toNat - st.u.toNat)
    (fun st ml =>
      st.u.toNat ≤ h.cur_vars.toNat ∧
      st.par.length = 2 * h.max_vars.toNat ∧
      st.csz.length = 2 * h.max_vars.toNat ∧
      CardUfForest h.cur_vars.toNat st.par ∧
      (∀ w r, w < h.cur_vars.toNat →
        (CardHasRoot h.cur_vars.toNat st.par w r ↔ CardHasRoot h.cur_vars.toNat par0 w r)) ∧
      (∀ w < st.u.toNat, ∀ r, CardHasRoot h.cur_vars.toNat st.par w r →
        st.par[w]? = some (BitVec.ofNat 32 r)) ∧
      (∀ r < h.cur_vars.toNat, st.par[r]? = some (BitVec.ofNat 32 r) →
        st.csz[r]?.getD 0#32 = 0#32 ∨
        ((st.csz[r]?.getD 0#32).toNat = (compNodes h.cur_vars.toNat st.par r).length ∧
         ∀ w < st.u.toNat, CardHasRoot h.cur_vars.toNat st.par w r →
           (deg[w]?.getD 0#32).toNat = (st.csz[r]?.getD 0#32).toNat - 1)) ∧
      (CardMem hp h vs st.par st.csz deg seen pused ⋆ Frm) ml)
    (fun _ hJw =>
      hJw ⟨0#64, par0, csz0⟩ m0
        ⟨Nat.zero_le _, hparL0, hcszL0, hFor0, fun _ _ _ => Iff.rfl,
          (fun _ h => by cases h),
          (fun r hr hself => .inr ⟨hCsz0 r hr hself, fun _ h => by cases h⟩), hm0⟩)
    (fun _ ⟨u, parC, cszC⟩ ml
      ⟨hu_le, hparL, hcszL, hForC, hRootEq, hFlatC, hCszC, hmC⟩ ih => ?_)
  dsimp only [Blocks.get] at hu_le hparL hcszL hForC hRootEq hFlatC hCszC hmC ⊢
  sym =>
    fsteps_nogrp
    · ftactic =>
        clear hafter
        have hu_lt : u.toNat < h.cur_vars.toNat := by wnf_omega
        have hu1 : (u + 1#64).toNat = u.toNat + 1 := by wnf_omega
        have hu4 : u.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = u.toNat := by omega
        refine wp_join0 (fun m' => ∃ parN cszN,
            parN.length = 2 * h.max_vars.toNat ∧
            cszN.length = 2 * h.max_vars.toNat ∧
            CardUfForest h.cur_vars.toNat parN ∧
            (∀ w r, w < h.cur_vars.toNat →
              (CardHasRoot h.cur_vars.toNat parN w r ↔ CardHasRoot h.cur_vars.toNat par0 w r)) ∧
            (∀ w < u.toNat + 1, ∀ r, CardHasRoot h.cur_vars.toNat parN w r →
              parN[w]? = some (BitVec.ofNat 32 r)) ∧
            (∀ r < h.cur_vars.toNat, parN[r]? = some (BitVec.ofNat 32 r) →
              cszN[r]?.getD 0#32 = 0#32 ∨
              ((cszN[r]?.getD 0#32).toNat = (compNodes h.cur_vars.toNat parN r).length ∧
               ∀ w < u.toNat + 1, CardHasRoot h.cur_vars.toNat parN w r →
                 (deg[w]?.getD 0#32).toNat = (cszN[r]?.getD 0#32).toNat - 1)) ∧
            (CardMem hp h vs parN cszN deg seen pused ⋆ Frm) m') ?_ ?_
        · intro _ m' ⟨parN, cszN, hpNL, hcNL, hFN, hRN, hFlN, hCN, hmN⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ih ⟨u + 1#64, parN, cszN⟩ m' (by dsimp only; wnf_omega)
                ⟨by dsimp only; omega, hpNL, hcNL, hFN, hRN,
                  by dsimp only; rw [hu1]; exact hFlN,
                  by dsimp only; rw [hu1]; exact hCN, hmN⟩
        · intro J1 hJ1
          sym =>
            fsteps_nogrp
            · ftactic =>
                -- parC[u] != 0xFFFFFFFF: active node!
                have hne_sent : parC[u.toNat] ≠ 0xFFFFFFFF#32 := by
                  have h' : parC[u.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] ≠ 4294967295#32 := by
                    assumption
                  simpa only [hu4] using h'
                have hu_act : ∃ r, CardHasRoot h.cur_vars.toNat parC u.toNat r := by
                  rcases hForC.2.2 u.toNat hu_lt with hs | hex
                  · exfalso
                    rw [List.getElem?_eq_getElem (by omega)] at hs
                    exact hne_sent (Option.some.inj hs)
                  · exact hex
                rcases hu_act with ⟨ru, hru⟩
                have hru_lt : ru < h.cur_vars.toNat := cardHasRoot_lt_right hru
                have hu32_toNat : (BitVec.setWidth 32 u).toNat = u.toNat := by wnf_omega
                refine card_uf_find hFind hForC (by omega) (by rw [hu32_toNat]; exact hru) hmC
                  fun par1 m1 hpar1L _ hFor1 _ hRoot1 hFlatPres1 hpar1_u hm1 => ?_
                rw [hu32_toNat] at hpar1_u
                have hRoot10 : ∀ w r, w < h.cur_vars.toNat →
                    (CardHasRoot h.cur_vars.toNat par1 w r ↔
                      CardHasRoot h.cur_vars.toNat par0 w r) :=
                  fun w r hw => (hRoot1 w r hw).trans (hRootEq w r hw)
                have hFlat1 : ∀ w < u.toNat + 1, ∀ r, CardHasRoot h.cur_vars.toNat par1 w r →
                    par1[w]? = some (BitVec.ofNat 32 r) := by
                  intro w hw r hwr
                  have hwrC : CardHasRoot h.cur_vars.toNat parC w r :=
                    (hRoot1 w r (by omega)).mp hwr
                  by_cases hwu : w = u.toNat
                  · subst hwu
                    have heq := cardHasRoot_det hCvLt31 hwrC hru
                    subst heq; exact hpar1_u
                  · exact hFlatPres1 w r (by omega) (cardHasRoot_lt_right hwrC)
                      (hFlatC w (by omega) r hwrC) (cardHasRoot_root_self hwrC)
                have hcomp_eq : ∀ r < h.cur_vars.toNat,
                    compNodes h.cur_vars.toNat par1 r = compNodes h.cur_vars.toNat parC r := by
                  intro r _
                  unfold compNodes
                  apply List.filter_congr
                  intro w hw
                  have hw_lt : w < h.cur_vars.toNat := List.mem_range.mp hw
                  exact decide_eq_decide.mpr (hRoot1 w r hw_lt)
                have hCsz1_pre : ∀ r < h.cur_vars.toNat, par1[r]? = some (BitVec.ofNat 32 r) →
                    cszC[r]?.getD 0#32 = 0#32 ∨
                    ((cszC[r]?.getD 0#32).toNat = (compNodes h.cur_vars.toNat par1 r).length ∧
                     ∀ w < u.toNat, CardHasRoot h.cur_vars.toNat par1 w r →
                       (deg[w]?.getD 0#32).toNat = (cszC[r]?.getD 0#32).toNat - 1) := by
                  intro r hr hself1
                  have hrrC : CardHasRoot h.cur_vars.toNat parC r r :=
                    (hRoot1 r r hr).mp ⟨0, .refl hr hself1⟩
                  have hselfC : parC[r]? = some (BitVec.ofNat 32 r) := cardHasRoot_root_self hrrC
                  rcases hCszC r hr hselfC with hz | ⟨hsz, hdg⟩
                  · exact .inl hz
                  · refine .inr ⟨by rw [hcomp_eq r hr]; exact hsz, fun w hw hwr => ?_⟩
                    exact hdg w hw ((hRoot1 w r (by omega)).mp hwr)
                have hpar1_len : par1.length = 2 * h.max_vars.toNat := by omega
                have hpar1_set : par1.set u.toNat (BitVec.ofNat 32 ru) = par1 :=
                  list_set_eq_self_of_getElem? hpar1_u
                have hru_toNat : (BitVec.ofNat 32 ru).toNat = ru := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m1s pk1 hpk1 _ hm1s
                    have hpk1_eq : pk1 = par1 := by
                      rw [hpk1, show (u * 4#64).toNat / 4 = u.toNat by wnf_omega, hpar1_set]
                    rw [hpk1_eq] at hm1s
                    have hm1' : (CardMem hp h vs par1 cszC deg seen pused ⋆ Frm) m1s := by
                      framecalc using hm1s
                    clear hm1s
                    refine wp_join0 (fun m2 => ∃ cszN,
                        cszN.length = 2 * h.max_vars.toNat ∧
                        (∀ r < h.cur_vars.toNat, par1[r]? = some (BitVec.ofNat 32 r) →
                          cszN[r]?.getD 0#32 = 0#32 ∨
                          ((cszN[r]?.getD 0#32).toNat = (compNodes h.cur_vars.toNat par1 r).length ∧
                           ∀ w < u.toNat + 1, CardHasRoot h.cur_vars.toNat par1 w r →
                             (deg[w]?.getD 0#32).toNat = (cszN[r]?.getD 0#32).toNat - 1)) ∧
                        (CardMem hp h vs par1 cszN deg seen pused ⋆ Frm) m2) ?_ ?_
                    · intro _ m2 ⟨cszN, hcszNL, hCszN, hm2⟩
                      exact hJ1 m2
                        ⟨par1, cszN, hpar1_len, hcszNL, hFor1, hRoot10, hFlat1, hCszN, hm2⟩
                    · intro J2 hJ2
                      have hcsz_ru_get : cszC[ru]?.getD 0#32 = cszC[ru]'(by omega) := by
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                      have hdeg_u_get : deg[u.toNat]?.getD 0#32 = deg[u.toNat]'(by omega) := by
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                      have hru_mod : ru % 2 ^ 32 = ru := Nat.mod_eq_of_lt (by omega)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            -- cszC[ru] > 0 && deg[u] != cszC[ru] - 1 -> cszN = cszC.set ru 0#32
                            rename_i m2s pk2 hpk2 _ hm2s
                            have hpk2_eq : pk2 = cszC.set ru 0#32 := by rw [hpk2, hru_toNat]
                            rw [hpk2_eq] at hm2s
                            refine ⟨cszC.set ru 0#32, by simp [hcszL], ?_, by framecalc using hm2s⟩
                            intro r hr hself1
                            by_cases hrru : r = ru
                            · subst hrru
                              left
                              rw [List.getElem?_set_self (by omega), Option.getD_some]
                            · have hne : ru ≠ r := Ne.symm hrru
                              have hget :
                                  (cszC.set ru 0#32)[r]?.getD 0#32 = cszC[r]?.getD 0#32 := by
                                rw [List.getElem?_set_ne hne]
                              rw [hget]
                              rcases hCsz1_pre r hr hself1 with hz | ⟨hsz, hdg⟩
                              · exact .inl hz
                              · refine .inr ⟨hsz, fun w hw hwr => ?_⟩
                                by_cases hwu : w = u.toNat
                                · subst hwu
                                  exfalso
                                  have hwrC := (hRoot1 u.toNat r hu_lt).mp hwr
                                  exact hrru (cardHasRoot_det hCvLt31 hwrC hru)
                                · exact hdg w (by omega) hwr
                        · ftactic =>
                            -- cszC[ru] > 0 && deg[u] == cszC[ru] - 1
                            have hpos_ru : 0 < (cszC[ru]'(by omega)).toNat := by
                              have h' : BitVec.toNat 0#32 < cszC[ru % 2 ^ 32].toNat := by assumption
                              simpa [hru_mod] using h'
                            have hdeg_eq :
                                deg[u.toNat]'(by omega) = (cszC[ru]'(by omega)) - 1#32 := by
                              have h' : deg[u.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] =
                                  cszC[ru % 2 ^ 32] - 1#32 := by
                                assumption
                              simpa only [hu4, hru_mod] using h'
                            refine ⟨cszC, hcszL, ?_, by framecalc⟩
                            intro r hr hself1
                            rcases hCsz1_pre r hr hself1 with hz | ⟨hsz, hdg⟩
                            · exact .inl hz
                            · refine .inr ⟨hsz, fun w hw hwr => ?_⟩
                              by_cases hwu : w = u.toNat
                              · subst hwu
                                have heq : r = ru :=
                                  cardHasRoot_det hCvLt31 ((hRoot1 u.toNat r hu_lt).mp hwr) hru
                                subst heq
                                rw [hdeg_u_get, hcsz_ru_get, hdeg_eq]
                                wnf_omega
                              · exact hdg w (by omega) hwr
                        · ftactic =>
                            -- cszC[ru] == 0#32
                            have hzero_ru : ¬ (0 < (cszC[ru]'(by omega)).toNat) := by
                              have h' : ¬ (BitVec.toNat 0#32 < cszC[ru % 2 ^ 32].toNat) := by
                                assumption
                              simpa [hru_mod] using h'
                            have hcsz_ru0 : cszC[ru]?.getD 0#32 = 0#32 := by
                              rw [hcsz_ru_get]; wnf_omega
                            refine ⟨cszC, hcszL, ?_, by framecalc⟩
                            intro r hr hself1
                            by_cases hrru : r = ru
                            · subst hrru; exact .inl hcsz_ru0
                            · rcases hCsz1_pre r hr hself1 with hz | ⟨hsz, hdg⟩
                              · exact .inl hz
                              · refine .inr ⟨hsz, fun w hw hwr => ?_⟩
                                by_cases hwu : w = u.toNat
                                · subst hwu
                                  exfalso
                                  exact hrru (cardHasRoot_det hCvLt31
                                    ((hRoot1 u.toNat r hu_lt).mp hwr) hru)
                                · exact hdg w (by omega) hwr
            · ftactic =>
                -- parC[u] == 0xFFFFFFFF: inactive node
                have heq_sent : parC[u.toNat] = 0xFFFFFFFF#32 := by
                  have h' : parC[u.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] = 4294967295#32 := by
                    assumption
                  simpa only [hu4] using h'
                have hsent_u : parC[u.toNat]? = some 0xFFFFFFFF#32 := by
                  rw [List.getElem?_eq_getElem (by omega), heq_sent]
                refine ⟨parC, cszC, hparL, hcszL, hForC, hRootEq, ?_, ?_, hmC⟩
                · intro w hw r hwr
                  by_cases hwu : w = u.toNat
                  · subst hwu; exact absurd hsent_u (cardHasRoot_ne_sentinel hCvLt31 hwr)
                  · exact hFlatC w (by omega) r hwr
                · intro r hr hself
                  rcases hCszC r hr hself with hz | ⟨hsz, hdg⟩
                  · exact .inl hz
                  · refine .inr ⟨hsz, fun w hw hwr => ?_⟩
                    by_cases hwu : w = u.toNat
                    · subst hwu; exact absurd hsent_u (cardHasRoot_ne_sentinel hCvLt31 hwr)
                    · exact hdg w (by omega) hwr
    · ftactic =>
        have hu_eq : u.toNat = h.cur_vars.toNat := by wnf_omega
        rw [hu_eq] at hFlatC hCszC
        have hDegC : ∀ w < h.cur_vars.toNat, CardDegSound F_cur h.cur_vars.toNat parC deg w := by
          intro w hw
          refine cardDegSound_of_sameRoot_mono ?_ (hDeg0 w hw)
          intro a b hs
          exact cardSameRoot_of_iff hRootEq hs
        exact hafter parC cszC ml hparL hcszL
          (cardFlatInv_of_pass2 hForC hFlatC hCszC hDegC) hmC

/-- FrameCalc WP proof for Pass 3 (`cardPass3Sub`): counts valid AMO holes `holes = |ValidHoles|`
and returns `1ULL` if `holes == 0`, else invokes `cardPass4Expr`. -/
public theorem card_pass3_wp {Γ : Env}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {par csz deg seen pused : List (BitVec 32)} {Frm : Mem 64 → Prop} {m0 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hb : SearchHdrBounds h)
    (hparL : par.length = 2 * h.max_vars.toNat)
    (hcszL : csz.length = 2 * h.max_vars.toNat)
    (hm0 : (CardMem hp h vs par csz deg seen pused ⋆ Frm) m0)
    (hRet1 : Q (1#64, ()) m0)
    (hafter : ∀ holes : BitVec 64,
      holes.toNat = (ValidHoles h.cur_vars.toNat par csz).length →
      0 < holes.toNat →
      wp Γ Q X
        (cardPass4Expr hp (h.cur_vars <<< (1 : Nat)) h.values h.work_stk1 h.work_stk2
          (h.tarjan_reach + h.cur_vars * 4#64) holes h.arena h.arena_len) m0) :
    wp Γ Q X
      (cardPass3Sub hp h.cur_vars (h.cur_vars <<< (1 : Nat)) h.values h.work_stk1 h.work_stk2
        (h.tarjan_reach + h.cur_vars * 4#64)) m0 := by
  have hMvLt : h.max_vars.toNat < 2 * dimacsBound := hb.dense.max_vars_lt
  have hCvLe : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have hCvLt31 : h.cur_vars.toNat < 2 ^ 31 := by unfold dimacsBound at hMvLt; omega
  let isHole : Nat → Bool := fun r =>
    decide (par[r]? = some (BitVec.ofNat 32 r) ∧ 2 ≤ (csz[r]?.getD 0#32).toNat)
  dsimp only [cardPass3Sub]
  refine wp_while_state (fun st : Pass3St => (st.u, st.holes, ()))
    (fun st => h.cur_vars.toNat - st.u.toNat)
    (fun st ml => ml = m0 ∧ st.u.toNat ≤ h.cur_vars.toNat ∧
      st.holes.toNat = ((List.range st.u.toNat).filter isHole).length)
    (fun _ hJw => hJw ⟨0#64, 0#64⟩ m0 ⟨rfl, Nat.zero_le _, rfl⟩)
    (fun _ ⟨u, holes⟩ ml ⟨hml, hu_le, hholes⟩ ih => ?_)
  subst hml
  dsimp only [Blocks.get] at hu_le hholes ⊢
  have hholes_le : holes.toNat ≤ u.toNat := by
    rw [hholes]
    calc ((List.range u.toNat).filter isHole).length ≤ (List.range u.toNat).length :=
          List.length_filter_le _ _
      _ = u.toNat := List.length_range
  sym =>
    fsteps_nogrp
    · ftactic =>
        clear hafter
        have hu_lt : u.toNat < h.cur_vars.toNat := by wnf_omega
        have hu1 : (u + 1#64).toNat = u.toNat + 1 := by wnf_omega
        have hu4 : u.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = u.toNat := by omega
        have hu32 : BitVec.setWidth 32 u = BitVec.ofNat 32 u.toNat := by wnf_omega
        refine wp_join_state (fun h' : BitVec 64 => (h', ()))
          (fun h' m' => m' = ml ∧
            h'.toNat = ((List.range (u.toNat + 1)).filter isHole).length) ?_ ?_
        · intro _ holes' m' ⟨hm', hh'⟩
          rw [hm']
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ih ⟨u + 1#64, holes'⟩ ml (by dsimp only; wnf_omega)
                ⟨rfl, by dsimp only; omega, by dsimp only; rw [hu1]; exact hh'⟩
        · intro J1 hJ1
          have hStep := filter_range_succ_length isHole u.toNat
          have hpar_get : par[u.toNat]? = some (par[u.toNat]'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          have hcsz_get : csz[u.toNat]?.getD 0#32 = csz[u.toNat]'(by omega) := by
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          sym =>
            fsteps_nogrp
            · ftactic =>
                -- par[u] == (u32)u && csz[u] >= 2
                have hpu : par[u.toNat] = BitVec.setWidth 32 u := by
                  have h' : par[u.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] = BitVec.setWidth 32 u := by
                    assumption
                  simpa only [hu4] using h'
                have hcu : 2#32 ≤ csz[u.toNat] := by
                  have h' : (2#32 : BitVec 32) ≤ csz[u.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] := by
                    assumption
                  simpa only [hu4] using h'
                have htrue : isHole u.toNat = true := by
                  dsimp only [isHole]; rw [decide_eq_true_eq, hpar_get, hcsz_get, hpu, hu32]
                  exact ⟨rfl, by wnf_omega⟩
                refine ⟨rfl, ?_⟩
                rw [hStep, htrue]; simp only [↓reduceIte, ← hholes]; wnf_omega
            · ftactic =>
                -- par[u] == (u32)u && !(csz[u] >= 2)
                have hcu : ¬ ((2#32 : BitVec 32) ≤ csz[u.toNat]'(by omega)) := by
                  have h' : ¬ ((2#32 : BitVec 32) ≤ csz[u.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4]) := by
                    assumption
                  simpa only [hu4] using h'
                have hfalse : isHole u.toNat = false := by
                  dsimp only [isHole]; rw [decide_eq_false_iff_not, hcsz_get]
                  intro ⟨_, hge⟩; exact hcu (by rw [BitVec.le_def]; simp; omega)
                refine ⟨rfl, ?_⟩
                rw [hStep, hfalse]; simp [hholes]
            · ftactic =>
                -- par[u] != (u32)u
                have hpu : par[u.toNat] ≠ BitVec.setWidth 32 u := by
                  have h' : par[u.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] ≠ BitVec.setWidth 32 u := by
                    assumption
                  simpa only [hu4] using h'
                have hfalse : isHole u.toNat = false := by
                  dsimp only [isHole]; rw [decide_eq_false_iff_not, hpar_get, ← hu32]
                  intro ⟨heq, _⟩; exact hpu (Option.some.inj heq)
                refine ⟨rfl, ?_⟩
                rw [hStep, hfalse]; simp [hholes]
    · ftactic =>
        have hu_eq : u.toNat = h.cur_vars.toNat := by wnf_omega
        rw [hu_eq] at hholes
        sym =>
          fsteps_nogrp
          ftactic =>
            have hne0 : holes ≠ 0#64 := by assumption
            have hpos : 0 < holes.toNat := by wnf_omega
            exact hafter holes hholes hpos

end LeanQbe.T.Examples.Vibesat.Proofs.Cardinality
