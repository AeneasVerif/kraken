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
# FrameCalc WP Proofs for Pass 1 (AMO Negative-Binary Graph & Union-Find Build)
(`Vibesat.Proofs.Cardinality.Pass1`)

Factored into three stage theorems matching `StageExprs`:
1. `card_pass1_edge_wp` — processes one undirected negative-binary edge `(u, v)`.
2. `card_pass1_watch_wp` — scans the 2WL watch slice of `¬x_u`.
3. `card_pass1_outer_wp` — outer loop over `u < cv` plus early exit when `!any_edge`.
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

/-! ## BitVec Shift / Mask Helpers -/

private theorem bv64_shl1_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 62) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft]
  simp only [Nat.shiftLeft_eq, Nat.pow_one]
  omega

private theorem bv64_shl1_or1_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 62) :
    ((x <<< (1 : Nat)) ||| 1#64).toNat = 2 * x.toNat + 1 := by
  have hsh := bv64_shl1_toNat hx
  rw [BitVec.toNat_or, hsh, BitVec.toNat_ofNat]
  have h1 : 1 % 2 ^ 64 = 1 := rfl
  rw [h1]
  have hlor1 : ∀ n, n % 2 = 0 → n ||| 1 = n + 1 := by
    intro n hn
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or]
    cases j with
    | zero =>
      simp only [Nat.testBit_zero]
      have h2 : decide ((n + 1) % 2 = 1) = true := by simp [show (n + 1) % 2 = 1 by omega]
      simp [h2]
    | succ m =>
      simp only [Nat.testBit_succ]
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      simp [hdiv]
  exact hlor1 (2 * x.toNat) (by omega)

private theorem bv64_ushr1_toNat (x : BitVec 64) :
    (x >>> (BitVec.signExtend 64 1#32)).toNat = x.toNat / 2 := by
  have h1 : BitVec.signExtend 64 1#32 = 1#64 := by decide
  rw [h1]
  have h2 : (x >>> (1#64 : BitVec 64)) = x >>> (1 : Nat) := rfl
  rw [h2, BitVec.toNat_ushiftRight]
  simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem bv64_and1_ne0_iff (x : BitVec 64) :
    (x &&& 1#64) ≠ 0#64 ↔ x.toNat % 2 = 1 := by
  constructor
  · intro hne
    rcases Nat.mod_two_eq_zero_or_one x.toNat with h0 | h1
    · exfalso; apply hne
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : x.toNat &&& 1 = 0 := by rw [Nat.and_one_is_mod]; exact h0
      simpa using this
    · exact h1
  · intro hodd heq
    have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at ht
    have h1 : x.toNat &&& 1 = 1 := by rw [Nat.and_one_is_mod]; exact hodd
    simp [h1] at ht

private theorem bv64_shl1_add1_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 62) :
    ((x <<< (1 : Nat)) + 1#64).toNat = 2 * x.toNat + 1 := by
  rw [BitVec.toNat_add, bv64_shl1_toNat hx]
  simp only [BitVec.toNat_ofNat]; omega

/-- Active-vertex `deg[u]` invariant during `u`'s watch scan: every element in witness list `S`
is stamped `seen[x] = u`. -/
private def CardDegUInv (F_cur : List (List Nat)) (cv : Nat)
    (par deg seen : List (BitVec 32)) (u : Nat) : Prop :=
  ∃ S : List Nat, S.Nodup ∧ S.length = (deg[u]?.getD 0#32).toNat ∧
    ∀ x ∈ S, x < cv ∧ x ≠ u ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * u + 1, 2 * x + 1]) ∧
      CardSameRoot cv par u x ∧
      seen[x]? = some (BitVec.ofNat 32 u)

private theorem cardDegUInv_to_sound {F_cur : List (List Nat)} {cv : Nat}
    {par deg seen : List (BitVec 32)} {u : Nat}
    (h : CardDegUInv F_cur cv par deg seen u) :
    CardDegSound F_cur cv par deg u := by
  rcases h with ⟨S, hnd, hlen, hmem⟩
  exact ⟨S, hnd, hlen, fun x hx =>
    let ⟨h1, h2, h3, h4, _⟩ := hmem x hx
    ⟨h1, h2, h3, h4⟩⟩

/-! ## 1. `card_pass1_edge_wp` -/

private structure SwapSt where
  ra : BitVec 32
  rb : BitVec 32

private theorem cardSameRoot_symm {cv : Nat} {par : List (BitVec 32)} {a b : Nat}
    (h : CardSameRoot cv par a b) : CardSameRoot cv par b a :=
  let ⟨r, ha, hb⟩ := h; ⟨r, hb, ha⟩

private theorem cardSameRoot_trans {cv : Nat} (hcv : cv < 2 ^ 31) {par : List (BitVec 32)}
    {a b c : Nat} (h1 : CardSameRoot cv par a b) (h2 : CardSameRoot cv par b c) :
    CardSameRoot cv par a c := by
  rcases h1 with ⟨r1, ha, hb1⟩
  rcases h2 with ⟨r2, hb2, hc⟩
  have heq : r1 = r2 := cardHasRoot_det hcv hb1 hb2
  subst heq
  exact ⟨r1, ha, hc⟩

/-- FrameCalc WP proof for `cardPass1EdgeExpr`: deduplicates `(u, v)` via `seen[v]`, increments
`deg[u]`, activates `u` and `v`, finds and unions their UF roots, and jumps to
`J_edge (true, ())`. -/
public theorem card_pass1_edge_wp {Γ : Env}
    (hFind : Γ.Has "vibesat_card_uf_find" vibesatCardUfFindSpec)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {par0 csz0 deg0 seen0 pused : List (BitVec 32)} {Frm : Mem 64 → Prop} {m0 : Mem 64}
    {u : BitVec 64} {v : BitVec 32} {J_edge : Cont [.bool]} {Q : Post [i64]} {X : XPost}
    (hb : SearchHdrBounds h)
    (hu_lt : u.toNat < h.cur_vars.toNat)
    (hv_lt : v.toNat < h.cur_vars.toNat)
    (hvu_ne : v.toNat ≠ u.toNat)
    (hEntUV : (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * u.toNat + 1, 2 * v.toNat + 1]))
    (hparL0 : par0.length = 2 * h.max_vars.toNat)
    (hcszL0 : csz0.length = 2 * h.max_vars.toNat)
    (hdegL0 : deg0.length = 2 * h.max_vars.toNat)
    (hseenL0 : seen0.length = h.cur_vars.toNat)
    (hFor0 : CardUfForest h.cur_vars.toNat par0)
    (hCsz0 : CardCszInv h.cur_vars.toNat par0 csz0)
    (hSeen0 : CardSeenBound h.cur_vars.toNat seen0 (u.toNat + 1))
    (hDegOther0 : ∀ w < h.cur_vars.toNat, w ≠ u.toNat →
      CardDegSound F_cur h.cur_vars.toNat par0 deg0 w)
    (hDegU0 : ∃ S : List Nat, S.Nodup ∧ S.length = (deg0[u.toNat]?.getD 0#32).toNat ∧
      ∀ x ∈ S, x < h.cur_vars.toNat ∧ x ≠ u.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * u.toNat + 1, 2 * x + 1]) ∧
        CardSameRoot h.cur_vars.toNat par0 u.toNat x ∧
        seen0[x]? = some (BitVec.ofNat 32 u.toNat))
    (hm0 : (CardMem hp h vs par0 csz0 deg0 seen0 pused ⋆ Frm) m0)
    (hJ_edge : ∀ parN cszN degN seenN mN,
      parN.length = 2 * h.max_vars.toNat →
      cszN.length = 2 * h.max_vars.toNat →
      degN.length = 2 * h.max_vars.toNat →
      seenN.length = h.cur_vars.toNat →
      CardUfForest h.cur_vars.toNat parN →
      CardCszInv h.cur_vars.toNat parN cszN →
      CardSeenBound h.cur_vars.toNat seenN (u.toNat + 1) →
      (∀ w, w ≠ u.toNat → degN[w]? = deg0[w]?) →
      (∀ w < h.cur_vars.toNat, w ≠ u.toNat →
        CardDegSound F_cur h.cur_vars.toNat parN degN w) →
      (∃ S : List Nat, S.Nodup ∧ S.length = (degN[u.toNat]?.getD 0#32).toNat ∧
        ∀ x ∈ S, x < h.cur_vars.toNat ∧ x ≠ u.toNat ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * u.toNat + 1, 2 * x + 1]) ∧
          CardSameRoot h.cur_vars.toNat parN u.toNat x ∧
          seenN[x]? = some (BitVec.ofNat 32 u.toNat)) →
      (CardMem hp h vs parN cszN degN seenN pused ⋆ Frm) mN →
      J_edge (true, ()) mN) :
    wp Γ Q X
      (cardPass1EdgeExpr u h.work_stk1 h.work_stk2 h.wsort h.tarjan_reach v J_edge) m0 := by
  have hMvLt : h.max_vars.toNat < 2 * dimacsBound := hb.dense.max_vars_lt
  have hCvLe : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have hCvLt31 : h.cur_vars.toNat < 2 ^ 31 := by unfold dimacsBound at hMvLt; omega
  have hMvLt60 : 2 * h.max_vars.toNat < 2 ^ 60 := by unfold dimacsBound at hMvLt; omega
  have hu32 : BitVec.setWidth 32 u = BitVec.ofNat 32 u.toNat := by
    apply BitVec.eq_of_toNat_eq; bv_omega
  have hu32_toNat : (BitVec.setWidth 32 u).toNat = u.toNat := by bv_omega
  have hv32 : v = BitVec.ofNat 32 v.toNat := by
    apply BitVec.eq_of_toNat_eq; bv_omega
  have hu4 : u.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = u.toNat := by omega
  dsimp only [cardPass1EdgeExpr]
  -- Join 1: seen[v] != (u32)u -> seen[v] := u; deg[u] += 1
  refine wp_join0 (fun m1 => ∃ (deg1 seen1 : List (BitVec 32)) (S1 : List Nat),
      deg1.length = 2 * h.max_vars.toNat ∧
      seen1.length = h.cur_vars.toNat ∧
      CardSeenBound h.cur_vars.toNat seen1 (u.toNat + 1) ∧
      (∀ w, w ≠ u.toNat → deg1[w]? = deg0[w]?) ∧
      (∀ w < h.cur_vars.toNat, w ≠ u.toNat →
        CardDegSound F_cur h.cur_vars.toNat par0 deg1 w) ∧
      S1.Nodup ∧ S1.length = (deg1[u.toNat]?.getD 0#32).toNat ∧
      (∀ x ∈ S1, x < h.cur_vars.toNat ∧ x ≠ u.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * u.toNat + 1, 2 * x + 1]) ∧
        (x = v.toNat ∨ CardSameRoot h.cur_vars.toNat par0 u.toNat x) ∧
        seen1[x]? = some (BitVec.ofNat 32 u.toNat)) ∧
      (CardMem hp h vs par0 csz0 deg1 seen1 pused ⋆ Frm) m1) ?_ ?_
  · -- Continuation after Join 1: Join 2 (activate u) -> Join 3 (activate v) -> uf_find -> union
    intro _ m1
      ⟨deg1, seen1, S1, hdeg1L, hseen1L, hSeen1, hDegEq1, hDegO1, hS1nd, hS1len, hS1mem, hm1⟩
    -- Join 2: if (par[u] == 0xFFFFFFFF) { par[u] = u; csz[u] = 1; }
    refine wp_join0 (fun m2 => ∃ par1 csz1,
        par1.length = 2 * h.max_vars.toNat ∧
        csz1.length = 2 * h.max_vars.toNat ∧
        CardUfForest h.cur_vars.toNat par1 ∧
        CardCszInv h.cur_vars.toNat par1 csz1 ∧
        (∀ a b, CardSameRoot h.cur_vars.toNat par0 a b → CardSameRoot h.cur_vars.toNat par1 a b) ∧
        (∃ ru, CardHasRoot h.cur_vars.toNat par1 u.toNat ru) ∧
        (CardMem hp h vs par1 csz1 deg1 seen1 pused ⋆ Frm) m2) ?_ ?_
    · -- Continuation after Join 2: Join 3 (activate v) -> uf_find -> union
      intro _ m2 ⟨par1, csz1, hpar1L, hcsz1L, hFor1, hCsz1, hMono1, hRu1, hm2⟩
      -- Join 3: if (par[v] == 0xFFFFFFFF) { par[v] = v; csz[v] = 1; }
      refine wp_join0 (fun m3 => ∃ par2 csz2,
          par2.length = 2 * h.max_vars.toNat ∧
          csz2.length = 2 * h.max_vars.toNat ∧
          CardUfForest h.cur_vars.toNat par2 ∧
          CardCszInv h.cur_vars.toNat par2 csz2 ∧
          (∀ a b, CardSameRoot h.cur_vars.toNat par1 a b → CardSameRoot h.cur_vars.toNat par2 a b) ∧
          (∃ ru, CardHasRoot h.cur_vars.toNat par2 u.toNat ru) ∧
          (∃ rv, CardHasRoot h.cur_vars.toNat par2 v.toNat rv) ∧
          (CardMem hp h vs par2 csz2 deg1 seen1 pused ⋆ Frm) m3) ?_ ?_
      · -- Continuation after Join 3: ra = uf_find(par, u); rb = uf_find(par, v); union
        intro _ m3 ⟨par2, csz2, hpar2L, hcsz2L, hFor2, hCsz2, hMono2, ⟨ru2, hRu2⟩, ⟨rv2, hRv2⟩, hm3⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            refine card_uf_find hFind hFor2 (by omega) (by rw [hu32_toNat]; exact hRu2) hm3
              fun par3 m4 hpar3L _ hFor3 _ hRoot3 _ _ hm4 => ?_
            have hCsz3 : CardCszInv h.cur_vars.toNat par3 csz2 :=
              cardCszInv_of_uf_find hRoot3 hCsz2
            have hRv3 : CardHasRoot h.cur_vars.toNat par3 v.toNat rv2 :=
              (hRoot3 v.toNat rv2 hv_lt).mpr hRv2
            refine card_uf_find hFind hFor3 (by omega) hRv3 hm4
              fun par4 m5 hpar4L _ hFor4 _ hRoot4 _ _ hm5 => ?_
            have hpar4_len : par4.length = 2 * h.max_vars.toNat := by omega
            have hCsz4 : CardCszInv h.cur_vars.toNat par4 csz2 :=
              cardCszInv_of_uf_find hRoot4 hCsz3
            have hRu4 : CardHasRoot h.cur_vars.toNat par4 u.toNat ru2 :=
              (hRoot4 u.toNat ru2 hu_lt).mpr ((hRoot3 u.toNat ru2 hu_lt).mpr hRu2)
            have hRv4 : CardHasRoot h.cur_vars.toNat par4 v.toNat rv2 :=
              (hRoot4 v.toNat rv2 hv_lt).mpr hRv3
            have hru2_lt : ru2 < h.cur_vars.toNat := cardHasRoot_lt_right hRu4
            have hrv2_lt : rv2 < h.cur_vars.toNat := cardHasRoot_lt_right hRv4
            have hru2_self : par4[ru2]? = some (BitVec.ofNat 32 ru2) := cardHasRoot_root_self hRu4
            have hrv2_self : par4[rv2]? = some (BitVec.ofNat 32 rv2) := cardHasRoot_root_self hRv4
            have hMono04 : ∀ a b, CardSameRoot h.cur_vars.toNat par0 a b →
                CardSameRoot h.cur_vars.toNat par4 a b := fun a b hs =>
              cardSameRoot_of_iff hRoot4 (cardSameRoot_of_iff hRoot3 (hMono2 a b (hMono1 a b hs)))
            -- Join 4: ra != rb -> merge
            refine wp_join_state (fun st : SwapSt => (st.ra, st.rb, ()))
              (fun _ m6 => ∃ par5 csz5,
                par5.length = 2 * h.max_vars.toNat ∧
                csz5.length = 2 * h.max_vars.toNat ∧
                CardUfForest h.cur_vars.toNat par5 ∧
                CardCszInv h.cur_vars.toNat par5 csz5 ∧
                (∀ a b, CardSameRoot h.cur_vars.toNat par4 a b →
                  CardSameRoot h.cur_vars.toNat par5 a b) ∧
                CardSameRoot h.cur_vars.toNat par5 u.toNat v.toNat ∧
                (CardMem hp h vs par5 csz5 deg1 seen1 pused ⋆ Frm) m6) ?_ ?_
            · intro _ _ m6 ⟨par5, csz5, hpar5L, hcsz5L, hFor5, hCsz5, hMono5, hSameUV, hm6⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine hJ_edge par5 csz5 deg1 seen1 m6 hpar5L hcsz5L hdeg1L hseen1L
                    hFor5 hCsz5 hSeen1 hDegEq1 ?_ ?_ hm6
                  · intro w hw hne
                    exact cardDegSound_of_sameRoot_mono (fun a b hs => hMono5 a b (hMono04 a b hs))
                      (hDegO1 w hw hne)
                  · refine ⟨S1, hS1nd, hS1len, fun x hx => ?_⟩
                    obtain ⟨hx_lt, hx_ne, hx_ent, hx_sr, hx_seen⟩ := hS1mem x hx
                    refine ⟨hx_lt, hx_ne, hx_ent, ?_, hx_seen⟩
                    rcases hx_sr with rfl | hsr0
                    · exact hSameUV
                    · exact hMono5 u.toNat x (hMono04 u.toNat x hsr0)
            · intro J4 hJ4
              sym =>
                fsteps_nogrp
                · ftactic =>
                    -- ra != rb
                    have hne_bv : BitVec.ofNat 32 ru2 ≠ BitVec.ofNat 32 rv2 := by assumption
                    have hne_nat : ru2 ≠ rv2 := fun heq => hne_bv (by rw [heq])
                    -- Inner swap join
                    refine wp_join_state (fun st : SwapSt => (st.ra, st.rb, ()))
                      (fun st m6 => m6 = m5 ∧
                        st.ra.toNat < h.cur_vars.toNat ∧ st.rb.toNat < h.cur_vars.toNat ∧
                        st.ra.toNat ≠ st.rb.toNat ∧
                        par4[st.ra.toNat]? = some (BitVec.ofNat 32 st.ra.toNat) ∧
                        par4[st.rb.toNat]? = some (BitVec.ofNat 32 st.rb.toNat) ∧
                        ((st.ra.toNat = ru2 ∧ st.rb.toNat = rv2) ∨
                         (st.ra.toNat = rv2 ∧ st.rb.toNat = ru2))) ?_ ?_
                    · intro _ ⟨ra', rb'⟩ m6
                        ⟨hm6, hra'_lt, hrb'_lt, hne', hra'_self, hrb'_self, hcase⟩
                      dsimp only at hra'_lt hrb'_lt hne' hra'_self hrb'_self hcase
                      rw [hm6]
                      have hra'_bv : ra' = BitVec.ofNat 32 ra'.toNat := by
                        apply BitVec.eq_of_toNat_eq; bv_omega
                      have hcsz_ra : csz2[ra'.toNat]?.getD 0#32 = csz2[ra'.toNat]'(by omega) := by
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                      have hcsz_rb : csz2[rb'.toNat]?.getD 0#32 = csz2[rb'.toNat]'(by omega) := by
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i m_st1 pk_par hpk_par _ _ m_st2 pk_csz hpk_csz _ hm_st2
                          have hpk_par_eq :
                              pk_par = par4.set rb'.toNat (BitVec.ofNat 32 ra'.toNat) := by
                            rw [hpk_par, ← hra'_bv]
                          have hpk_csz_eq : pk_csz =
                              csz2.set ra'.toNat
                                ((csz2[ra'.toNat]?.getD 0#32) +
                                  (csz2[rb'.toNat]?.getD 0#32)) := by
                            rw [hpk_csz, hcsz_ra, hcsz_rb]
                          rw [hpk_par_eq, hpk_csz_eq] at hm_st2
                          obtain ⟨hFor5, hCsz5, hMono5, hMerged5⟩ :=
                            card_union_step hFor4 hCsz4 (by omega) hra'_lt hrb'_lt hne'
                              hra'_self hrb'_self
                          have hSameUV : CardSameRoot h.cur_vars.toNat
                              (par4.set rb'.toNat (BitVec.ofNat 32 ra'.toNat)) u.toNat v.toNat := by
                            have hSu : CardSameRoot h.cur_vars.toNat
                                (par4.set rb'.toNat (BitVec.ofNat 32 ra'.toNat)) u.toNat ru2 :=
                              hMono5 u.toNat ru2 ⟨ru2, hRu4, ⟨0, .refl hru2_lt hru2_self⟩⟩
                            have hSv : CardSameRoot h.cur_vars.toNat
                                (par4.set rb'.toNat (BitVec.ofNat 32 ra'.toNat)) rv2 v.toNat :=
                              hMono5 rv2 v.toNat ⟨rv2, ⟨0, .refl hrv2_lt hrv2_self⟩, hRv4⟩
                            have hSr : CardSameRoot h.cur_vars.toNat
                                (par4.set rb'.toNat (BitVec.ofNat 32 ra'.toNat)) ru2 rv2 := by
                              rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
                              · rw [← ha, ← hb]; exact hMerged5
                              · rw [← ha, ← hb]; exact cardSameRoot_symm hMerged5
                            exact cardSameRoot_trans hCvLt31 hSu
                              (cardSameRoot_trans hCvLt31 hSr hSv)
                          refine ⟨par4.set rb'.toNat (BitVec.ofNat 32 ra'.toNat),
                            csz2.set ra'.toNat
                              ((csz2[ra'.toNat]?.getD 0#32) + (csz2[rb'.toNat]?.getD 0#32)),
                            by simp [hpar4_len], by simp [hcsz2L], hFor5, hCsz5, hMono5, hSameUV,
                            by framecalc using hm_st2⟩
                    · intro J_sw hJ_sw
                      have hru2_toNat : (BitVec.ofNat 32 ru2).toNat = ru2 := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      have hrv2_toNat : (BitVec.ofNat 32 rv2).toNat = rv2 := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact hJ_sw ⟨BitVec.ofNat 32 rv2, BitVec.ofNat 32 ru2⟩ m5
                              ⟨rfl, by dsimp only; rw [hrv2_toNat]; exact hrv2_lt,
                                by dsimp only; rw [hru2_toNat]; exact hru2_lt,
                                by dsimp only; rw [hrv2_toNat, hru2_toNat]; exact Ne.symm hne_nat,
                                by dsimp only; rw [hrv2_toNat]; exact hrv2_self,
                                by dsimp only; rw [hru2_toNat]; exact hru2_self,
                                .inr ⟨hrv2_toNat, hru2_toNat⟩⟩
                        · ftactic =>
                            exact hJ_sw ⟨BitVec.ofNat 32 ru2, BitVec.ofNat 32 rv2⟩ m5
                              ⟨rfl, by dsimp only; rw [hru2_toNat]; exact hru2_lt,
                                by dsimp only; rw [hrv2_toNat]; exact hrv2_lt,
                                by dsimp only; rw [hru2_toNat, hrv2_toNat]; exact hne_nat,
                                by dsimp only; rw [hru2_toNat]; exact hru2_self,
                                by dsimp only; rw [hrv2_toNat]; exact hrv2_self,
                                .inl ⟨hru2_toNat, hrv2_toNat⟩⟩
                · ftactic =>
                    -- ra == rb
                    have heq_bv : BitVec.ofNat 32 ru2 = BitVec.ofNat 32 rv2 := by assumption
                    have heq_nat : ru2 = rv2 := by
                      have ht := congrArg BitVec.toNat heq_bv
                      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
                      exact ht
                    exact hJ4 ⟨BitVec.ofNat 32 ru2, BitVec.ofNat 32 rv2⟩ m5
                      ⟨par4, csz2, hpar4_len, hcsz2L, hFor4, hCsz4, fun _ _ hs => hs,
                        ⟨ru2, hRu4, heq_nat ▸ hRv4⟩, hm5⟩
      · -- Body of Join 3: activate v if par1[v] == 0xFFFFFFFF
        intro J3 hJ3
        sym =>
          fsteps_nogrp
          · ftactic =>
              -- par1[v] == 0xFFFFFFFF
              have hsent_v : par1[v.toNat]? = some 0xFFFFFFFF#32 := by
                have h' : par1[v.toNat] = 4294967295#32 := by assumption
                rw [List.getElem?_eq_getElem (by omega), h']
              rename_i m_v1 pk_pv hpk_pv _ _ m_v2 pk_cv hpk_cv _ hm_v2
              have hpk_pv_eq : pk_pv = par1.set v.toNat (BitVec.ofNat 32 v.toNat) := by
                rw [hpk_pv, ← hv32]
              have hpk_cv_eq : pk_cv = csz1.set v.toNat 1#32 := by
                rw [hpk_cv]
              rw [hpk_pv_eq, hpk_cv_eq] at hm_v2
              obtain ⟨hFor2, hCsz2, hMono2, hRv2⟩ :=
                card_activate_step hFor1 hCsz1 (by omega) hv_lt hsent_v
              obtain ⟨ru1, hru1⟩ := hRu1
              have hRu2 : ∃ ru, CardHasRoot h.cur_vars.toNat
                  (par1.set v.toNat (BitVec.ofNat 32 v.toNat)) u.toNat ru := by
                obtain ⟨r, hr, _⟩ := hMono2 u.toNat u.toNat ⟨ru1, hru1, hru1⟩
                exact ⟨r, hr⟩
              refine ⟨par1.set v.toNat (BitVec.ofNat 32 v.toNat), csz1.set v.toNat 1#32,
                by simp [hpar1L], by simp [hcsz1L], hFor2, hCsz2, hMono2, hRu2, hRv2,
                by framecalc using hm_v2⟩
          · ftactic =>
              -- par1[v] != 0xFFFFFFFF
              have hne_v : par1[v.toNat]'(by omega) ≠ 0xFFFFFFFF#32 := by assumption
              have hRv1 : ∃ rv, CardHasRoot h.cur_vars.toNat par1 v.toNat rv := by
                rcases hFor1.2.2 v.toNat hv_lt with hs | hex
                · exfalso; rw [List.getElem?_eq_getElem (by omega)] at hs
                  exact hne_v (Option.some.inj hs)
                · exact hex
              refine ⟨par1, csz1, hpar1L, hcsz1L, hFor1, hCsz1, fun _ _ hs => hs, hRu1, hRv1, hm2⟩
    · -- Body of Join 2: activate u if par0[u] == 0xFFFFFFFF
      intro J2 hJ2
      sym =>
        fsteps_nogrp
        · ftactic =>
            -- par0[u] == 0xFFFFFFFF
            have hsent_u : par0[u.toNat]? = some 0xFFFFFFFF#32 := by
              have h' : par0[u.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] = 4294967295#32 := by assumption
              have h'' : par0[u.toNat]'(by omega) = 4294967295#32 := by simpa only [hu4] using h'
              rw [List.getElem?_eq_getElem (by omega), h'']
            rename_i m_u1 pk_pu hpk_pu _ _ m_u2 pk_cu hpk_cu _ hm_u2
            have hpk_pu_eq : pk_pu = par0.set u.toNat (BitVec.ofNat 32 u.toNat) := by
              rw [hpk_pu, hu32, show (u * 4#64).toNat / 4 = u.toNat by bv_omega]
            have hpk_cu_eq : pk_cu = csz0.set u.toNat 1#32 := by
              rw [hpk_cu, show (u * 4#64).toNat / 4 = u.toNat by bv_omega]
            rw [hpk_pu_eq, hpk_cu_eq] at hm_u2
            obtain ⟨hFor1, hCsz1, hMono1, hRu1⟩ :=
              card_activate_step hFor0 hCsz0 (by omega) hu_lt hsent_u
            refine ⟨par0.set u.toNat (BitVec.ofNat 32 u.toNat), csz0.set u.toNat 1#32,
              by simp [hparL0], by simp [hcszL0], hFor1, hCsz1, hMono1, hRu1,
              by framecalc using hm_u2⟩
        · ftactic =>
            -- par0[u] != 0xFFFFFFFF
            have hne_u : par0[u.toNat]'(by omega) ≠ 0xFFFFFFFF#32 := by
              have h' : par0[u.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] ≠ 4294967295#32 := by assumption
              simpa only [hu4] using h'
            have hRu0 : ∃ ru, CardHasRoot h.cur_vars.toNat par0 u.toNat ru := by
              rcases hFor0.2.2 u.toNat hu_lt with hs | hex
              · exfalso; rw [List.getElem?_eq_getElem (by omega)] at hs
                exact hne_u (Option.some.inj hs)
              · exact hex
            refine ⟨par0, csz0, hparL0, hcszL0, hFor0, hCsz0, fun _ _ hs => hs, hRu0, hm1⟩
  · -- Body of Join 1: if (seen0[v] != (u32)u) { seen0[v] = (u32)u; deg0[u] += 1; }
    intro J1 hJ1
    rcases hDegU0 with ⟨S0, hS0nd, hS0len, hS0mem⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
          -- seen0[v] != (u32)u
          have hne_seen : seen0[v.toNat]'(by omega) ≠ BitVec.ofNat 32 u.toNat := by
            have h' : seen0[v.toNat] ≠ BitVec.setWidth 32 u := by assumption
            rw [hu32] at h'; exact h'
          have hv_not_mem : v.toNat ∉ S0 := by
            intro hmem
            have hsv := (hS0mem v.toNat hmem).2.2.2.2
            rw [List.getElem?_eq_getElem (by omega)] at hsv
            exact hne_seen (Option.some.inj hsv)
          have hS0_lt : S0.length < h.cur_vars.toNat :=
            nodup_range_lt_of_not_mem hS0nd (fun x hx => (hS0mem x hx).1) hv_lt hv_not_mem
          have hdeg_u_get : deg0[u.toNat]?.getD 0#32 = deg0[u.toNat]'(by omega) := by
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          rename_i m_s1 pk_s hpk_s _ _ m_s2 pk_d hpk_d _ hm_s2
          have hpk_s_eq : pk_s = seen0.set v.toNat (BitVec.ofNat 32 u.toNat) := by
            rw [hpk_s, hu32]
          have hpk_d_eq : pk_d = deg0.set u.toNat ((deg0[u.toNat]'(by omega)) + 1#32) := by
            rw [hpk_d]
            have hidx : (u * 4#64).toNat / 4 = u.toNat := by bv_omega
            simp only [hidx]
          rw [hpk_s_eq, hpk_d_eq] at hm_s2
          refine ⟨deg0.set u.toNat ((deg0[u.toNat]'(by omega)) + 1#32),
            seen0.set v.toNat (BitVec.ofNat 32 u.toNat), v.toNat :: S0,
            by simp [hdegL0], by simp [hseenL0], ?_, ?_, ?_,
            List.nodup_cons.mpr ⟨hv_not_mem, hS0nd⟩, ?_, ?_, by framecalc using hm_s2⟩
          · intro w hw
            by_cases hwv : w = v.toNat
            · subst hwv; right
              rw [List.getElem?_set_self (by omega), Option.getD_some,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              omega
            · rw [List.getElem?_set_ne (Ne.symm hwv)]
              exact hSeen0 w hw
          · intro w hne
            exact List.getElem?_set_ne (Ne.symm hne)
          · intro w hw hne
            exact cardDegSound_set_deg_ne (Ne.symm hne) (hDegOther0 w hw hne)
          · rw [List.length_cons, List.getElem?_set_self (by omega), Option.getD_some,
              BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [hdeg_u_get] at hS0len
            omega
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxS0
            · refine ⟨hv_lt, hvu_ne, hEntUV, .inl rfl, List.getElem?_set_self (by omega)⟩
            · obtain ⟨h1, h2, h3, h4, h5⟩ := hS0mem x hxS0
              have hxv : v.toNat ≠ x := fun heq => hv_not_mem (heq ▸ hxS0)
              exact ⟨h1, h2, h3, .inr h4, by rw [List.getElem?_set_ne hxv]; exact h5⟩
      · ftactic =>
          -- seen0[v] == (u32)u
          refine ⟨deg0, seen0, S0, hdegL0, hseenL0, hSeen0, fun _ _ => rfl, hDegOther0,
            hS0nd, hS0len,
            fun x hx => let ⟨h1, h2, h3, h4, h5⟩ := hS0mem x hx; ⟨h1, h2, h3, .inr h4, h5⟩,
            hm0⟩

/-! ## 2. `card_pass1_watch_wp` -/

private structure Pass1WatchSt where
  anyE : Bool
  p : BitVec 64
  par : List (BitVec 32)
  csz : List (BitVec 32)
  deg : List (BitVec 32)
  seen : List (BitVec 32)

/-- FrameCalc WP proof for `cardPass1WatchExpr`: scans the 2WL watch slice `wstk[off ..< end)`
of literal `2 * u + 1`. -/
public theorem card_pass1_watch_wp {Γ : Env}
    (hFind : Γ.Has "vibesat_card_uf_find" vibesatCardUfFindSpec)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {par0 csz0 deg0 seen0 pused : List (BitVec 32)} {Frm : Mem 64 → Prop} {m0 : Mem 64}
    {u offBv endBv : BitVec 64} {anyE0 : Bool}
    {J_watch : Cont [.bool]} {Q : Post [i64]} {X : XPost}
    (hb : SearchHdrBounds h)
    (hvalsL : vs.values.length = 2 * h.max_vars.toNat)
    (hwstkL : vs.watch_stk.length = h.wcap.toNat)
    (hu_lt : u.toNat < h.cur_vars.toNat)
    (hoff_le : offBv.toNat ≤ endBv.toNat)
    (hend_le : endBv.toNat ≤ h.wlen.toNat)
    (hSlice0 : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      (2 * u.toNat + 1) offBv.toNat (endBv.toNat - offBv.toNat))
    (hparL0 : par0.length = 2 * h.max_vars.toNat)
    (hcszL0 : csz0.length = 2 * h.max_vars.toNat)
    (hdegL0 : deg0.length = 2 * h.max_vars.toNat)
    (hseenL0 : seen0.length = h.cur_vars.toNat)
    (hFor0 : CardUfForest h.cur_vars.toNat par0)
    (hCsz0 : CardCszInv h.cur_vars.toNat par0 csz0)
    (hSeen0 : CardSeenBound h.cur_vars.toNat seen0 (u.toNat + 1))
    (hDegOther0 : ∀ w < h.cur_vars.toNat, w ≠ u.toNat →
      CardDegSound F_cur h.cur_vars.toNat par0 deg0 w)
    (hDegU0 : ∃ S : List Nat, S.Nodup ∧ S.length = (deg0[u.toNat]?.getD 0#32).toNat ∧
      ∀ x ∈ S, x < h.cur_vars.toNat ∧ x ≠ u.toNat ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * u.toNat + 1, 2 * x + 1]) ∧
        CardSameRoot h.cur_vars.toNat par0 u.toNat x ∧
        seen0[x]? = some (BitVec.ofNat 32 u.toNat))
    (hm0 : (CardMem hp h vs par0 csz0 deg0 seen0 pused ⋆ Frm) m0)
    (hJ_watch : ∀ anyEN parN cszN degN seenN mN,
      parN.length = 2 * h.max_vars.toNat →
      cszN.length = 2 * h.max_vars.toNat →
      degN.length = 2 * h.max_vars.toNat →
      seenN.length = h.cur_vars.toNat →
      CardUfForest h.cur_vars.toNat parN →
      CardCszInv h.cur_vars.toNat parN cszN →
      CardSeenBound h.cur_vars.toNat seenN (u.toNat + 1) →
      (∀ w, w ≠ u.toNat → degN[w]? = deg0[w]?) →
      (∀ w < h.cur_vars.toNat, CardDegSound F_cur h.cur_vars.toNat parN degN w) →
      (CardMem hp h vs parN cszN degN seenN pused ⋆ Frm) mN →
      J_watch (anyEN, ()) mN) :
    wp Γ Q X
      (cardPass1WatchExpr (h.cur_vars * 2#64) h.values h.watch_stk
        h.work_stk1 h.work_stk2 h.wsort h.tarjan_reach u endBv anyE0 offBv J_watch) m0 := by
  have hMvLt : h.max_vars.toNat < 2 * dimacsBound := hb.dense.max_vars_lt
  have hCvLe : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have hWcapLt : h.wcap.toNat < 2 * dimacsBound := hb.dense.wcap_lt
  have hWlenLe : h.wlen.toNat ≤ h.wcap.toNat := hb.dense.wlen_le
  have hCvLt31 : h.cur_vars.toNat < 2 ^ 31 := by unfold dimacsBound at hMvLt; omega
  have hNlits : (h.cur_vars * 2#64).toNat = 2 * h.cur_vars.toNat := by
    unfold dimacsBound at hMvLt; bv_omega
  dsimp only [cardPass1WatchExpr]
  refine wp_while_state (fun st : Pass1WatchSt => (st.anyE, st.p, ()))
    (fun st => endBv.toNat - st.p.toNat)
    (fun st ml =>
      st.p.toNat ≤ endBv.toNat ∧
      WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
        (2 * u.toNat + 1) st.p.toNat (endBv.toNat - st.p.toNat) ∧
      st.par.length = 2 * h.max_vars.toNat ∧
      st.csz.length = 2 * h.max_vars.toNat ∧
      st.deg.length = 2 * h.max_vars.toNat ∧
      st.seen.length = h.cur_vars.toNat ∧
      CardUfForest h.cur_vars.toNat st.par ∧
      CardCszInv h.cur_vars.toNat st.par st.csz ∧
      CardSeenBound h.cur_vars.toNat st.seen (u.toNat + 1) ∧
      (∀ w, w ≠ u.toNat → st.deg[w]? = deg0[w]?) ∧
      (∀ w < h.cur_vars.toNat, w ≠ u.toNat →
        CardDegSound F_cur h.cur_vars.toNat st.par st.deg w) ∧
      CardDegUInv F_cur h.cur_vars.toNat st.par st.deg st.seen u.toNat ∧
      (CardMem hp h vs st.par st.csz st.deg st.seen pused ⋆ Frm) ml)
    (fun _ hJw =>
      hJw ⟨anyE0, offBv, par0, csz0, deg0, seen0⟩ m0
        ⟨hoff_le, hSlice0, hparL0, hcszL0, hdegL0, hseenL0, hFor0, hCsz0, hSeen0,
          fun _ _ => rfl, hDegOther0, hDegU0, hm0⟩)
    (fun _ ⟨anyC, pC, parC, cszC, degC, seenC⟩ ml
      ⟨hp_le, hSliceC, hparL, hcszL, hdegL, hseenL, hForC, hCszC, hSeenC,
        hDegEqC, hDegOC, hDegUC, hmC⟩ ih => ?_)
  dsimp only [Blocks.get] at hp_le hSliceC hparL hcszL hdegL hseenL hForC hCszC hSeenC
  dsimp only [Blocks.get] at hDegEqC hDegOC hDegUC hmC ⊢
  sym =>
    fsteps_nogrp
    · ftactic =>
        -- pC < endBv
        have hp_lt : pC.toNat < endBv.toNat := by bv_omega
        have hp4 : pC.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = pC.toNat := by
          unfold dimacsBound at hWcapLt; omega
        obtain ⟨w0, hw0, hcases⟩ := watchSliceOk_cases hSliceC (by omega)
        have hw0_eq : vs.watch_stk[pC.toNat]'(by omega) = w0 := by
          rw [List.getElem?_eq_getElem (by omega)] at hw0
          exact Option.some.inj hw0
        -- Outer join inside watch loop: carries (anyN, pN, parN, cszN, degN, seenN)
        refine wp_join_state (fun st : Pass1WatchSt => (st.anyE, st.p, ()))
          (fun st m' =>
            pC.toNat < st.p.toNat ∧ st.p.toNat ≤ endBv.toNat ∧
            WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
              (2 * u.toNat + 1) st.p.toNat (endBv.toNat - st.p.toNat) ∧
            st.par.length = 2 * h.max_vars.toNat ∧
            st.csz.length = 2 * h.max_vars.toNat ∧
            st.deg.length = 2 * h.max_vars.toNat ∧
            st.seen.length = h.cur_vars.toNat ∧
            CardUfForest h.cur_vars.toNat st.par ∧
            CardCszInv h.cur_vars.toNat st.par st.csz ∧
            CardSeenBound h.cur_vars.toNat st.seen (u.toNat + 1) ∧
            (∀ w, w ≠ u.toNat → st.deg[w]? = deg0[w]?) ∧
            (∀ w < h.cur_vars.toNat, w ≠ u.toNat →
              CardDegSound F_cur h.cur_vars.toNat st.par st.deg w) ∧
            CardDegUInv F_cur h.cur_vars.toNat st.par st.deg st.seen u.toNat ∧
            (CardMem hp h vs st.par st.csz st.deg st.seen pused ⋆ Frm) m') ?_ ?_
        · intro _ stN m'
            ⟨hp_inc, hpN_le, hSlN, hpNL, hcNL, hdNL, hsNL, hFN, hCN, hSN, hDEqN, hDON, hDUN, hmN⟩
          exact ih stN m' (by dsimp only; omega)
            ⟨hpN_le, hSlN, hpNL, hcNL, hdNL, hsNL, hFN, hCN, hSN, hDEqN, hDON, hDUN, hmN⟩
        · intro J_out hJ_out
          sym =>
            fsteps_nogrp
            · ftactic =>
                -- binary watch: (w0 &&& 0x80000000) != 0
                have hbin : (w0 &&& 0x80000000#32) ≠ 0#32 := by
                  have h' :
                      (vs.watch_stk[pC.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] &&&
                        2147483648#32) ≠ 0#32 := by
                    assumption
                  simpa only [hp4, hw0_eq] using h'
                rcases hcases with ⟨_, hl1_lt, hEnt, hRest⟩ | ⟨hlg, _, _⟩
                · have hp1 : (pC + 1#64).toNat = pC.toNat + 1 := by
                    unfold dimacsBound at hWcapLt; bv_omega
                  have hRest' : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
                      vs.arena vs.watch_stk (2 * u.toNat + 1) (pC + 1#64).toNat
                      (endBv.toNat - (pC + 1#64).toNat) := by
                    rw [hp1]
                    simpa [show endBv.toNat - pC.toNat - 1 = endBv.toNat - (pC.toNat + 1) by omega]
                      using hRest
                  -- Inner join inside binary watch: carries (anyN, parN, cszN, degN, seenN)
                  refine wp_join_state (fun st : Bool × List (BitVec 32) × List (BitVec 32) ×
                      List (BitVec 32) × List (BitVec 32) => (st.1, ()))
                    (fun st m' =>
                      st.2.1.length = 2 * h.max_vars.toNat ∧
                      st.2.2.1.length = 2 * h.max_vars.toNat ∧
                      st.2.2.2.1.length = 2 * h.max_vars.toNat ∧
                      st.2.2.2.2.length = h.cur_vars.toNat ∧
                      CardUfForest h.cur_vars.toNat st.2.1 ∧
                      CardCszInv h.cur_vars.toNat st.2.1 st.2.2.1 ∧
                      CardSeenBound h.cur_vars.toNat st.2.2.2.2 (u.toNat + 1) ∧
                      (∀ w, w ≠ u.toNat → st.2.2.2.1[w]? = deg0[w]?) ∧
                      (∀ w < h.cur_vars.toNat, w ≠ u.toNat →
                        CardDegSound F_cur h.cur_vars.toNat st.2.1 st.2.2.2.1 w) ∧
                      CardDegUInv F_cur h.cur_vars.toNat st.2.1 st.2.2.2.1 st.2.2.2.2 u.toNat ∧
                      (CardMem hp h vs st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 pused ⋆ Frm) m') ?_ ?_
                  · intro _ ⟨anyN, parN, cszN, degN, seenN⟩ m'
                      ⟨hpNL, hcNL, hdNL, hsNL, hFN, hCN, hSN, hDEqN, hDON, hDUN, hmN⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hJ_out ⟨anyN, pC + 1#64, parN, cszN, degN, seenN⟩ m'
                          ⟨by dsimp only; omega, by dsimp only; omega, hRest',
                            hpNL, hcNL, hdNL, hsNL, hFN, hCN, hSN, hDEqN, hDON, hDUN, hmN⟩
                  · intro J_bin hJ_bin
                    let l1Bv : BitVec 64 := BitVec.setWidth 64 (w0 &&& 0x7FFFFFFF#32)
                    have hl1_toNat : l1Bv.toNat = (w0 &&& 0x7FFFFFFF#32).toNat := by
                      dsimp only [l1Bv]; bv_omega
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          -- l1 < nlits, l1 & 1 != 0, vals[l1] == 0
                          have hl1_odd_bv : (l1Bv &&& 1#64) ≠ 0#64 := by
                            have h' :
                                (BitVec.setWidth 64
                                    (vs.watch_stk[pC.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] &&&
                                      2147483647#32) &&&
                                  1#64) ≠ 0#64 := by
                              assumption
                            simpa only [hp4, hw0_eq] using h'
                          have hl1_odd : (w0 &&& 0x7FFFFFFF#32).toNat % 2 = 1 := by
                            rw [← hl1_toNat]; exact (bv64_and1_ne0_iff l1Bv).mp hl1_odd_bv
                          -- Innermost join around v != u
                          refine wp_join_state
                            (fun st : Bool × List (BitVec 32) × List (BitVec 32) ×
                              List (BitVec 32) × List (BitVec 32) => (st.1, ()))
                            (fun st m' =>
                              st.2.1.length = 2 * h.max_vars.toNat ∧
                              st.2.2.1.length = 2 * h.max_vars.toNat ∧
                              st.2.2.2.1.length = 2 * h.max_vars.toNat ∧
                              st.2.2.2.2.length = h.cur_vars.toNat ∧
                              CardUfForest h.cur_vars.toNat st.2.1 ∧
                              CardCszInv h.cur_vars.toNat st.2.1 st.2.2.1 ∧
                              CardSeenBound h.cur_vars.toNat st.2.2.2.2 (u.toNat + 1) ∧
                              (∀ w, w ≠ u.toNat → st.2.2.2.1[w]? = deg0[w]?) ∧
                              (∀ w < h.cur_vars.toNat, w ≠ u.toNat →
                                CardDegSound F_cur h.cur_vars.toNat st.2.1 st.2.2.2.1 w) ∧
                              CardDegUInv F_cur h.cur_vars.toNat st.2.1 st.2.2.2.1
                                st.2.2.2.2 u.toNat ∧
                              (CardMem hp h vs st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2
                                pused ⋆ Frm) m') ?_ ?_
                          · intro _ stN m' hst
                            exact hJ_bin stN m' hst
                          · intro J_vu hJ_vu
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  -- v != u: call card_pass1_edge_wp!
                                  let vBv : BitVec 32 := BitVec.setWidth 32
                                    (BitVec.setWidth 64
                                        (vs.watch_stk[pC.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] &&&
                                          2147483647#32) >>>
                                      BitVec.signExtend 64 1#32)
                                  have hv_toNat : vBv.toNat = (w0 &&& 0x7FFFFFFF#32).toNat / 2 := by
                                    dsimp only [vBv]
                                    simp only [hp4, hw0_eq]
                                    rw [BitVec.toNat_setWidth, bv64_ushr1_toNat, ← hl1_toNat]
                                    rw [hl1_toNat, Nat.mod_eq_of_lt (by omega)]
                                  have hv_lt : vBv.toNat < h.cur_vars.toNat := by omega
                                  have hvu_ne : vBv.toNat ≠ u.toNat := by
                                    have h' : BitVec.setWidth 64 vBv ≠ u := by assumption
                                    intro heq; apply h'
                                    apply BitVec.eq_of_toNat_eq
                                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                                    exact heq
                                  have hEntUV : (cnfOfClauses F_cur).EntailsClause
                                      (cnfClause [2 * u.toNat + 1, 2 * vBv.toNat + 1]) := by
                                    have : 2 * vBv.toNat + 1 =
                                        (w0 &&& 0x7FFFFFFF#32).toNat := by omega
                                    rw [this]; exact hEnt
                                  exact card_pass1_edge_wp hFind hb hu_lt hv_lt hvu_ne hEntUV
                                    hparL hcszL hdegL hseenL hForC hCszC hSeenC hDegOC hDegUC hmC
                                    fun parN cszN degN seenN mN hpNL hcNL hdNL hsNL hFN hCN hSN
                                      hDEq1 hDON hDUN hmN =>
                                      hJ_vu (true, parN, cszN, degN, seenN) mN
                                        ⟨hpNL, hcNL, hdNL, hsNL, hFN, hCN, hSN,
                                          fun w hne => (hDEq1 w hne).trans (hDegEqC w hne),
                                          hDON, hDUN, hmN⟩
                              · ftactic =>
                                  -- v == u
                                  exact hJ_vu (anyC, parC, cszC, degC, seenC) ml
                                    ⟨hparL, hcszL, hdegL, hseenL, hForC, hCszC, hSeenC,
                                      hDegEqC, hDegOC, hDegUC, hmC⟩
                      · ftactic =>
                          -- vals[l1] != 0
                          exact hJ_bin (anyC, parC, cszC, degC, seenC) ml
                            ⟨hparL, hcszL, hdegL, hseenL, hForC, hCszC, hSeenC,
                              hDegEqC, hDegOC, hDegUC, hmC⟩
                      · ftactic =>
                          -- l1 & 1 == 0
                          exact hJ_bin (anyC, parC, cszC, degC, seenC) ml
                            ⟨hparL, hcszL, hdegL, hseenL, hForC, hCszC, hSeenC,
                              hDegEqC, hDegOC, hDegUC, hmC⟩
                · exact absurd hlg hbin
            · ftactic =>
                -- large watch: (w0 &&& 0x80000000) == 0 -> p += 2
                have hlg : (w0 &&& 0x80000000#32) = 0#32 := by
                  have h' :
                      (vs.watch_stk[pC.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] &&&
                        2147483648#32) = 0#32 := by
                    assumption
                  simpa only [hp4, hw0_eq] using h'
                rcases hcases with ⟨hbin, _, _, _⟩ | ⟨_, h2le, hRest⟩
                · exact absurd hlg hbin
                · have hp2 : (pC + 2#64).toNat = pC.toNat + 2 := by
                    unfold dimacsBound at hWcapLt; bv_omega
                  have hRest' : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
                      vs.arena vs.watch_stk (2 * u.toNat + 1) (pC + 2#64).toNat
                      (endBv.toNat - (pC + 2#64).toNat) := by
                    rw [hp2]
                    simpa [show endBv.toNat - pC.toNat - 2 = endBv.toNat - (pC.toNat + 2) by omega]
                      using hRest
                  exact hJ_out ⟨anyC, pC + 2#64, parC, cszC, degC, seenC⟩ ml
                    ⟨by dsimp only; omega, by dsimp only; omega, hRest',
                      hparL, hcszL, hdegL, hseenL, hForC, hCszC, hSeenC,
                      hDegEqC, hDegOC, hDegUC, hmC⟩
    · ftactic =>
        -- pC >= endBv -> exit watch loop
        have hDegAll : ∀ w < h.cur_vars.toNat, CardDegSound F_cur h.cur_vars.toNat parC degC w := by
          intro w hw
          by_cases hwu : w = u.toNat
          · subst hwu; exact cardDegUInv_to_sound hDegUC
          · exact hDegOC w hw hwu
        exact hJ_watch anyC parC cszC degC seenC ml hparL hcszL hdegL hseenL
          hForC hCszC hSeenC hDegEqC hDegAll hmC

/-! ## 3. `card_pass1_outer_wp` -/

private structure Pass1OuterSt where
  anyE : Bool
  u : BitVec 64
  par : List (BitVec 32)
  csz : List (BitVec 32)
  deg : List (BitVec 32)
  seen : List (BitVec 32)

/-- FrameCalc WP proof for `cardPass1OuterExpr`: builds the negative-binary AMO graph and
union-find forest over `0 ..< cv`, returning `1ULL` if no edge was found, else running
`afterPass1`. -/
public theorem card_pass1_outer_wp {Γ : Env}
    (hFind : Γ.Has "vibesat_card_uf_find" vibesatCardUfFindSpec)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {par0 csz0 deg0 seen0 pused : List (BitVec 32)} {Frm : Mem 64 → Prop} {m0 : Mem 64}
    {afterPass1 : Expr Val Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hb : SearchHdrBounds h)
    (hl : ArrLensOk h preprocessArrs vs)
    (hWatches : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hparL0 : par0.length = 2 * h.max_vars.toNat)
    (hcszL0 : csz0.length = 2 * h.max_vars.toNat)
    (hdegL0 : deg0.length = 2 * h.max_vars.toNat)
    (hseenL0 : seen0.length = h.cur_vars.toNat)
    (hFor0 : CardUfForest h.cur_vars.toNat par0)
    (hCsz0 : CardCszInv h.cur_vars.toNat par0 csz0)
    (hSeen0 : CardSeenBound h.cur_vars.toNat seen0 0)
    (hDeg0 : ∀ w < h.cur_vars.toNat, deg0[w]? = some 0#32)
    (hm0 : (CardMem hp h vs par0 csz0 deg0 seen0 pused ⋆ Frm) m0)
    (hRet1 : ∀ par' csz' deg' seen' m',
      par'.length = 2 * h.max_vars.toNat →
      csz'.length = 2 * h.max_vars.toNat →
      deg'.length = 2 * h.max_vars.toNat →
      seen'.length = h.cur_vars.toNat →
      (CardMem hp h vs par' csz' deg' seen' pused ⋆ Frm) m' →
      Q (1#64, ()) m')
    (hafter : ∀ par' csz' deg' seen' m',
      par'.length = 2 * h.max_vars.toNat →
      csz'.length = 2 * h.max_vars.toNat →
      deg'.length = 2 * h.max_vars.toNat →
      seen'.length = h.cur_vars.toNat →
      CardUfForest h.cur_vars.toNat par' →
      CardCszInv h.cur_vars.toNat par' csz' →
      (∀ w < h.cur_vars.toNat, CardDegSound F_cur h.cur_vars.toNat par' deg' w) →
      (CardMem hp h vs par' csz' deg' seen' pused ⋆ Frm) m' →
      wp Γ Q X afterPass1 m') :
    wp Γ Q X
      (cardPass1OuterExpr hp h.cur_vars (h.cur_vars * 2#64) h.values h.watch_vec h.watch_stk
        h.work_stk1 h.work_stk2 h.wsort h.tarjan_reach afterPass1) m0 := by
  have hMvLt : h.max_vars.toNat < 2 * dimacsBound := hb.dense.max_vars_lt
  have hCvLe : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.dense.cur_vars_le
  have hWcapLt : h.wcap.toNat < 2 * dimacsBound := hb.dense.wcap_lt
  have hWlenLe : h.wlen.toNat ≤ h.wcap.toNat := hb.dense.wlen_le
  have hCvLt31 : h.cur_vars.toNat < 2 ^ 31 := by unfold dimacsBound at hMvLt; omega
  have hvalsL : vs.values.length = 2 * h.max_vars.toNat := hl .values (by decide)
  have hwvecL : vs.watch_vec.length = 4 * h.max_vars.toNat := hl .watch_vec (by decide)
  have hwstkL : vs.watch_stk.length = h.wcap.toNat := hl .watch_stk (by decide)
  dsimp only [cardPass1OuterExpr]
  refine wp_while_state (fun st : Pass1OuterSt => (st.anyE, st.u, ()))
    (fun st => h.cur_vars.toNat - st.u.toNat)
    (fun st ml =>
      st.u.toNat ≤ h.cur_vars.toNat ∧
      st.par.length = 2 * h.max_vars.toNat ∧
      st.csz.length = 2 * h.max_vars.toNat ∧
      st.deg.length = 2 * h.max_vars.toNat ∧
      st.seen.length = h.cur_vars.toNat ∧
      CardUfForest h.cur_vars.toNat st.par ∧
      CardCszInv h.cur_vars.toNat st.par st.csz ∧
      CardSeenBound h.cur_vars.toNat st.seen st.u.toNat ∧
      (∀ w < h.cur_vars.toNat, CardDegSound F_cur h.cur_vars.toNat st.par st.deg w) ∧
      (∀ w, st.u.toNat ≤ w → w < h.cur_vars.toNat → st.deg[w]? = some 0#32) ∧
      (CardMem hp h vs st.par st.csz st.deg st.seen pused ⋆ Frm) ml)
    (fun _ hJw =>
      hJw ⟨false, 0#64, par0, csz0, deg0, seen0⟩ m0
        ⟨Nat.zero_le _, hparL0, hcszL0, hdegL0, hseenL0, hFor0, hCsz0, hSeen0,
          fun w hw => cardDegSound_zero (hDeg0 w hw), fun w _ hw => hDeg0 w hw, hm0⟩)
    (fun _ ⟨anyC, u, parC, cszC, degC, seenC⟩ ml
      ⟨hu_le, hparL, hcszL, hdegL, hseenL, hForC, hCszC, hSeenC, hDegC, hDegZeroC, hmC⟩ ih => ?_)
  dsimp only [Blocks.get] at hu_le hparL hcszL hdegL hseenL hForC hCszC hSeenC hDegC hDegZeroC hmC ⊢
  sym =>
    fsteps_nogrp
    · ftactic =>
        -- u < cv
        have hu_lt : u.toNat < h.cur_vars.toNat := by bv_omega
        have hu1 : (u + 1#64).toNat = u.toNat + 1 := by bv_omega
        have hnegu : ((u <<< (1 : Nat)) ||| 1#64).toNat = 2 * u.toNat + 1 :=
          bv64_shl1_or1_toNat (by omega)
        -- Outer per-u join: carries (anyN, parN, cszN, degN, seenN)
        refine wp_join_state (fun st : Bool × List (BitVec 32) × List (BitVec 32) ×
            List (BitVec 32) × List (BitVec 32) => (st.1, ()))
          (fun st m' =>
            st.2.1.length = 2 * h.max_vars.toNat ∧
            st.2.2.1.length = 2 * h.max_vars.toNat ∧
            st.2.2.2.1.length = 2 * h.max_vars.toNat ∧
            st.2.2.2.2.length = h.cur_vars.toNat ∧
            CardUfForest h.cur_vars.toNat st.2.1 ∧
            CardCszInv h.cur_vars.toNat st.2.1 st.2.2.1 ∧
            CardSeenBound h.cur_vars.toNat st.2.2.2.2 (u.toNat + 1) ∧
            (∀ w < h.cur_vars.toNat, CardDegSound F_cur h.cur_vars.toNat st.2.1 st.2.2.2.1 w) ∧
            (∀ w, u.toNat + 1 ≤ w → w < h.cur_vars.toNat → st.2.2.2.1[w]? = some 0#32) ∧
            (CardMem hp h vs st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 pused ⋆ Frm) m') ?_ ?_
        · intro _ ⟨anyN, parN, cszN, degN, seenN⟩ m'
            ⟨hpNL, hcNL, hdNL, hsNL, hFN, hCN, hSN, hDN, hDZN, hmN⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ih ⟨anyN, u + 1#64, parN, cszN, degN, seenN⟩ m' (by dsimp only; bv_omega)
                ⟨by dsimp only; omega, hpNL, hcNL, hdNL, hsNL, hFN, hCN,
                  by dsimp only; rw [hu1]; exact hSN,
                  hDN, by dsimp only; rw [hu1]; exact hDZN, hmN⟩
        · intro J_u hJ_u
          have hSeenMono : CardSeenBound h.cur_vars.toNat seenC (u.toNat + 1) := by
            intro w hw
            rcases hSeenC w hw with hs | hlt
            · exact .inl hs
            · exact .inr (by omega)
          have hDegU0 : CardDegUInv F_cur h.cur_vars.toNat parC degC seenC u.toNat := by
            refine ⟨[], List.nodup_nil, ?_, fun _ h => nomatch h⟩
            rw [hDegZeroC u.toNat (Nat.le_refl _) hu_lt]; rfl
          let negU : BitVec 64 := (u <<< (1 : Nat)) ||| 1#64
          have hnegU_lt : negU.toNat < 2 * h.cur_vars.toNat := by dsimp only [negU]; omega
          have hshl_negU : (negU <<< (1 : Nat)).toNat = 2 * (2 * u.toNat + 1) := by
            rw [bv64_shl1_toNat (by omega), hnegu]
          have hshl1_negU : ((negU <<< (1 : Nat)) + 1#64).toNat =
              2 * (2 * u.toNat + 1) + 1 := by
            rw [bv64_shl1_add1_toNat (by omega), hnegu]
          have hidx0 : ((u <<< (1 : Nat) ||| 1#64) <<< (1 : Nat) * 4#64).toNat / 4 =
              2 * (2 * u.toNat + 1) := by
            rw [BitVec.toNat_mul, hshl_negU]; unfold dimacsBound at hMvLt; simp; omega
          have hidx0' :
              ((u <<< (1 : Nat) ||| 1#64) <<< (1 : Nat)).toNat *
                (4 % 2 ^ 64) % 2 ^ 64 / 4 =
              2 * (2 * u.toNat + 1) := by
            rw [hshl_negU]; unfold dimacsBound at hMvLt; omega
          have hidx1 : (((u <<< (1 : Nat) ||| 1#64) <<< (1 : Nat) + 1#64) * 4#64).toNat / 4 =
              2 * (2 * u.toNat + 1) + 1 := by
            rw [BitVec.toNat_mul, hshl1_negU]; unfold dimacsBound at hMvLt; simp; omega
          have hidx1' :
              (((u <<< (1 : Nat) ||| 1#64) <<< (1 : Nat)).toNat + 1) % 2 ^ 64 *
                (4 % 2 ^ 64) % 2 ^ 64 / 4 =
              2 * (2 * u.toNat + 1) + 1 := by
            rw [hshl_negU]; unfold dimacsBound at hMvLt; omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                -- vals[neg_u] == 0: now load wvec[2*neg_u], wvec[2*neg_u+1], check bounds
                refine wp_join_state (fun st : Bool × List (BitVec 32) × List (BitVec 32) ×
                    List (BitVec 32) × List (BitVec 32) => (st.1, ()))
                  (fun st m' =>
                    st.2.1.length = 2 * h.max_vars.toNat ∧
                    st.2.2.1.length = 2 * h.max_vars.toNat ∧
                    st.2.2.2.1.length = 2 * h.max_vars.toNat ∧
                    st.2.2.2.2.length = h.cur_vars.toNat ∧
                    CardUfForest h.cur_vars.toNat st.2.1 ∧
                    CardCszInv h.cur_vars.toNat st.2.1 st.2.2.1 ∧
                    CardSeenBound h.cur_vars.toNat st.2.2.2.2 (u.toNat + 1) ∧
                    (∀ w < h.cur_vars.toNat,
                      CardDegSound F_cur h.cur_vars.toNat st.2.1 st.2.2.2.1 w) ∧
                    (∀ w, u.toNat + 1 ≤ w → w < h.cur_vars.toNat → st.2.2.2.1[w]? = some 0#32) ∧
                    (CardMem hp h vs st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 pused ⋆ Frm) m') ?_ ?_
                · intro _ stN m' hst
                  exact hJ_u stN m' hst
                · intro J_w hJ_w
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        -- off <= h.wlen && wsz <= h.wlen - off -> call card_pass1_watch_wp!
                        let offBv : BitVec 64 := BitVec.setWidth 64
                          (vs.watch_vec[
                              ((u <<< (1 : Nat) ||| 1#64) <<< (1 : Nat) * 4#64).toNat / 4]'(by
                            rw [hidx0]; omega))
                        let wszBv : BitVec 64 := BitVec.setWidth 64
                          (vs.watch_vec[
                              (((u <<< (1 : Nat) ||| 1#64) <<< (1 : Nat) + 1#64) *
                                4#64).toNat / 4]'(by
                            rw [hidx1]; omega))
                        have hoff_eq : offBv.toNat = watchOff vs.watch_vec (2 * u.toNat + 1) := by
                          dsimp only [offBv, watchOff]
                          simp only [hidx0,
                            List.getElem?_eq_getElem
                              (by omega : 2 * (2 * u.toNat + 1) < vs.watch_vec.length),
                            Option.getD_some]
                          bv_omega
                        have hwsz_eq : wszBv.toNat = watchSize vs.watch_vec (2 * u.toNat + 1) := by
                          dsimp only [wszBv, watchSize]
                          simp only [hidx1,
                            List.getElem?_eq_getElem
                              (by omega : 2 * (2 * u.toNat + 1) + 1 < vs.watch_vec.length),
                            Option.getD_some]
                          bv_omega
                        have hoff_le_wlen : offBv.toNat ≤ h.wlen.toNat := by
                          have h' :
                              vs.watch_vec[
                                  ((u <<< (1 : Nat) ||| 1#64) <<< (1 : Nat)).toNat *
                                    (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 ≤
                                h.wlen.toNat := by assumption
                          have h'' :
                              vs.watch_vec[2 * (2 * u.toNat + 1)].toNat % 2 ^ 64 ≤
                                h.wlen.toNat := by
                            simpa only [hidx0'] using h'
                          rw [hoff_eq, watchOff, List.getElem?_eq_getElem (by omega),
                            Option.getD_some]
                          have hlt32 := (vs.watch_vec[2 * (2 * u.toNat + 1)]'(by omega)).isLt
                          omega
                        have hwsz_le : wszBv.toNat ≤ h.wlen.toNat - offBv.toNat := by
                          have h' :
                              vs.watch_vec[
                                  (((u <<< (1 : Nat) ||| 1#64) <<< (1 : Nat)).toNat + 1) % 2 ^ 64 *
                                    (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 ≤
                                (2 ^ 64 -
                                    vs.watch_vec[
                                      ((u <<< (1 : Nat) ||| 1#64) <<< (1 : Nat)).toNat *
                                        (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 +
                                    h.wlen.toNat) % 2 ^ 64 := by assumption
                          have h'' : vs.watch_vec[2 * (2 * u.toNat + 1) + 1].toNat % 2 ^ 64 ≤
                              (2 ^ 64 - vs.watch_vec[2 * (2 * u.toNat + 1)].toNat % 2 ^ 64 +
                                h.wlen.toNat) % 2 ^ 64 := by
                            simpa only [hidx0', hidx1'] using h'
                          rw [hoff_eq, watchOff, List.getElem?_eq_getElem (by omega),
                            Option.getD_some] at hoff_le_wlen ⊢
                          rw [hwsz_eq, watchSize, List.getElem?_eq_getElem (by omega),
                            Option.getD_some]
                          have hlt0 := (vs.watch_vec[2 * (2 * u.toNat + 1)]'(by omega)).isLt
                          have hlt1 := (vs.watch_vec[2 * (2 * u.toNat + 1) + 1]'(by omega)).isLt
                          unfold dimacsBound at hWcapLt
                          omega
                        have hend_toNat : (offBv + wszBv).toNat = offBv.toNat + wszBv.toNat := by
                          unfold dimacsBound at hWcapLt; bv_omega
                        have hSlice : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
                            vs.arena vs.watch_stk (2 * u.toNat + 1) offBv.toNat
                            ((offBv + wszBv).toNat - offBv.toNat) := by
                          rw [hend_toNat, Nat.add_sub_cancel_left, hoff_eq, hwsz_eq]
                          exact hWatches.slices (2 * u.toNat + 1) (by omega)
                        exact card_pass1_watch_wp hFind hb hvalsL hwstkL hu_lt
                          (by change offBv.toNat ≤ (offBv + wszBv).toNat; rw [hend_toNat]; omega)
                          (by change (offBv + wszBv).toNat ≤ h.wlen.toNat; rw [hend_toNat]; omega)
                          hSlice
                          hparL hcszL hdegL hseenL hForC hCszC hSeenMono
                          (fun w hw _ => hDegC w hw) hDegU0 hmC
                          fun anyEN parN cszN degN seenN mN hpNL hcNL hdNL hsNL hFN hCN hSN
                            hDEqN hDN hmN =>
                            hJ_w (anyEN, parN, cszN, degN, seenN) mN
                              ⟨hpNL, hcNL, hdNL, hsNL, hFN, hCN, hSN, hDN,
                                fun w hw1 hw2 =>
                                  (hDEqN w (by dsimp only; omega)).trans
                                    (hDegZeroC w (by omega) hw2),
                                hmN⟩
                    · ftactic =>
                        exact hJ_w (anyC, parC, cszC, degC, seenC) ml
                          ⟨hparL, hcszL, hdegL, hseenL, hForC, hCszC, hSeenMono, hDegC,
                            fun w hw1 hw2 => hDegZeroC w (by omega) hw2, hmC⟩
                    · ftactic =>
                        exact hJ_w (anyC, parC, cszC, degC, seenC) ml
                          ⟨hparL, hcszL, hdegL, hseenL, hForC, hCszC, hSeenMono, hDegC,
                            fun w hw1 hw2 => hDegZeroC w (by omega) hw2, hmC⟩
            · ftactic =>
                exact hJ_u (anyC, parC, cszC, degC, seenC) ml
                  ⟨hparL, hcszL, hdegL, hseenL, hForC, hCszC, hSeenMono, hDegC,
                    fun w hw1 hw2 => hDegZeroC w (by omega) hw2, hmC⟩
    · ftactic =>
        -- u >= cv && anyC == true: continue to afterPass1
        exact hafter parC cszC degC seenC ml hparL hcszL hdegL hseenL
          hForC hCszC hDegC hmC
    · ftactic =>
        -- u >= cv && anyC == false: return 1ULL
        exact hRet1 parC cszC degC seenC ml hparL hcszL hdegL hseenL hmC

end LeanQbe.T.Examples.Vibesat.Proofs.Cardinality
