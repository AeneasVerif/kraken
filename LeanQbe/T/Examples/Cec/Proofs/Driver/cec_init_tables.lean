/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_init_tables
public import LeanQbe.T.Examples.Cec.Src.Driver
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proof for `cec_init_tables` (`Proofs.Driver.cec_init_tables`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common

private structure SubPiSt (nPi origLen : Nat) where
  i : BitVec 32
  sub : List (BitVec 32)
  hi_ge : 1 ≤ i.toNat
  hi_le : i.toNat ≤ nPi + 1
  hlen : sub.length = origLen
  h0 : sub[0]? = some 0#32
  hpi : ∀ j, 1 ≤ j → j < i.toNat → sub[j]? = some (BitVec.ofNat 32 (2 * j))

private structure SubTailSt (nPi origLen : Nat) where
  i : BitVec 32
  sub : List (BitVec 32)
  hi_ge : nPi + 1 ≤ i.toNat
  hi_le : i.toNat ≤ origLen
  hlen : sub.length = origLen
  h0 : sub[0]? = some 0#32
  hpi : ∀ j, 1 ≤ j → j ≤ nPi → sub[j]? = some (BitVec.ofNat 32 (2 * j))

private structure FillNoneSt (cap : Nat) where
  i : BitVec 32
  xs : List (BitVec 32)
  hi_le : i.toNat ≤ cap
  hlen : xs.length = cap
  hall : ∀ j, j < i.toNat → xs[j]? = some cecNone32

private theorem bv32_add1_lt_it {x n : BitVec 32} (h : x.toNat < n.toNat) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)

private theorem bv32_add1_le_it {x n : BitVec 32} (h : x.toNat ≤ n.toNat)
    (hlim : n.toNat + 1 < 2 ^ 32) : (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_add1_eq_ofNat_it {n : BitVec 32} (h : n.toNat + 1 < 2 ^ 32) :
    n + 1#32 = BitVec.ofNat 32 (n.toNat + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h]

private theorem it_init_bounds {nPi origLen newCap : Nat}
    (hnpi : nPi + 1 ≤ origLen) (holNc : origLen ≤ newCap)
    (hncMax : newCap ≤ cecMaxNodesNat + 4 * cecMaxOutNat) :
    nPi + 1 < 2 ^ 32 ∧ 0 < origLen ∧ origLen ≤ 2 ^ 61 ∧ newCap ≤ 2 ^ 61 ∧
      2 * nPi < 2 ^ 32 := by
  unfold cecMaxNodesNat cecMaxOutNat at hncMax; omega

private theorem it_ht_fit {htCap : Nat} (h : htCap < 2 ^ 32) : htCap ≤ 2 ^ 61 := by omega
private theorem it_one_le_add1 (n : Nat) : (1#32 : BitVec 32).toNat ≤ n + 1 := by
  rw [show (1#32 : BitVec 32).toNat = 1 from rfl]; omega
private theorem it_empty_pi {j : Nat} (h1 : 1 ≤ j) (h2 : j < (1#32 : BitVec 32).toNat) : False := by
  rw [show (1#32 : BitVec 32).toNat = 1 from rfl] at h2; omega
private theorem it_lt_zero_false {j : Nat} (h : j < (0#32 : BitVec 32).toNat) : False := by
  rw [show (0#32 : BitVec 32).toNat = 0 from rfl] at h; omega
private theorem it_sub_succ_lt {i n : Nat} (h : i < n) : n - (i + 1) < n - i := by omega
private theorem it_pi_step_bounds {i nPi origLen : Nat}
    (hge : 1 ≤ i) (hle : i ≤ nPi) (hnpi : nPi + 1 ≤ origLen) :
    i < origLen ∧ 1 ≤ i + 1 ∧ i + 1 ≤ nPi + 1 ∧ nPi + 1 - (i + 1) < nPi + 1 - i ∧ 0 ≠ i := by
  omega
private theorem it_lt_prev {j i : Nat} (h1 : j < i + 1) (h2 : j ≠ i) : j < i := by omega
private theorem it_pi_exit_eq {i nPi : Nat} (hle : i ≤ nPi + 1) (hnot : ¬ i ≤ nPi) :
    i = nPi + 1 := by omega
private theorem it_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b := by omega
private theorem it_tail_step_bounds {i nPi origLen : Nat}
    (hge : nPi + 1 ≤ i) (hlt : i < origLen) :
    nPi + 1 ≤ i + 1 ∧ i + 1 ≤ origLen ∧ origLen - (i + 1) < origLen - i ∧ 0 ≠ i := by omega
private theorem it_ne_of_le_lt {j nPi i : Nat} (hj : j ≤ nPi) (hi : nPi + 1 ≤ i) : j ≠ i := by
  omega
private theorem it_subst_range {i nPi : Nat} (hi : i < nPi + 1) (hne : i ≠ 0) :
    1 ≤ i ∧ i ≤ nPi := by omega
private theorem it_two_mul_lt {i nPi : Nat} (hi : i ≤ nPi) (h2 : 2 * nPi < 2 ^ 32) :
    2 * i < 2 ^ 32 ∧ 2 * i / 2 < nPi + 1 := by omega
private theorem it_zero_div2_lt (n : Nat) : (0#32 : BitVec 32).toNat / 2 < n + 1 := by
  rw [show (0#32 : BitVec 32).toNat = 0 from rfl]; omega

private theorem it_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private def initTabR1 (s : CecCtxState) (newW : List (BitVec 64))
    (ht n2l : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.new_aig newW ⋆ array (t := i32) s.ht ht ⋆ array (t := i32) s.node_to_local n2l ⋆ R

private def initTabR3 (s : CecCtxState) (newW : List (BitVec 64))
    (sub n2l : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.new_aig newW ⋆ array (t := i32) s.subst sub ⋆ array (t := i32) s.node_to_local n2l ⋆ R

private def initTabR4 (s : CecCtxState) (newW : List (BitVec 64))
    (sub ht : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.new_aig newW ⋆ array (t := i32) s.subst sub ⋆ array (t := i32) s.ht ht ⋆ R

private theorem fillNone_step {cap : Nat} (st : FillNoneSt cap)
    (hlt : st.i.toNat < cap) (hcap : cap < 2 ^ 32) :
    (st.i + 1#32).toNat ≤ cap ∧ (st.xs.set st.i.toNat cecNone32).length = cap ∧
      ∀ j, j < (st.i + 1#32).toNat →
        (st.xs.set st.i.toNat cecNone32)[j]? = some cecNone32 := by
  have hi1 : (st.i + 1#32).toNat = st.i.toNat + 1 := by bv_omega
  refine ⟨by omega, by simp [st.hlen], fun j hj => ?_⟩
  rw [hi1] at hj
  by_cases hje : j = st.i.toNat
  · subst hje; exact List.getElem?_set_self (by rw [st.hlen]; exact hlt)
  · rw [List.getElem?_set_ne (Ne.symm hje)]; exact st.hall j (by omega)

/-- WP soundness proof for `cec_init_tables`. -/
public theorem cec_init_tables_wp (Γ : Env) :
    ∀ xs m Q X, cecInitTablesSpec xs m Q X →
      Func.wp Γ cec_init_tables_body xs m Q X := by
  rintro ⟨cxPtr, ⟨⟩⟩ m Q X
    ⟨s, newW, sub, ht, n2l, R, hcx, hnpi, holNc, hncMax, ⟨hnewLen, hsubLen⟩,
      ⟨hhtLen, hn2lLen⟩, ⟨hhtLo, hhtHi⟩, hht2Nc, hhtPow, hm, hQ⟩
  subst hcx
  have ⟨hnpi32, hsubPos0, hsubFit0, hncFit, h2npi32⟩ := it_init_bounds hnpi holNc hncMax
  have hsubPos : 0 < sub.length := hsubLen.symm ▸ hsubPos0
  have hsubFit : sub.length ≤ 2 ^ 61 := hsubLen.symm ▸ hsubFit0
  have hht32 : s.ht_cap.toNat < 2 ^ 32 := s.ht_cap.isLt
  have hnc32 : s.new_cap.toNat < 2 ^ 32 := s.new_cap.isLt
  rw [cecCtxMem_eq_At] at hm
  have hmR1 : (Eq ((toCecCtx s).At s.work_base) ⋆ array (t := i32) s.subst sub ⋆
      initTabR1 s newW ht n2l R) m := by
    unfold initTabR1; exact it_sep_of_eq hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_while_record (ts := [i32])
          (proj := fun st : SubPiSt s.n_pi.toNat s.orig_len.toNat => (st.i, ()))
          (μ := fun st => s.n_pi.toNat + 1 - st.i.toNat)
          (Inv := fun _ => True)
          (MemPred := fun st => Eq ((toCecCtx s).At s.work_base) ⋆
            array (t := i32) s.subst st.sub)
          (R := initTabR1 s newW ht n2l R) ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic =>
              refine hJ ⟨1#32, sub.set 0 0#32, by decide, it_one_le_add1 _,
                by simp [hsubLen], List.getElem?_set_self hsubPos,
                fun _ hj1 hj2 => False.elim (it_empty_pi hj1 hj2)⟩ _ trivial ?_
              framecalc
        · rintro J st ml _ hm1 ih
          dsimp only
          rw [Blocks.get_here]
          dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hilt : st.i.toNat ≤ s.n_pi.toNat := ‹st.i.toNat ≤ s.n_pi.toNat›
                have hi1 : (st.i + 1#32).toNat = st.i.toNat + 1 :=
                  bv32_add1_le_it hilt hnpi32
                have hslen := st.hlen
                have hfit : st.sub.length ≤ 2 ^ 61 := hslen.symm ▸ hsubFit0
                have ⟨hib0, hge1, hle1, hdec1, h0ne⟩ := it_pi_step_bounds st.hi_ge hilt hnpi
                have hib : st.i.toNat < st.sub.length := hslen.symm ▸ hib0
                sym =>
                  fsteps
                  ftactic =>
                    refine ih ⟨st.i + 1#32, st.sub.set st.i.toNat (2#32 * st.i),
                      hi1 ▸ hge1, hi1 ▸ hle1, by simp [hslen], ?_, ?_⟩ _
                      (hi1 ▸ hdec1) trivial ?_
                    · rw [List.getElem?_set_ne (Ne.symm h0ne)]; exact st.h0
                    · intro j hj1 hj2
                      rw [hi1] at hj2
                      by_cases hje : j = st.i.toNat
                      · subst hje
                        rw [List.getElem?_set_self hib]
                        congr 1
                      · rw [List.getElem?_set_ne (Ne.symm hje)]
                        exact st.hpi j hj1 (it_lt_prev hj2 hje)
                    · framecalc
            · ftactic =>
                have hiEq : st.i.toNat = s.n_pi.toNat + 1 :=
                  it_pi_exit_eq st.hi_le ‹¬ st.i.toNat ≤ s.n_pi.toNat›
                refine wp_while_record (ts := [i32])
                  (proj := fun st2 : SubTailSt s.n_pi.toNat s.orig_len.toNat => (st2.i, ()))
                  (μ := fun st2 => s.orig_len.toNat - st2.i.toNat)
                  (Inv := fun _ => True)
                  (MemPred := fun st2 => Eq ((toCecCtx s).At s.work_base) ⋆
                    array (t := i32) s.subst st2.sub)
                  (R := initTabR1 s newW ht n2l R) ?_ ?_
                · intro J2 hJ2
                  sym =>
                    fsteps
                    ftactic =>
                      exact hJ2 ⟨st.i, st.sub, Nat.le_of_eq hiEq.symm, hiEq ▸ hnpi, st.hlen, st.h0,
                        fun j hj1 hj2 => st.hpi j hj1 (hiEq.symm ▸ Nat.lt_succ_of_le hj2)⟩
                        _ trivial hm1
                · rintro J2 st2 ml2 _ hm2 ih2
                  dsimp only
                  rw [Blocks.get_here]
                  dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hilt : st2.i.toNat < s.orig_len.toNat :=
                          ‹st2.i.toNat < s.orig_len.toNat›
                        have hi1 : (st2.i + 1#32).toNat = st2.i.toNat + 1 :=
                          bv32_add1_lt_it hilt
                        have hslen := st2.hlen
                        have hfit : st2.sub.length ≤ 2 ^ 61 := hslen.symm ▸ hsubFit0
                        have hib : st2.i.toNat < st2.sub.length := hslen.symm ▸ hilt
                        have ⟨hge1, hle1, hdec1, h0ne⟩ :=
                          it_tail_step_bounds st2.hi_ge hilt
                        sym =>
                          fsteps
                          ftactic =>
                            refine ih2 ⟨st2.i + 1#32, st2.sub.set st2.i.toNat cecNone32,
                              hi1 ▸ hge1, hi1 ▸ hle1, by simp [hslen], ?_, ?_⟩ _
                              (hi1 ▸ hdec1) trivial ?_
                            · rw [List.getElem?_set_ne (Ne.symm h0ne)]; exact st2.h0
                            · intro j hj1 hj2
                              rw [List.getElem?_set_ne (it_ne_of_le_lt hj2 st2.hi_ge).symm]
                              exact st2.hpi j hj1 hj2
                            · unfold cecNone32
                              framecalc
                    · ftactic =>
                        have hm2R3 : (Eq ((toCecCtx s).At s.work_base) ⋆ array (t := i32) s.ht ht ⋆
                            initTabR3 s newW st2.sub n2l R) ml2 := by
                          unfold initTabR1 at hm2; unfold initTabR3
                          exact it_sep_of_eq hm2 (by ac_rfl)
                        clear hm2
                        have hhtFit : ht.length ≤ 2 ^ 61 := hhtLen.symm ▸ it_ht_fit hht32
                        refine wp_while_record (ts := [i32])
                          (proj := fun st3 : FillNoneSt s.ht_cap.toNat => (st3.i, ()))
                          (μ := fun st3 => s.ht_cap.toNat - st3.i.toNat)
                          (Inv := fun _ => True)
                          (MemPred := fun st3 => Eq ((toCecCtx s).At s.work_base) ⋆
                            array (t := i32) s.ht st3.xs)
                          (R := initTabR3 s newW st2.sub n2l R) ?_ ?_
                        · intro J3 hJ3
                          sym =>
                            fsteps
                            ftactic =>
                              exact hJ3 ⟨0#32, ht, Nat.zero_le _, hhtLen,
                                fun _ hj => False.elim (it_lt_zero_false hj)⟩ _ trivial hm2R3
                        · rintro J3 st3 ml3 _ hm3 ih3
                          dsimp only
                          rw [Blocks.get_here]
                          dsimp only
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hlt : st3.i.toNat < s.ht_cap.toNat :=
                                  ‹st3.i.toNat < s.ht_cap.toNat›
                                have hxsLen := st3.hlen
                                have hfit : st3.xs.length ≤ 2 ^ 61 :=
                                  hxsLen.symm ▸ it_ht_fit hht32
                                have hib : st3.i.toNat < st3.xs.length := hxsLen.symm ▸ hlt
                                obtain ⟨h1, h2, h3⟩ := fillNone_step st3 hlt hht32
                                have hi1 : (st3.i + 1#32).toNat = st3.i.toNat + 1 :=
                                  bv32_add1_lt_it hlt
                                sym =>
                                  fsteps
                                  ftactic =>
                                    refine ih3 ⟨st3.i + 1#32, st3.xs.set st3.i.toNat cecNone32,
                                      h1, h2, h3⟩ _ (hi1 ▸ it_sub_succ_lt hlt) trivial ?_
                                    unfold cecNone32
                                    framecalc
                            · ftactic =>
                                have hhtEq : st3.i.toNat = s.ht_cap.toNat :=
                                  it_eq_of_le_not_lt st3.hi_le ‹¬ st3.i.toNat < s.ht_cap.toNat›
                                have hm3R4 : (Eq ((toCecCtx s).At s.work_base) ⋆
                                    array (t := i32) s.node_to_local n2l ⋆
                                    initTabR4 s newW st2.sub st3.xs R) ml3 := by
                                  unfold initTabR3 at hm3; unfold initTabR4
                                  exact it_sep_of_eq hm3 (by dsimp only [i32]; ac_rfl)
                                clear hm3
                                have hn2lFit : n2l.length ≤ 2 ^ 61 := hn2lLen.symm ▸ hncFit
                                refine wp_while_record (ts := [i32])
                                  (proj := fun st4 : FillNoneSt s.new_cap.toNat => (st4.i, ()))
                                  (μ := fun st4 => s.new_cap.toNat - st4.i.toNat)
                                  (Inv := fun _ => True)
                                  (MemPred := fun st4 => Eq ((toCecCtx s).At s.work_base) ⋆
                                    array (t := i32) s.node_to_local st4.xs)
                                  (R := initTabR4 s newW st2.sub st3.xs R) ?_ ?_
                                · intro J4 hJ4
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      exact hJ4 ⟨0#32, n2l, Nat.zero_le _, hn2lLen,
                                        fun _ hj => False.elim (it_lt_zero_false hj)⟩
                                        _ trivial hm3R4
                                · rintro J4 st4 ml4 _ hm4 ih4
                                  dsimp only
                                  rw [Blocks.get_here]
                                  dsimp only
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hlt : st4.i.toNat < s.new_cap.toNat :=
                                          ‹st4.i.toNat < s.new_cap.toNat›
                                        have hxsLen := st4.hlen
                                        have hfit : st4.xs.length ≤ 2 ^ 61 :=
                                          hxsLen.symm ▸ hncFit
                                        have hib : st4.i.toNat < st4.xs.length := hxsLen.symm ▸ hlt
                                        obtain ⟨h1, h2, h3⟩ := fillNone_step st4 hlt hnc32
                                        have hi1 : (st4.i + 1#32).toNat = st4.i.toNat + 1 :=
                                          bv32_add1_lt_it hlt
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            refine ih4 ⟨st4.i + 1#32,
                                              st4.xs.set st4.i.toNat cecNone32, h1, h2, h3⟩ _
                                              (hi1 ▸ it_sub_succ_lt hlt) trivial ?_
                                            unfold cecNone32
                                            framecalc
                                    · ftactic =>
                                        have hn2lEq : st4.i.toNat = s.new_cap.toNat :=
                                          it_eq_of_le_not_lt st4.hi_le
                                            ‹¬ st4.i.toNat < s.new_cap.toNat›
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            have hn1 : s.n_pi + 1#32 =
                                                BitVec.ofNat 32 (s.n_pi.toNat + 1) :=
                                              bv32_add1_eq_ofNat_it hnpi32
                                            simp only [hn1, toCecCtx_set_cur, toCecCtx_set_new_len,
                                              toCecCtx_set_out_ok, toCecCtx_set_cex_found,
                                              ← cecCtxMem_eq_At] at *
                                            let s' : CecCtxState :=
                                              { s with
                                                cur := BitVec.ofNat 32 (s.n_pi.toNat + 1)
                                                new_len := BitVec.ofNat 32 (s.n_pi.toNat + 1)
                                                out_ok := 0#32
                                                cex_found := 0#32 }
                                            have hcurNat : s'.cur.toNat = s.n_pi.toNat + 1 := by
                                              dsimp only [s']
                                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnpi32]
                                            have hnewNat : s'.new_len.toNat = s.n_pi.toNat + 1 :=
                                              hcurNat
                                            refine hQ s' st2.sub st3.xs st4.xs _ ?_ ?_ ?_ ?_ rfl ?_
                                            · refine ⟨fun _ => by simp, rfl, hnewNat,
                                                hnewNat.symm ▸ Nat.le_trans hnpi holNc,
                                                hncMax, hnewLen, fun _ hi1 hi2 =>
                                                  False.elim (Nat.not_lt.mpr hi1 (hnewNat ▸ hi2))⟩
                                            · refine ⟨st3.hlen, hhtLo, hhtHi, hhtPow, hht2Nc,
                                                ?_, ?_, ?_, ?_⟩
                                              · intro slot hslot
                                                dsimp only [s'] at hslot
                                                have hs := st3.hall slot (hhtEq.symm ▸ hslot)
                                                simp [hs]
                                              · intro i _ hi _ _ idx hxi hne
                                                dsimp only [s'] at hi
                                                have hs := st3.hall i (hhtEq.symm ▸ hi)
                                                rw [hs] at hxi; cases hxi; exact absurd rfl hne
                                              · intro _ hn1' hn2'
                                                rw [hnewNat] at hn2'
                                                exact False.elim (Nat.not_lt.mpr hn1' hn2')
                                              · intro slot idx hslot hxi hne
                                                dsimp only [s'] at hslot
                                                have hs := st3.hall slot (hhtEq.symm ▸ hslot)
                                                rw [hs] at hxi; cases hxi; exact absurd rfl hne
                                            · refine ⟨st2.hlen,
                                                hcurNat.symm ▸ Nat.le_refl _,
                                                hcurNat.symm ▸ hnpi,
                                                st2.h0, st2.hpi, fun i hi => ?_⟩
                                              rw [hcurNat] at hi
                                              by_cases h0 : i = 0
                                              · subst h0
                                                exact ⟨0#32, st2.h0,
                                                  hnewNat.symm ▸ it_zero_div2_lt _⟩
                                              · have ⟨hi1, hi2⟩ := it_subst_range hi h0
                                                have ⟨h2lt, h2div⟩ := it_two_mul_lt hi2 h2npi32
                                                refine ⟨BitVec.ofNat 32 (2 * i),
                                                  st2.hpi i hi1 hi2, ?_⟩
                                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2lt,
                                                  hnewNat]
                                                exact h2div
                                            · exact ⟨st4.hlen, fun i hi =>
                                                st4.hall i (hn2lEq.symm ▸ hi)⟩
                                            · unfold initTabR4 at *
                                              framecalc

end LeanQbe.T.Examples.Cec.Proofs.Driver
