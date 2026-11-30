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
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proof for `cec_init_tables` (`Proofs.Driver.cec_init_tables`)
-/

set_option autoImplicit false
set_option framecalc.check true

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
  have hnpiLt : s.n_pi.toNat + 1 < cecMaxNodesNat + 4 * cecMaxOutNat + 1 := by
    unfold cecMaxNodesNat cecMaxOutNat at *; omega
  have hnc32 : s.new_cap.toNat ≤ 2 ^ 32 - 1 := by
    have := s.new_cap.isLt; omega
  have hol32 : s.orig_len.toNat < 2 ^ 32 := s.orig_len.isLt
  have hht32 : s.ht_cap.toNat < 2 ^ 32 := s.ht_cap.isLt
  have hsubPos : 0 < sub.length := by omega
  have hsubFit : sub.length ≤ 2 ^ 61 := by
    unfold cecMaxNodesNat cecMaxOutNat at *; omega
  have h032 : (0#32 : BitVec 32).toNat = 0 := rfl
  have h132 : (1#32 : BitVec 32).toNat = 1 := rfl
  rw [cecCtxMem_eq_At] at hm
  let R1 := array64 s.new_aig newW ⋆ array (t := i32) s.ht ht ⋆
    array (t := i32) s.node_to_local n2l ⋆ R
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_while_record (ts := [i32])
          (proj := fun st : SubPiSt s.n_pi.toNat s.orig_len.toNat => (st.i, ()))
          (μ := fun st => s.n_pi.toNat + 1 - st.i.toNat)
          (Inv := fun _ => True)
          (MemPred := fun st => Eq ((toCecCtx s).At s.work_base) ⋆
            array (t := i32) s.subst st.sub)
          (R := R1) ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic =>
              refine hJ ⟨1#32, sub.set 0 0#32, by decide, by rw [h132]; omega,
                by simp [hsubLen], List.getElem?_set_self hsubPos,
                fun j hj1 hj2 => by rw [h132] at hj2; omega⟩ _ trivial ?_
              dsimp only [R1]
              framecalc
        · rintro J st ml _ hm1 ih
          dsimp only
          rw [Blocks.get_here]
          dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hige := st.hi_ge
                have hilt : st.i.toNat ≤ s.n_pi.toNat := by bv_omega
                have hi1 : (st.i + 1#32).toNat = st.i.toNat + 1 := by bv_omega
                have hslen := st.hlen
                have hfit : st.sub.length ≤ 2 ^ 61 := by omega
                have hib : st.i.toNat < st.sub.length := by omega
                sym =>
                  fsteps
                  ftactic =>
                    refine ih ⟨st.i + 1#32, st.sub.set st.i.toNat (2#32 * st.i),
                      by rw [hi1]; omega, by rw [hi1]; omega, by simp [hslen], ?_, ?_⟩ _
                      (by rw [hi1]; omega) trivial ?_
                    · rw [List.getElem?_set_ne (by omega)]; exact st.h0
                    · intro j hj1 hj2
                      rw [hi1] at hj2
                      by_cases hje : j = st.i.toNat
                      · subst hje
                        rw [List.getElem?_set_self hib]
                        congr 1
                      · rw [List.getElem?_set_ne (Ne.symm hje)]
                        exact st.hpi j hj1 (by omega)
                    · framecalc
            · ftactic =>
                have hige := st.hi_ge
                have hile := st.hi_le
                have hiEq : st.i.toNat = s.n_pi.toNat + 1 := by bv_omega
                let R2 := array64 s.new_aig newW ⋆ array (t := i32) s.ht ht ⋆
                  array (t := i32) s.node_to_local n2l ⋆ R
                refine wp_while_record (ts := [i32])
                  (proj := fun st2 : SubTailSt s.n_pi.toNat s.orig_len.toNat => (st2.i, ()))
                  (μ := fun st2 => s.orig_len.toNat - st2.i.toNat)
                  (Inv := fun _ => True)
                  (MemPred := fun st2 => Eq ((toCecCtx s).At s.work_base) ⋆
                    array (t := i32) s.subst st2.sub)
                  (R := R2) ?_ ?_
                · intro J2 hJ2
                  sym =>
                    fsteps
                    ftactic =>
                      refine hJ2 ⟨st.i, st.sub, by omega, by omega, st.hlen, st.h0,
                        fun j hj1 hj2 => st.hpi j hj1 (by omega)⟩ _ trivial ?_
                      dsimp only [R2, R1] at hm1 ⊢
                      exact hm1
                · rintro J2 st2 ml2 _ hm2 ih2
                  dsimp only
                  rw [Blocks.get_here]
                  dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hige2 := st2.hi_ge
                        have hilt : st2.i.toNat < s.orig_len.toNat := by bv_omega
                        have hi1 : (st2.i + 1#32).toNat = st2.i.toNat + 1 := by bv_omega
                        have hslen := st2.hlen
                        have hfit : st2.sub.length ≤ 2 ^ 61 := by omega
                        have hib : st2.i.toNat < st2.sub.length := by omega
                        sym =>
                          fsteps
                          ftactic =>
                            refine ih2 ⟨st2.i + 1#32, st2.sub.set st2.i.toNat cecNone32,
                              by rw [hi1]; omega, by rw [hi1]; omega, by simp [hslen], ?_, ?_⟩ _
                              (by rw [hi1]; omega) trivial ?_
                            · rw [List.getElem?_set_ne (by omega)]; exact st2.h0
                            · intro j hj1 hj2
                              rw [List.getElem?_set_ne (by omega)]
                              exact st2.hpi j hj1 hj2
                            · unfold cecNone32
                              framecalc
                    · ftactic =>
                        have hsubLen2 := st2.hlen
                        have hnpiEq2 : st2.i.toNat = s.orig_len.toNat := by
                          have := st2.hi_le; bv_omega
                        let R3 := array64 s.new_aig newW ⋆ array (t := i32) s.subst st2.sub ⋆
                          array (t := i32) s.node_to_local n2l ⋆ R
                        have hhtFit : ht.length ≤ 2 ^ 61 := by omega
                        refine wp_while_record (ts := [i32])
                          (proj := fun st3 : FillNoneSt s.ht_cap.toNat => (st3.i, ()))
                          (μ := fun st3 => s.ht_cap.toNat - st3.i.toNat)
                          (Inv := fun _ => True)
                          (MemPred := fun st3 => Eq ((toCecCtx s).At s.work_base) ⋆
                            array (t := i32) s.ht st3.xs)
                          (R := R3) ?_ ?_
                        · intro J3 hJ3
                          sym =>
                            fsteps
                            ftactic =>
                              refine hJ3 ⟨0#32, ht, Nat.zero_le _, hhtLen,
                                fun j hj => by rw [h032] at hj; omega⟩ _ trivial ?_
                              dsimp only [R3, R2] at hm2 ⊢
                              framecalc using hm2
                        · rintro J3 st3 ml3 _ hm3 ih3
                          dsimp only
                          rw [Blocks.get_here]
                          dsimp only
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hlt : st3.i.toNat < s.ht_cap.toNat := by bv_omega
                                have hxsLen := st3.hlen
                                have hfit : st3.xs.length ≤ 2 ^ 61 := by omega
                                have hib : st3.i.toNat < st3.xs.length := by omega
                                obtain ⟨h1, h2, h3⟩ := fillNone_step st3 hlt hht32
                                have hi1 : (st3.i + 1#32).toNat = st3.i.toNat + 1 := by bv_omega
                                sym =>
                                  fsteps
                                  ftactic =>
                                    refine ih3 ⟨st3.i + 1#32, st3.xs.set st3.i.toNat cecNone32,
                                      h1, h2, h3⟩ _ (by rw [hi1]; omega) trivial ?_
                                    unfold cecNone32
                                    framecalc
                            · ftactic =>
                                have hhtEq : st3.i.toNat = s.ht_cap.toNat := by
                                  have := st3.hi_le; bv_omega
                                let R4 := array64 s.new_aig newW ⋆
                                  array (t := i32) s.subst st2.sub ⋆
                                  array (t := i32) s.ht st3.xs ⋆ R
                                have hn2lFit : n2l.length ≤ 2 ^ 61 := by omega
                                refine wp_while_record (ts := [i32])
                                  (proj := fun st4 : FillNoneSt s.new_cap.toNat => (st4.i, ()))
                                  (μ := fun st4 => s.new_cap.toNat - st4.i.toNat)
                                  (Inv := fun _ => True)
                                  (MemPred := fun st4 => Eq ((toCecCtx s).At s.work_base) ⋆
                                    array (t := i32) s.node_to_local st4.xs)
                                  (R := R4) ?_ ?_
                                · intro J4 hJ4
                                  sym =>
                                    fsteps
                                    ftactic =>
                                      refine hJ4 ⟨0#32, n2l, Nat.zero_le _, hn2lLen,
                                        fun j hj => by rw [h032] at hj; omega⟩ _ trivial ?_
                                      dsimp only [R4, R3] at hm3 ⊢
                                      framecalc using hm3
                                · rintro J4 st4 ml4 _ hm4 ih4
                                  dsimp only
                                  rw [Blocks.get_here]
                                  dsimp only
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hlt : st4.i.toNat < s.new_cap.toNat := by bv_omega
                                        have hxsLen := st4.hlen
                                        have hfit : st4.xs.length ≤ 2 ^ 61 := by omega
                                        have hib : st4.i.toNat < st4.xs.length := by omega
                                        have hnc32' : s.new_cap.toNat < 2 ^ 32 := s.new_cap.isLt
                                        obtain ⟨h1, h2, h3⟩ := fillNone_step st4 hlt hnc32'
                                        have hi1 : (st4.i + 1#32).toNat = st4.i.toNat + 1 := by
                                          bv_omega
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            refine ih4 ⟨st4.i + 1#32,
                                              st4.xs.set st4.i.toNat cecNone32, h1, h2, h3⟩ _
                                              (by rw [hi1]; omega) trivial ?_
                                            unfold cecNone32
                                            framecalc
                                    · ftactic =>
                                        have hn2lEq : st4.i.toNat = s.new_cap.toNat := by
                                          have := st4.hi_le; bv_omega
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            have hn1 : s.n_pi + 1#32 =
                                                BitVec.ofNat 32 (s.n_pi.toNat + 1) := by
                                              apply BitVec.eq_of_toNat_eq; bv_omega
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
                                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                            have hnewNat : s'.new_len.toNat = s.n_pi.toNat + 1 := by
                                              dsimp only [s']
                                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                            refine hQ s' st2.sub st3.xs st4.xs _ ?_ ?_ ?_ ?_ rfl ?_
                                            · refine ⟨fun _ => by simp, rfl, hnewNat,
                                                by rw [hnewNat]; dsimp only [s']; omega,
                                                hncMax, hnewLen, fun i hi1 hi2 => ?_⟩
                                              rw [hnewNat] at hi2; dsimp only at hi1; omega
                                            · refine ⟨st3.hlen, hhtLo, hhtHi, hhtPow, hht2Nc,
                                                ?_, ?_, ?_, ?_⟩
                                              · intro slot hslot
                                                dsimp only [s'] at hslot
                                                have hs := st3.hall slot
                                                  (by rw [hhtEq]; exact hslot)
                                                simp [hs]
                                              · intro i j hi hj _ idx hxi hne
                                                dsimp only [s'] at hi
                                                have hs := st3.hall i (by rw [hhtEq]; exact hi)
                                                rw [hs] at hxi; cases hxi; exact absurd rfl hne
                                              · intro nid hn1' hn2'
                                                rw [hnewNat] at hn2'; dsimp only [s'] at hn1'; omega
                                              · intro slot idx hslot hxi hne
                                                dsimp only [s'] at hslot
                                                have hs := st3.hall slot
                                                  (by rw [hhtEq]; exact hslot)
                                                rw [hs] at hxi; cases hxi; exact absurd rfl hne
                                            · refine ⟨st2.hlen,
                                                by rw [hcurNat]; dsimp only [s']; omega,
                                                by rw [hcurNat]; dsimp only [s']; omega,
                                                st2.h0, st2.hpi, fun i hi => ?_⟩
                                              rw [hcurNat] at hi
                                              by_cases h0 : i = 0
                                              · subst h0
                                                exact ⟨0#32, st2.h0,
                                                  by rw [h032, hnewNat]; omega⟩
                                              · have hi1 : 1 ≤ i := by omega
                                                have hi2 : i ≤ s.n_pi.toNat := by omega
                                                refine ⟨BitVec.ofNat 32 (2 * i),
                                                  st2.hpi i hi1 hi2, ?_⟩
                                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                                                  hnewNat]
                                                omega
                                            · exact ⟨st4.hlen, fun i hi => by
                                                exact st4.hall i (by rw [hn2lEq]; exact hi)⟩
                                            · dsimp only [R4, R3, R2, R1] at *
                                              framecalc

end LeanQbe.T.Examples.Cec.Proofs.Driver
