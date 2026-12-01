/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_clear_local
public import LeanQbe.T.Examples.Cec.Src.ConeSat
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `cec_clear_local` (`Cec.Proofs.ConeSat.cec_clear_local`)

Proves `cec_clear_local_wp` (`Γ`-parametric `Func.wp` soundness for `cec_clear_local`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## `cec_clear_local_wp` -/

/-- WP soundness proof for `cec_clear_local` against `cecClearLocalSpec`. -/
public theorem cec_clear_local_wp (Γ : Env) :
    ∀ xs m Q X, cecClearLocalSpec xs m Q X → Func.wp Γ cec_clear_local_body xs m Q X := by
  rintro ⟨cxPtr, nv, ⟨⟩⟩ m Q X ⟨s, n2l, l2n, R, hpm, hm, hpost⟩
  have hpm_copy := hpm
  rcases hpm with ⟨hn2l_len, hl2n_len, hnv_le, hcap_le, hfwd, hinj, hnone⟩
  have hcap_lt : s.new_cap.toNat < 2 ^ 32 := s.new_cap.isLt
  have hn2l_fit : 4 * n2l.length ≤ 2 ^ 64 := by omega
  have hl2n_fit : 4 * l2n.length ≤ 2 ^ 64 := by omega
  rw [cecCtxMem_eq_At] at hm
  unfold Func.wp cec_clear_local_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i32])
        (fun (i, ()) ml => ∃ n2l' : List (BitVec 32),
          i.toNat ≤ nv.toNat ∧ n2l'.length = s.new_cap.toNat ∧
          (∀ j < i.toNat, ∀ nd, l2n[j]? = some nd → n2l'[nd.toNat]? = some cecNone32) ∧
          (∀ nd < s.new_cap.toNat,
            (∀ j, i.toNat ≤ j → j < nv.toNat → l2n[j]? ≠ some (BitVec.ofNat 32 nd)) →
            n2l'[nd]? = some cecNone32) ∧
          (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ array (t := i32) s.node_to_local n2l' ⋆
            array (t := i32) s.local_to_node l2n ⋆ R) ml)
        (fun (i, ()) _ => nv.toNat - i.toNat)
        (fun J hJ => by
          sym =>
            fsteps
            tactic =>
              refine ⟨n2l, Nat.zero_le _, hn2l_len, fun _ hj => absurd hj (Nat.not_lt_zero _),
                fun nd hnd hall => hnone nd hnd fun k hk => hall k (Nat.zero_le _) hk, ?_⟩
              framecalc)
        (fun J (i, ()) ml ⟨n2l', hi_le, hn2l'_len, hdone, hrest, hml⟩ ih => by
          sym =>
            fsteps
            · tactic =>
                have hi_lt : i.toNat < nv.toNat := by simpa using hc
                obtain ⟨nd, hlk, hnd_len, _⟩ := hfwd i.toNat hi_lt
                have hi_l2n : i.toNat < l2n.length := by omega
                have hi_n2l : (l2n[i.toNat]'hi_l2n).toNat < n2l'.length := by
                  have h : l2n[i.toNat]'hi_l2n = nd :=
                    Option.some.inj (by rw [← List.getElem?_eq_getElem hi_l2n, hlk])
                  have hlt : nd.toNat < n2l'.length :=
                    Nat.lt_of_lt_of_le hnd_len (hn2l'_len ▸ hcap_le)
                  rw [h]
                  exact hlt
                sym =>
                  fsteps
                  · tactic => bv_omega
                  · tactic =>
                      subst_vars
                      have hlk_get : l2n[i.toNat]'hi_l2n = nd :=
                        Option.some.inj (by rw [← List.getElem?_eq_getElem hi_l2n, hlk])
                      have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                      have hset_eq : n2l'.set (l2n[i.toNat]'hi_l2n).toNat 4294967295#32 =
                          n2l'.set nd.toNat 4294967295#32 := by rw [hlk_get]
                      refine ⟨n2l'.set nd.toNat 4294967295#32, by rw [hi1]; omega,
                        by simp [hn2l'_len], ?_, ?_, ?_⟩
                      · intro j hj ndj hlj
                        rw [hi1] at hj
                        by_cases hji : j = i.toNat
                        · subst hji
                          rw [hlk] at hlj
                          injection hlj with hnd_eq
                          rw [← hnd_eq, List.getElem?_set_self (by omega)]
                          rfl
                        · have hne : nd.toNat ≠ ndj.toNat := by
                            intro heq
                            have hbv : nd = ndj := BitVec.eq_of_toNat_eq heq
                            exact hinj j i.toNat (by omega) hi_lt hji (by rw [hlj, hlk, hbv])
                          rw [List.getElem?_set_ne hne]
                          exact hdone j (by omega) ndj hlj
                      · intro nd' hnd' hall
                        rw [hi1] at hall
                        by_cases heq : nd.toNat = nd'
                        · rw [← heq, List.getElem?_set_self (by omega)]
                          rfl
                        · rw [List.getElem?_set_ne heq]
                          refine hrest nd' hnd' fun j hj1 hj2 => ?_
                          by_cases hji : j = i.toNat
                          · subst hji
                            rw [hlk]
                            intro hsame
                            apply heq
                            injection hsame with hbv
                            have := congrArg BitVec.toNat hbv
                            simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nd' < 2 ^ 32)]
                              using this
                          · exact hall j (by omega) hj2
                      · rw [← hset_eq]
                        framecalc
            · tactic =>
                have hi_eq : i.toNat = nv.toNat := by
                  have : ¬ i.toNat < nv.toNat := hc
                  omega
                refine hpost n2l' ml ⟨hn2l'_len, fun nd hnd => ?_⟩ ?_
                · refine hrest nd hnd fun j hj1 hj2 =>
                    absurd (Nat.lt_of_le_of_lt hj1 hj2) (by omega)
                · rw [cecCtxMem_eq_At]
                  framecalc)

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
