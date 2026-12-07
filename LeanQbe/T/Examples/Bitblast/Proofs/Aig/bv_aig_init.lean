/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_init
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_aig_init` (`Proofs.Aig.bv_aig_init`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open Std.ExtHashMap
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src.Aig

attribute [local framecalc] bvHdrMem_eq_bytes

private theorem list_eq_replicate_of_getD {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = n) (hz : ∀ k < n, xs.getD k 1#32 = 0#32) :
    xs = List.replicate n 0#32 := by
  apply List.ext_getElem
  · simpa using hlen
  · intro i hi1 hi2
    have hi_n : i < n := hlen ▸ hi1
    have hget := hz i hi_n
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at hget
    simpa [List.getElem_replicate] using hget

/-- WP soundness proof for `bv_aig_init` against `bvAigInitSpec`. -/
public theorem bv_aig_init_wp (Γ : Env) :
    ∀ xs m Q X, bvAigInitSpec xs m Q X → Func.wp Γ bv_aig_init_body xs m Q X := by
  rintro ⟨h, aigPtr, aigCap, htPtr, htMask, numAtoms, ⟨⟩⟩ m Q X
    ⟨hdr, htSlots, R, hlen, hbd, hna, hm, hQ⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      let hdr' : BVHdrState :=
        { hdr with
          aig_ptr := aigPtr, aig_cap := aigCap, ht_ptr := htPtr,
          ht_mask := htMask, num_atoms := numAtoms,
          aig_len := numAtoms + 1#32, oom := 0#32 }
      have hna_eq : numAtoms + 1#32 = BitVec.ofNat 32 (numAtoms.toNat + 1) := by
        apply BitVec.eq_of_toNat_eq; c0_bv_omega [hna]
      have hnslots : (htMask.setWidth 64 + 1).toNat = htSlots.length := by
        c0_bv_omega [hlen, hbd]
      refine wp_while_state (ts := [i64]) (α := Nat × List (BitVec 32))
        (fun st => (BitVec.ofNat 64 st.1, ()))
        (fun st => htSlots.length - st.1)
        (fun st ml =>
          st.1 ≤ htSlots.length ∧
          st.2.length = htSlots.length ∧
          (∀ k < st.1, st.2.getD k 1#32 = 0#32) ∧
          (bvHdrMem h hdr' ⋆ array (t := i32) htPtr st.2 ⋆ R) ml)
        ?_ ?_
      · intro J hJ
        c0_hsteps
        refine hJ (0, htSlots) _ ⟨Nat.zero_le _, rfl, fun _ hk => by omega, ?_⟩
        framecalc
      · intro J st ml ⟨hidx_le, hcur_len, hzero, hml⟩ ih
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hidx_lt : st.1 < st.2.length := by
                have hlt_bv : (BitVec.ofNat 64 st.1).toNat < (htMask.setWidth 64 + 1).toNat := by
                  bv_omega
                rw [hnslots] at hlt_bv
                c0_bv_omega [hidx_le, hbd, hlen, hlt_bv, hcur_len]
              have hidx_lt_len : st.1 < htSlots.length := by omega
              have hidx64 : BitVec.ofNat 64 st.1 + 1 = BitVec.ofNat 64 (st.1 + 1) := by
                apply BitVec.eq_of_toNat_eq; c0_bv_omega [hidx_lt_len, hbd]
              have hidx32 : (BitVec.ofNat 64 st.1).toNat = st.1 := by
                c0_bv_omega [hidx_lt_len, hbd]
              have hidx_toNat : (BitVec.ofNat 64 st.1).toNat < st.2.length := by
                rw [hidx32]; exact hidx_lt
              sym =>
                fsteps
                ftactic =>
                  subst_vars
                  try simp only [Prod.snd]
                  rw [hidx64]
                  refine ih (st.1 + 1, st.2.set st.1 0#32) _ (by omega)
                    ⟨hidx_lt_len, by simpa using hcur_len, fun k hk => ?_, ?_⟩
                  · by_cases hki : k = st.1
                    · subst hki
                      simp [List.getD_eq_getElem?_getD, hidx_lt]
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
                      exact hzero k (by omega)
                  · rw [hidx32] at *
                    framecalc
          · ftactic =>
              have hidx_eq : st.1 = htSlots.length := by
                have hge : ¬ (BitVec.ofNat 64 st.1).toNat < (htMask.setWidth 64 + 1).toNat := by
                  bv_omega
                rw [hnslots] at hge
                c0_bv_omega [hidx_le, hbd, hlen, hge]
              have hrep := list_eq_replicate_of_getD hcur_len (by simpa [hidx_eq] using hzero)
              rw [hrep, hlen] at hml
              exact hml

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
