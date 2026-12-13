/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_init
public import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.FrameCalc.Std.Loop

/-!
# WP Soundness Proof for `bv_aig_init` (`Proofs.Aig.bv_aig_init`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open LeanQbe.T LeanQbe.T.FC Std.ExtHashMap
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Src.Aig

open scoped LeanQbe.T.C0Grind

private theorem list_eq_replicate_of_getD {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = n) (hz : ∀ k < n, xs.getD k 1#32 = 0#32) :
    xs = List.replicate n 0#32 := by
  apply List.ext_getElem
  · simpa using hlen
  · intro i hi1 _
    have hget := hz i (hlen ▸ hi1)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at hget
    simpa [List.getElem_replicate] using hget

/-- WP soundness proof for `bv_aig_init` against `bvAigInitSpec`. -/
public theorem bv_aig_init_wp (Γ : Env) :
    ∀ xs m Q X, bvAigInitSpec xs m Q X → Func.wp Γ bv_aig_init_body xs m Q X := by
  rintro ⟨h, aigPtr, aigCap, htPtr, htMask, numAtoms, ⟨⟩⟩ m Q X
    ⟨hdr, htSlots, R, hlen, hbd, hna, hm, hQ⟩
  let hdr' : BVHdrState :=
    { hdr with
      aig_ptr := aigPtr, aig_cap := aigCap, ht_ptr := htPtr,
      ht_mask := htMask, num_atoms := numAtoms,
      aig_len := numAtoms + 1#32, oom := 0#32 }
  have hna_eq : numAtoms + 1#32 = BitVec.ofNat 32 (numAtoms.toNat + 1) := by
    apply BitVec.eq_of_toNat_eq; wnf_omega
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record
        (proj := fun st : BitVec 64 × List (BitVec 32) => (st.1, ()))
        (μ := fun st => htSlots.length - st.1.toNat)
        (Inv := fun st => st.1.toNat ≤ htSlots.length ∧
          st.2.length = htSlots.length ∧
          ∀ k < st.1.toNat, st.2.getD k 1#32 = 0#32)
        (MemPred := fun st => bvHdrMem h hdr' ⋆ array (t := i32) htPtr st.2)
        (R := R) ?_ ?_
      · intro Jw hJw
        sym =>
          fsteps
          ftactic =>
            refine hJw (0#64, htSlots) _ ⟨Nat.zero_le _, rfl, fun _ hk => by simp at hk⟩
              (by framecalc)
      · rintro Jw ⟨i, cur⟩ ml ⟨hi_le, hcur_len, hzero⟩ hml ih
        dsimp only at hi_le hcur_len hzero hml
        have hns : (htMask.setWidth 64 + 1#64).toNat = htSlots.length := by wnf_omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hi_raw : i.toNat < (htMask.setWidth 64 + 1#64).toNat := by c0_grind
              have hi_lt : i.toNat < cur.length := by c0_grind
            fsteps
            ftactic =>
              have hi_lt_s : i.toNat < htSlots.length := by c0_grind
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                have := htMask.isLt
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by c0_grind)]
              refine ih (i + 1#64, cur.set i.toNat 0#32) _ (by dsimp only; c0_grind)
                ⟨by dsimp only; c0_grind, by simpa using hcur_len, fun k hk => ?_⟩ (by framecalc)
              dsimp only at hk ⊢
              by_cases hki : k = i.toNat
              · subst hki; simp [List.getD_eq_getElem?_getD, hi_lt]
              · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by c0_grind)]
                exact hzero k (by c0_grind)
          · ftactic =>
              have hi_ge : (htMask.setWidth 64 + 1#64).toNat ≤ i.toNat := by c0_grind
              have hi_eq : i.toNat = htSlots.length := by c0_grind
              have hrep := list_eq_replicate_of_getD hcur_len (by simpa [hi_eq] using hzero)
              dsimp only [hdr'] at hml
              rw [hrep, hlen, hna_eq] at hml
              exact hml

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
