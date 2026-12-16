/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `c0_mheap_init` (`Growable/Proofs/c0_mheap_init.lean`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open scoped LeanQbe.T.FC

/-- WP soundness proof for `c0_mheap_init` against `c0MheapInitSpec`. -/
public theorem c0_mheap_init_wp (Γ : Env) :
    ∀ (xs : Tup Val c0_mheap_init.as) (m : Mem 64) (Q : Post c0_mheap_init.rs) (X : XPost),
    c0MheapInitSpec xs m Q X → Func.wp Γ c0_mheap_init.body xs m Q X := by
  dsimp [c0_mheap_init]
  rintro ⟨mh, ⟨⟩⟩ m Q X ⟨R, hm_slot, hQ⟩
  rcases sep_ex_l.mp hm_slot with ⟨nr, hm1⟩
  rcases sep_ex_l.mp hm1 with ⟨act, hm1⟩
  rcases sep_ex_l.mp hm1 with ⟨hs, hm1⟩
  rcases sep_ex_l.mp hm1 with ⟨bs, hm1⟩
  rcases sep_ex_l.mp hm1 with ⟨es, hm1⟩
  rcases sep_pure_l.mp hm1 with ⟨hhs, hm1⟩
  rcases sep_pure_l.mp hm1 with ⟨hbs, hm1⟩
  rcases sep_pure_l.mp hm1 with ⟨hes, hm1⟩
  unfold mheapMaxRegions at hhs hbs hes
  unfold Func.wp c0_mheap_init_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1'
      have hm_loop :
          (array64 (mh + 16#64) hs ⋆ array64 (mh + 528#64) bs ⋆ array64 (mh + 1040#64) es ⋆
            (cell64 mh 0#64 ⋆ cell64 (mh + 8#64) 0#64 ⋆ R)) m1 := by
        fperm hm1'
      clear hm1 hm1'
      generalize hF_eq : (cell64 mh 0#64 ⋆ cell64 (mh + 8#64) 0#64 ⋆ R) = F at hm_loop
      refine wp_while_record (ts := [i64])
        (α := BitVec 64 × List (BitVec 64) × List (BitVec 64) × List (BitVec 64))
        (fun s => (s.1, ()))
        (fun s => 64 - s.1.toNat)
        (fun s => s.1.toNat ≤ 64 ∧ s.2.1.length = 64 ∧ s.2.2.1.length = 64 ∧ s.2.2.2.length = 64)
        (fun s => array64 (mh + 16#64) s.2.1 ⋆ array64 (mh + 528#64) s.2.2.1 ⋆
          array64 (mh + 1040#64) s.2.2.2) F ?_ ?_
      · intro _L hL
        dsimp only [wp, vals, Arg.val]
        exact hL (0#64, hs, bs, es) m1 ⟨Nat.zero_le _, hhs, hbs, hes⟩ hm_loop
      · intro _L ⟨i, hs', bs', es'⟩ m2 ⟨hi_le, hhl, hbl, hel⟩ hm2 ih
        dsimp only [Blocks.get] at hm2 ⊢
        by_cases hilt : i.toNat < 64
        · have hult : i.ult 64#64 = true := by simp [BitVec.ult, hilt]
          have hi1 := bv64_add1_of_lt64 i hilt
          sym =>
            fsteps_nogrp
            tactic =>
              rename_i hm3
              exact ih (i + 1#64, hs'.set i.toNat 0#64, bs'.set i.toNat 0#64,
                es'.set i.toNat 0#64) _
                (by dsimp only; rw [hi1]; exact Nat.sub_lt_sub_left hilt (Nat.lt_succ_self _))
                ⟨by dsimp only; rw [hi1]; exact hilt, by simp [hhl], by simp [hbl], by simp [hel]⟩
                (by subst_vars; dsimp only
                    rw [bv64_mul8_div8 (Nat.lt_trans hilt (by decide))] at hm3; fperm hm3)
        · have hult : i.ult 64#64 = false := by simp [BitVec.ult, hilt]
          sym =>
            fsteps_nogrp
            tactic =>
              rw [← hF_eq] at hm2
              let st0 : MultiHeapState :=
                { active := 0, heaps := hs', bases := bs', ends := es', regs := [] }
              have hwf0 : st0.Wf :=
                ⟨Nat.zero_le _, hhl, hbl, hel, fun _ => rfl, fun h => by simp [st0] at h,
                  fun _ _ hi => by simp [st0] at hi, fun _ hi => by simp [st0] at hi⟩
              refine pack_mheapInv hwf0 rfl rfl ?_
              dsimp only [st0, mheapMem, regionsMem]
              fperm hm2

end LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
