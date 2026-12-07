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
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_bve_extend_need`
(`Proofs.Eliminate.kissat_bve_extend_need`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Eliminate
open LeanQbe.T.Examples.Kissat.Src.Eliminate
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-- Canonical FrameCalc WP soundness proof for `kissat_bve_extend_need`. -/
public theorem kissat_bve_extend_need_wp (Γ : Env) :
    ∀ a m Q X, bveExtendNeedSpec a m Q X →
      Func.wp Γ kissat_bve_extend_need_body a m Q X := by
  rintro ⟨hp, off, cnt, ⟨⟩⟩ m Q X ⟨h, ar, scr, R, hok, hbd, hit, hm, hQ⟩
  have hac : h.arena_cap.toNat < 2 * dimacsBound := hok.arena_cap_lt
  have hsc : h.scratch_cap.toNat < dimacsBound := hok.scratch_cap_lt
  unfold dimacsBound at hac hsc
  have har_len : ar.length = h.arena_cap.toNat := hok.ar_len
  have hscr_len : scr.length = h.scratch_cap.toNat := hok.scr_len
  unfold Func.wp kissat_bve_extend_need_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let LpSt := BitVec 64 × BitVec 32
      let LpInv : LpSt → Mem 64 → Prop := fun (_need, i) m1 =>
        m1 = m ∧ i.toNat ≤ cnt.toNat
      refine wp_while_state (α := LpSt) (fun s => (s.1, s.2, ()))
        (fun s => cnt.toNat - s.2.toNat) LpInv ?_ ?_
      · intro _ hL
        sym =>
          fsteps_nogrp
          ftactic => exact hL (0#64, 0#32) m ⟨rfl, by simp⟩
      · rintro _ ⟨need, i⟩ m1 ⟨hm1, hi_le⟩ hL
        subst m1
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic =>
            have hi_lt : i.toNat < cnt.toNat := by assumption
            have hoffi_n : (off + i).toNat = off.toNat + i.toNat := by
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
            have hoffi_lt : (off + i).toNat < scr.length := by omega
            have hi1_n : (i + 1#32).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add]; simp; omega
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x)
                  (fun _ m2 => m2 = m) ?_ ?_
                · intro _ need' m2 hm2
                  subst m2
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hL (need', i + 1#32) m (by dsimp only; rw [hi1_n]; omega)
                        ⟨rfl, by rw [hi1_n]; omega⟩
                · intro _ hJ
                  sym =>
                    fsteps_nogrp
                    · ftactic => rfl
                    · ftactic =>
                        have hw_eq : scr[off.toNat + i.toNat]?.getD 0#32 =
                            scr[(off + i).toNat] := by
                          rw [← hoffi_n, List.getElem?_eq_getElem hoffi_lt, Option.getD_some]
                        have hcase := hit i.toNat hi_lt
                        dsimp only at hcase
                        rw [hw_eq] at hcase
                        have hw_nb : (scr[(off + i).toNat] &&& 0x80000000#32) = 0#32 := by
                          simpa [hoffi_n] using
                            (by assumption : (scr[off.toNat + i.toNat] &&& 2147483648) = 0)
                        have hw2_lt : scr[(off + i).toNat].toNat + 2 < h.arena_cap.toNat :=
                          hcase.resolve_left (fun hne => hne hw_nb)
                        have hw2_n :
                            (BitVec.setWidth 64 scr[(off + i).toNat] + 2#64).toNat =
                            scr[(off + i).toNat].toNat + 2 := by
                          rw [BitVec.toNat_add, Common.bv32_setWidth64_toNat]; simp; omega
                        have hw2_ar : (BitVec.setWidth 64 scr[(off + i).toNat] + 2#64).toNat <
                            ar.length := by omega
                        sym =>
                          fsteps_nogrp
                          ftactic => rfl

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
