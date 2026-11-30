/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_dense_propagate` (`Proofs.Dense.kissat_dense_propagate`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Src.Dense

private theorem dp_bounds_set_prop {hL : FullHdr} {pr : BitVec 64}
    (hb : DenseHdrBounds hL) (hpr : pr.toNat ≤ hL.trail_end.toNat) :
    DenseHdrBounds (hL.set_propagated pr) :=
  { hb with propagated_le := hpr }

private theorem dp_inv_set_prop {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hL : FullHdr} {vsL : ArrVals} {pr : BitVec 64}
    (hw : Level0WitnessInv F0 F_cur hL vsL) :
    Level0WitnessInv F0 F_cur (hL.set_propagated pr) vsL :=
  { hw with cur_level_zero := hw.cur_level_zero }

private theorem dp_idx_mul4 (p : BitVec 64) (hp : p.toNat < 2 ^ 61) :
    (p * 4#64).toNat / 4 = p.toNat := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Framed WP soundness proof for `kissat_dense_propagate`. -/
public theorem kissat_dense_propagate_wp_framed (Γ : Env)
    (Pre : FullHdr → ArrVals → Prop)
    (PFr : FullHdr → FullHdr → ArrVals → ArrVals → Prop) (hPFr : PropFrameOps Pre PFr)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.trail_end = h.trail_end → F hp h = F hp h')
    (hLit : Γ.Has "kissat_dense_propagate_literal" (densePropLitCallSpecWith Pre PFr F)) :
    ∀ a m Q X, densePropSpecWith Pre PFr F a m Q X →
      Func.wp Γ kissat_dense_propagate_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hpre0, hb0, hlen0, hw0, hnd0, hdm0, hm0, hQ⟩
  let St := FullHdr × ArrVals
  let Inv : St → Mem 64 → Prop := fun (hL, vsL) ml =>
    PFr h hL vs vsL ∧ DenseHdrBounds hL ∧ ArrLensOk hL densePropArrs vsL ∧
    Level0WitnessInv F0 F_cur hL vsL ∧ ArenaVarsNodup hL.arena_len.toNat vsL.arena ∧
    h.trail_end.toNat ≤ hL.trail_end.toNat ∧
    (Eq (hL.At hp) ⋆ ArrSet hL densePropArrs vsL ⋆ F hp hL ⋆ R) ml
  unfold Func.wp kissat_dense_propagate_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state0 (α := St) (fun st => h.cur_vars.toNat - st.1.propagated.toNat)
        Inv ?_ ?_
      · intro _ hLoop
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hLoop (h, vs) m ⟨hPFr.refl h vs, hb0, hlen0, hw0, hnd0,
              Nat.le_refl _, hm0⟩
      · rintro _ ⟨hL, vsL⟩ ml ⟨hfrL, hbL, hlenL, hwL, hndL, hteL, hmL⟩ hLoop
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := []) (fun _ mE => ∃ st, Inv st mE) ?_ ?_
            · rintro _ ⟨⟩ mE ⟨⟨hE, vsE⟩, hfrE, hbE, hlenE, hwE, hndE, hteE, hmE⟩
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine hQ (hE.inconsistent == 0#64) hE vsE mE hfrE hbE hlenE hwE hndE hteE ?_ ?_
                    hmE
                  · exact beq_iff_eq
                  · intro hbf
                    have hne : hE.inconsistent ≠ 0#64 := by
                      intro heq; rw [heq] at hbf; cases hbf
                    exact ⟨hwE.ext_sound.2 (hwE.inconsistent_sound hne), hne⟩
            · intro _ hExit
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hpr_lt : hL.propagated.toNat < hL.trail_end.toNat := by assumption
                    have hcv_eq : hL.cur_vars = h.cur_vars := hPFr.cur_vars hfrL
                    have hmv_lt := hbL.max_vars_lt; unfold dimacsBound at hmv_lt
                    have hte_le := hbL.trail_end_le; have hcv_le := hbL.cur_vars_le
                    have htr_len : vsL.trail.length = hL.max_vars.toNat := hlenL .trail (by decide)
                    have htr_ptr : hL.trail = h.trail := congrArg FullHdrCfg.trail (hPFr.cfg hfrL)
                    have hidx := dp_idx_mul4 hL.propagated (by omega)
                    have hpr_inc : (hL.propagated + 1#64).toNat = hL.propagated.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [arrSet_carve_denseProp_trail, htr_ptr] at hmL
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        let h1 := hL.set_propagated (hL.propagated + 1#64)
                        have hfr1 : PFr h h1 vs vsL := hPFr.set_prop hfrL
                        have hb1 : DenseHdrBounds h1 := dp_bounds_set_prop hbL (by omega)
                        have hlen1 : ArrLensOk h1 densePropArrs vsL := fun a ha => by
                          rw [expectedArrLen_congr_hdr (h := hL) (h' := h1) rfl]; exact hlenL a ha
                        have hw1 : Level0WitnessInv F0 F_cur h1 vsL := dp_inv_set_prop hwL
                        refine wp_call_of_spec _ _ (hLit _ _ _ X ?_)
                        dsimp only [densePropLitCallSpecWith, vals, Arg.val]
                        refine ⟨h1, F0, F_cur, vsL, R, hPFr.pres_pre hpre0 hfr1, hb1, hlen1, hw1,
                          hndL, hPFr.dense_mode hdm0 hfr1, ?_, ?_⟩
                        · rw [arrSet_carve_denseProp_trail,
                            ← ArrSet.congr_hdr (h := hL) (h' := h1) rfl,
                            ← hF hp hL h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl,
                            show h1.trail = h.trail from htr_ptr]
                          framecalc
                        · intro ok2 h2 vs2 m2 hfr2 hb2 hlen2 hw2 hnd2 hpr2 hte2 hnok2 hok2 hm2
                          have hfr02 := hPFr.trans hfr1 hfr2
                          have hte02 : h.trail_end.toNat ≤ h2.trail_end.toNat := by
                            change hL.trail_end.toNat ≤ h2.trail_end.toNat at hte2; omega
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine hLoop (h2, vs2) m2 ?_ ⟨hfr02, hb2, hlen2, hw2, hnd2, hte02,
                                  hm2⟩
                                change h.cur_vars.toNat - h2.propagated.toNat <
                                  h.cur_vars.toNat - hL.propagated.toNat
                                rw [hpr2]
                                change h.cur_vars.toNat - (hL.propagated + 1#64).toNat <
                                  h.cur_vars.toNat - hL.propagated.toNat
                                rw [hpr_inc, ← hcv_eq]; omega
                            · ftactic =>
                                have hok_f : ok2 = false := by cases ok2 <;> simp_all
                                obtain ⟨hunsat, hinc⟩ := hnok2 hok_f
                                exact hQ false h2 vs2 m2 hfr02 hb2 hlen2 hw2 hnd2 hte02
                                  ⟨(fun hf => by cases hf), fun hz => absurd hz hinc⟩
                                  (fun _ => ⟨hunsat, hinc⟩) hm2
                · ftactic =>
                    exact ⟨(hL, vsL), hfrL, hbL, hlenL, hwL, hndL, hteL, hmL⟩
                · ftactic =>
                    exact ⟨(hL, vsL), hfrL, hbL, hlenL, hwL, hndL, hteL, hmL⟩

/-- Unframed small-footprint WP soundness proof for `kissat_dense_propagate`. -/
public theorem kissat_dense_propagate_wp (Γ : Env)
    (hLit : Γ.Has "kissat_dense_propagate_literal" densePropagateLiteralSpec) :
    ∀ a m Q X, densePropagateSpec a m Q X →
      Func.wp Γ kissat_dense_propagate_body a m Q X :=
  fun a m Q X hs =>
    kissat_dense_propagate_wp_framed Γ (fun _ _ => True) DensePropFrame densePropFrame_ops
      denseEmpFrame
      (fun hp h h' hf _ => denseEmpFrame_cfgEq hp h h' hf.cfg)
      (fun a' m' Q' X' hs' =>
        hLit a' m' Q' X' (densePropLitCallSpecWith_le_spec a' m' Q' X' hs'))
      a m Q X (densePropSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Dense
