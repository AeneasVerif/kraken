/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_flush_units
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_dense_flush_units` (`Proofs.Dense.kissat_dense_flush_units`)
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

private theorem dfu_idx_mul4 (q : BitVec 64) (hq : q.toNat < 2 ^ 61) :
    (q * 4#64).toNat / 4 = q.toNat := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dfu_exit {Pre : FullHdr → ArrVals → Prop}
    {PFr : FullHdr → FullHdr → ArrVals → ArrVals → Prop}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hE : FullHdr}
    {vs vsE : ArrVals} {R : Mem 64 → Prop} {pr : BitVec 64} {mE : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    (hPFr : PropFrameOps Pre PFr)
    (hF : ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h')
    (hfrE : PFr h hE vs vsE) (hbE : DenseHdrBounds hE)
    (hlenE : ArrLensOk hE denseUnitArrs vsE) (hwE : CoreWitnessInv F0 F_cur hE vsE)
    (hndE : ArenaVarsNodup hE.arena_len.toNat vsE.arena) (hl0E : hE.cur_level = 0#64)
    (hpr : pr.toNat ≤ hE.trail_end.toNat)
    (hm : (Eq ((hE.set_propagated pr).At hp) ⋆ ArrSet hE denseUnitArrs vsE ⋆ F hp hE ⋆ R) mE)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      PFr h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' denseUnitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.cur_level = 0#64 → (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    Q (hE.inconsistent == 0#64, ()) mE := by
  let h1 := hE.set_propagated pr
  refine hQ (hE.inconsistent == 0#64) h1 vsE mE (hPFr.set_prop hfrE)
    { hbE with propagated_le := hpr }
    (fun a ha => by rw [expectedArrLen_congr_hdr (h := hE) (h' := h1) rfl]; exact hlenE a ha)
    { hwE with cur_level_le := hwE.cur_level_le } hndE hl0E ?_ ?_
  · intro hbf
    have hne : hE.inconsistent ≠ 0#64 := by intro heq; rw [heq] at hbf; cases hbf
    exact hwE.ext_sound.2 (hwE.inconsistent_sound hne)
  · rw [← ArrSet.congr_hdr (h := hE) (h' := h1) rfl,
      ← hF hp hE h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
    exact hm

/-- Framed WP soundness proof for `kissat_dense_flush_units`. -/
public theorem kissat_dense_flush_units_wp_framed (Γ : Env)
    (Pre : FullHdr → ArrVals → Prop)
    (PFr : FullHdr → FullHdr → ArrVals → ArrVals → Prop) (hPFr : PropFrameOps Pre PFr)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h')
    (hUnit : Γ.Has "kissat_dense_propagate_unit" (densePropUnitCallSpecWith Pre PFr F)) :
    ∀ a m Q X, denseFlushUnitsSpecWith Pre PFr F a m Q X →
      Func.wp Γ kissat_dense_flush_units_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hpre0, hb0, hlen0, hw0, hnd0, hl0, hdm0, hm0, hQ⟩
  let St := BitVec 64 × FullHdr × ArrVals
  let Inv : St → Mem 64 → Prop := fun (q, hL, vsL) ml =>
    PFr h hL vs vsL ∧ DenseHdrBounds hL ∧ ArrLensOk hL denseUnitArrs vsL ∧
    CoreWitnessInv F0 F_cur hL vsL ∧ ArenaVarsNodup hL.arena_len.toNat vsL.arena ∧
    hL.cur_level = 0#64 ∧ q.toNat ≤ h.cur_vars.toNat ∧
    (Eq (hL.At hp) ⋆ ArrSet hL denseUnitArrs vsL ⋆ F hp hL ⋆ R) ml
  unfold Func.wp kissat_dense_flush_units_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state1 (α := St) (fun st => st.1)
        (fun st => h.cur_vars.toNat - st.1.toNat) Inv ?_ ?_
      · intro _ hLoop
        sym =>
          fsteps_nogrp
          ftactic =>
            have hpr_le := hb0.propagated_le; have hte_le := hb0.trail_end_le
            exact hLoop (h.propagated, h, vs) m ⟨hPFr.refl h vs, hb0, hlen0, hw0,
              hnd0, hl0, by omega, hm0⟩
      · rintro _ ⟨q, hL, vsL⟩ ml ⟨hfrL, hbL, hlenL, hwL, hndL, hl0L, hqL, hmL⟩ hLoop
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := []) (fun _ mE => ∃ hE vsE, Inv (q, hE, vsE) mE) ?_ ?_
            · rintro _ ⟨⟩ mE ⟨hE, vsE, hfrE, hbE, hlenE, hwE, hndE, hl0E, hqE, hmE⟩
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (ts := [i64])
                    (fun (pr, ()) mP => pr.toNat ≤ hE.trail_end.toNat ∧ mP = mE) ?_ ?_
                  · rintro _ ⟨pr, ⟨⟩⟩ mP ⟨hpr, rfl⟩
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact dfu_exit hPFr hF hfrE hbE hlenE hwE hndE hl0E hpr (by framecalc) hQ
                  · intro _ hSel
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact ⟨by assumption, rfl⟩
                      · ftactic => exact ⟨Nat.le_refl _, rfl⟩
            · intro _ hExit
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hq_lt : q.toNat < hL.trail_end.toNat := by assumption
                    have hcv_eq : hL.cur_vars = h.cur_vars := hPFr.cur_vars hfrL
                    have hmv_lt := hbL.max_vars_lt; unfold dimacsBound at hmv_lt
                    have hte_le := hbL.trail_end_le; have hcv_le := hbL.cur_vars_le
                    have htr_len : vsL.trail.length = hL.max_vars.toNat := hlenL .trail (by decide)
                    have htr_ptr : hL.trail = h.trail := congrArg FullHdrCfg.trail (hPFr.cfg hfrL)
                    have hidx := dfu_idx_mul4 q (by omega)
                    have hq_inc : (q + 1#64).toNat = q.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [arrSet_carve_denseUnit_trail, htr_ptr] at hmL
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_of_spec _ _ (hUnit _ ml _ X ?_)
                        dsimp only [densePropUnitCallSpecWith, vals, Arg.val]
                        refine ⟨hL, F0, F_cur, vsL, R, hPFr.pres_pre hpre0 hfrL, hbL, hlenL, hwL,
                          hndL, hl0L, hPFr.dense_mode hdm0 hfrL, ?_, ?_⟩
                        · rw [arrSet_carve_denseUnit_trail, htr_ptr]; exact hmL
                        · intro ok2 h2 vs2 m2 hfr2 hb2 hlen2 hw2 hnd2 hl02 hnok2 hm2
                          have hfr02 := hPFr.trans hfrL hfr2
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine hLoop (q + 1#64, h2, vs2) m2 ?_
                                  ⟨hfr02, hb2, hlen2, hw2, hnd2, hl02,
                                    by rw [hq_inc, ← hcv_eq]; omega, hm2⟩
                                change h.cur_vars.toNat - (q + 1#64).toNat <
                                  h.cur_vars.toNat - q.toNat
                                rw [hq_inc, ← hcv_eq]; omega
                            · ftactic =>
                                have hok_f : ok2 = false := by cases ok2 <;> simp_all
                                exact hQ false h2 vs2 m2 hfr02 hb2 hlen2 hw2 hnd2 hl02
                                  (fun _ => hnok2 hok_f) hm2
                · ftactic =>
                    exact ⟨hL, vsL, hfrL, hbL, hlenL, hwL, hndL, hl0L, hqL, hmL⟩
                · ftactic =>
                    exact ⟨hL, vsL, hfrL, hbL, hlenL, hwL, hndL, hl0L, hqL, hmL⟩

/-- Unframed small-footprint WP soundness proof for `kissat_dense_flush_units`. -/
public theorem kissat_dense_flush_units_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_dense_propagate_unit" densePropagateUnitSpec) :
    ∀ a m Q X, denseFlushUnitsSpec a m Q X →
      Func.wp Γ kissat_dense_flush_units_body a m Q X :=
  fun a m Q X hs =>
    kissat_dense_flush_units_wp_framed Γ (fun _ _ => True) DensePropFrame densePropFrame_ops
      denseEmpFrame
      (fun hp h h' hf => denseEmpFrame_cfgEq hp h h' hf.cfg)
      (fun a' m' Q' X' hs' =>
        hUnit a' m' Q' X' (densePropUnitCallSpecWith_le_spec a' m' Q' X' hs'))
      a m Q X (denseFlushUnitsSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Dense
