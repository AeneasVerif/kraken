/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_refine_signatures
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep_refine_signatures`
(`Proofs.Sweep.kissat_sweep_refine_signatures`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

private theorem refSig_arr_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h sweepSimArrs vs =
      (array (t := i32) h.work_stk1 vs.work_stk1 ⋆
       array (t := i64) h.sim_sig vs.sim_sig ⋆
       array (t := i32) h.glue_used vs.glue_used ⋆
       array (t := i32) h.scratch_buf vs.scratch_buf) := by
  simp only [sweepSimArrs, ArrSet.cons, ArrSet.nil, arrAtom, array64_eq_array, sep_emp, sep_assoc]

/-- FrameCalc WP soundness proof for `kissat_sweep_refine_signatures`. -/
public theorem kissat_sweep_refine_signatures_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ args m Q X, sweepRefineSigSpec args m Q X →
      Func.wp Γ kissat_sweep_refine_signatures_body args m Q X := by
  rintro ⟨hp, nv, bit_idx, ⟨⟩⟩ m Q X
    ⟨h, vs, R, hmv_lt, hcap_lt, hcv_le, hlen, heff, hnv_L, hknv_eff, hnv_mx, hcone, hm, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks := kittenStateOfScratch L vs.scratch_buf
  have hsig_len : vs.sim_sig.length = h.max_vars.toNat := hlen .sim_sig (by decide)
  have hws_len : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  unfold Func.wp kissat_sweep_refine_signatures_body
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hMaxV
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        · ftactic => exact hQ vs.sim_sig m hsig_len (by simpa using hm)
        · ftactic => exact hQ vs.sim_sig m hsig_len (by simpa using hm)
        · ftactic =>
            have hmv_nz : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ≠
                0#32 := by assumption
            have hmaxV_pos : 0 < kittenMaxVars h.scratch_cap.toNat :=
              Nat.pos_of_ne_zero fun hz => hmv_nz (by simp [hz])
            have hmin_scr : kittenMinScr ≤ h.scratch_cap.toNat :=
              (kittenMaxVars_pos_bounds hmaxV_pos).1
            have hL : L.Valid := kittenLayoutOfCap_valid hmin_scr hcap_lt
            have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin_scr
            have hmv_eq :
                (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 :=
              sim_mv32_eq hmin_scr
            have hmv_nat : L.mv32.toNat = L.maxV := kittenLayout_mv32_toNat hL
            let E := kittenSubOf L ks.max_v.toNat
            have hE : E.Valid := kittenSubOf_valid hL ks.max_v.toNat
            have hE_eff : E.effV = ks.max_v.toNat := kittenSubOf_effV heff
            have hE_mv : ks.max_v = E.mv32 := by
              dsimp only [E, KittenSub.mv32]; rw [hE_eff]; simp
            have hE_eq : kittenSubOfSlab L (vs.scratch_buf.drop L.k6Base) = E := rfl
            have hscr_L : vs.scratch_buf.length = L.scrLen := hscr_len.trans hL_scr.symm
            rw [refSig_arr_eq] at hm
            rw [array_scratch_eq_kitten hL hscr_L, hE_eq] at hm
            rw [kittenMem_eq_sim] at hm
            have hkPtr : h.scratch_buf +
                BitVec.setWidth 64 ((1280 : BitVec 32) + (L.mv32 <<< OfNat.ofNat 1)) * 4 =
                L.kPtr h.scratch_buf := sim_kPtr_eq L hL h.scratch_buf
            have hvals_ptr := swp_ptr_vals (L.kPtr h.scratch_buf) hE
            have hmv_lt31 : L.maxV < 2 ^ 31 := by have := hL.2.1; omega
            have hdrop : (vs.scratch_buf.drop L.k6Base).length = E.cap.slabLen := by
              rw [List.length_drop, hscr_L, kittenSubOf_cap L ks.max_v.toNat]
              unfold KittenLayout.scrLen KittenLayout.slabLen; omega
            have hsh_ks : ks.ShapesOk E := kittenShapesOk_ofSlabAt_eq hE hdrop
            have hkh_len :
                (kittenHdrWords (KittenState.ofSlab L (vs.scratch_buf.drop L.k6Base))).length =
                  32 :=
              kittenHdrWords_length hsh_ks.hdrTail_len
            have htk_len : (vs.scratch_buf.take L.k6Base).length = L.k6Base :=
              List.length_take_of_le (by rw [hscr_L]; unfold KittenLayout.scrLen; omega)
            have hfl_addr :
                L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oFlags) =
                  BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf := by grind
            have hvl_addr :
                L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals) =
                  BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf := by grind
            rw [hmv_eq, hkPtr]
            sym =>
              fsteps_nogrp
              ftactic =>
                let Rloop :=
                  Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                  array (t := i32) h.glue_used vs.glue_used ⋆
                  array (t := i32) h.scratch_buf (vs.scratch_buf.take L.k6Base) ⋆
                  array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
                  array (t := i32) (BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf)
                    ks.flags ⋆
                  array (t := i8) (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf)
                    ks.vals ⋆
                  kittenSimRest E (L.kPtr h.scratch_buf) ks ⋆ R
                refine wp_loop_inv (ts := [i32])
                  (fun (i, ()) ml => i.toNat ≤ nv.toNat ∧ ∃ sig : List (BitVec 64),
                    sig.length = h.max_vars.toNat ∧
                    (array (t := i64) h.sim_sig sig ⋆ Rloop) ml)
                  (fun (i, ()) _ => nv.toNat - i.toNat) ?_ ?_
                · intro _ hJ
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨Nat.zero_le _, vs.sim_sig, hsig_len, ?_⟩
                      rw [hfl_addr, hvl_addr] at hm
                      exact sep_cast hm (by dsimp only [Rloop]; ac_rfl)
                · rintro _ ⟨i, ⟨⟩⟩ ml ⟨hi_le, sig, hsigL, hml⟩ hJ
                  rw [Blocks.get_here]; dsimp only
                  dsimp only [Rloop] at hml
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hi_lt : i.toNat < nv.toNat := by assumption
                        have hi_ws : (i.setWidth 64).toNat < vs.work_stk1.length := by
                          rw [hws_len]; have := hcone i.toNat hi_lt; grind
                        have hgv_lt :
                            (vs.work_stk1[(i.setWidth 64).toNat]'hi_ws).toNat <
                              h.max_vars.toNat := by
                          have hg := hcone i.toNat hi_lt
                          rw [List.getElem?_eq_getElem (by rw [hws_len]; grind),
                            Option.getD_some] at hg
                          grind
                        have hgv_sig :
                            ((vs.work_stk1[(i.setWidth 64).toNat]'hi_ws).setWidth 64).toNat <
                              sig.length := by
                          rw [hsigL]; grind
                        have hi_kimp : 1280 + i.toNat < (vs.scratch_buf.take L.k6Base).length := by
                          rw [htk_len]; unfold KittenLayout.k6Base
                          change nv.toNat ≤ L.maxV at hnv_L; omega
                        have hi1 : (i + 1).toNat = i.toNat + 1 := by grind
                        have h21 :
                            (kittenHdrWords
                              (KittenState.ofSlab L (vs.scratch_buf.drop L.k6Base)))[21]'(by
                              rw [kittenHdrWords_length_eq]; omega) = E.mv32 := hE_mv
                        have h0 :
                            (kittenHdrWords
                              (KittenState.ofSlab L (vs.scratch_buf.drop L.k6Base)))[0]'(by
                              rw [kittenHdrWords_length_eq]; omega) = ks.nv := rfl
                        rw [h21, hvals_ptr, hvl_addr]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_state (fun _ : List (BitVec 64) => ())
                              (fun sig' m' => sig'.length = h.max_vars.toNat ∧
                                (array (t := i64) h.sim_sig sig' ⋆ Rloop) m')
                              (fun _ sig' m' ⟨hsig', hm'⟩ => by
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hi1]; omega
                                  · ftactic => exact ⟨by grind, sig', hsig', hm'⟩)
                              (fun Jif hJif => by
                                refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = ml)
                                  (fun _ _ m' hm' => by
                                    rw [Blocks.get_here]; subst hm'
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        rename_i _ pk _ hpk hm_next
                                        exact hJif pk _ ⟨hpk.trans hsigL,
                                          sep_cast hm_next
                                            (by dsimp only [Rloop]; simp only [sep_assoc])⟩)
                                  (fun Jelse hJelse => by
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hki_lt :
                                              ((vs.scratch_buf.take L.k6Base)[i.toNat + 1280]'(by
                                                omega)).toNat < ks.nv.toNat := by
                                            rw [← h0]; assumption
                                          have hki_vals :
                                              (((vs.scratch_buf.take L.k6Base)[i.toNat + 1280]'(by
                                                omega)) <<< (1 : Nat)).toNat < ks.vals.length := by
                                            rw [hsh_ks.vals_len, hE_eff]
                                            have := hL.2.1; have := heff.2.1; grind
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                rename_i _ pk _ hpk hm_next
                                                exact hJif pk _ ⟨hpk.trans hsigL,
                                                  sep_cast hm_next
                                                    (by dsimp only [Rloop]; simp only [sep_assoc])⟩
                                            · ftactic => exact hJelse () ml rfl
                                      · ftactic => exact hJelse () ml rfl))
                    · ftactic =>
                        refine hQ sig ml hsigL ?_
                        have hm' : (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                            array (t := i64) h.sim_sig sig ⋆
                            array (t := i32) h.glue_used vs.glue_used ⋆
                            (array (t := i32) h.scratch_buf (vs.scratch_buf.take L.k6Base) ⋆
                              kittenMem E (L.kPtr h.scratch_buf) ks) ⋆ R) ml := by
                          dsimp only [FullHdr.At] at hml ⊢
                          rw [kittenMem_eq_sim, hfl_addr, hvl_addr]
                          have hpre :
                              (Eq (h.toBytes.At hp) ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                                array (t := i64) h.sim_sig sig) =
                              (array (t := i64) h.sim_sig sig ⋆ Eq (h.toBytes.At hp) ⋆
                                array (t := i32) h.work_stk1 vs.work_stk1) := by ac_rfl
                          refine sep_cast hml ?_
                          simp only [← sep_assoc]
                          rw [hpre]
                        have hm'' : (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆
                            array (t := i64) h.sim_sig sig ⋆
                            array (t := i32) h.glue_used vs.glue_used ⋆
                            array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R) ml := by
                          rw [array_scratch_eq_kitten hL hscr_L, hE_eq]
                          exact hm'
                        rw [refSig_arr_eq]
                        exact sep_cast hm'' (by ac_rfl)

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
