/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_tumble_finish
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Basic
public import LeanQbe.T.Examples.Kissat.Src.Parse
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_tumble_finish`
(`Proofs.Parse.kissat_tumble_finish`)

Verifies `Src.Parse.kissat_tumble_finish_body` against `Spec.Parse.tumbleFinishSpec`
(`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Parse

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Parse
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Parse

/-- WP soundness proof for `kissat_tumble_finish` against `Spec.Parse.tumbleFinishSpec`. -/
public theorem kissat_tumble_finish_wp (Γ : Env) :
    ∀ a m Q X, tumbleFinishSpec a m Q X →
      Func.wp Γ kissat_tumble_finish_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, vs, R, hb, hl, hm0, hQ⟩
  have hmv_lt := hb.mv_lt; have hext_lt := hb.extend_cap_lt
  have hmv_max := hb.mv_le_max; have hmx_lt := hb.max_vars_lt
  unfold dimacsBound at hmv_lt hext_lt hmx_lt
  have hfdl0 : vs.frame_dec.length = h.max_vars.toNat + 1 := hl .frame_dec (by decide)
  have hesl0 : vs.extend_stk.length = h.extend_cap.toNat := hl .extend_stk (by decide)
  dsimp only [TumbleFinishMem, ArrSet, tumbleFinishArrs, List.map, ArrSet.sepL, arrAtom] at hm0
  unfold Func.wp kissat_tumble_finish_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hno : ¬ h.d.mv.toNat < h.extend_cap.toNat := by bv_omega
        have hid : h.set_extend_len h.extend_len = h := by cases h; rfl
        refine hQ h.extend_len vs m0 hl (fun hlt => absurd hlt hno) (fun _ => ⟨rfl, rfl⟩) ?_
        rw [hid]
        dsimp only [TumbleFinishMem, ArrSet, tumbleFinishArrs, List.map, ArrSet.sepL, arrAtom]
        framecalc using hm0
    · ftactic =>
        have htum : h.d.mv.toNat < h.extend_cap.toNat := by bv_omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [i64])
              (fun (e, ()) m1 => ∃ fd1 ext1 : List (BitVec 32),
                e.toNat ≤ h.d.mv.toNat ∧
                fd1.length = h.max_vars.toNat + 1 ∧ ext1.length = h.extend_cap.toNat ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.frame_dec fd1 ⋆
                  array (t := i32) h.extend_stk ext1 ⋆ R) m1)
              (fun (e, ()) _ => h.d.mv.toNat - e.toNat)
              (by
                intro _ _
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine ⟨vs.frame_dec, vs.extend_stk, Nat.zero_le _, hfdl0, hesl0, ?_⟩
                    framecalc using hm0)
              (by
                rintro _ ⟨e, ⟨⟩⟩ m1 ⟨fd1, ext1, he_le, hfdl1, hesl1, hm1⟩ ih
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have he_lt : e.toNat < h.d.mv.toNat := by bv_omega
                      have he_fd : e.toNat < fd1.length := by omega
                      have he_m4 : (e * 4#64).toNat % 4 = 0 := by bv_omega
                      have he_d4 : (e * 4#64).toNat / 4 = e.toNat := by bv_omega
                      have he1_eq : (e + 1#64).toNat = e.toNat + 1 := by bv_omega
                      have he1_ext_nat : e.toNat + 1 < ext1.length := by omega
                      have he1_m4 : ((e + 1#64) * 4#64).toNat % 4 = 0 := by bv_omega
                      have he1_d4 : ((e + 1#64) * 4#64).toNat / 4 = (e + 1#64).toNat := by bv_omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [i32]) (fun _ m2 => m2 = m1) ?_ ?_
                          · rintro _ ⟨ev_val, ⟨⟩⟩ m2 rfl
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  change h.d.mv.toNat - (e + 1#64).toNat < h.d.mv.toNat - e.toNat
                                  rw [he1_eq]; omega
                              · ftactic =>
                                  rename_i m_s1 pk1 _ hpk1 hm_s1 m_s2 pk2 _ hpk2 hm_s2
                                  exact ⟨pk2, pk1,
                                    (by change (e + 1#64).toNat ≤ h.d.mv.toNat; rw [he1_eq]; omega),
                                    by omega, by omega, by framecalc using hm_s2⟩
                          · intro _ _
                            sym =>
                              fsteps_nogrp
                              all_goals ftactic => exact rfl
                  · ftactic =>
                      have he_mv : e.toNat = h.d.mv.toNat := by bv_omega
                      have h0_ext : 0 < ext1.length := by omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i m_st1 pk pk_h hpk hm_st1 m_st2 hm_st2
                          have hev : (extBlkFlag ||| extPermFlag : BitVec 32) = 2684354560#32 := by
                            decide
                          have h0div : (0 : Nat) / 4 = 0 := rfl
                          rw [pk_h, h0div] at hm_st2
                          let h' := h.set_extend_len (h.d.mv + 1#64)
                          let vs' := { vs with
                            frame_dec := fd1,
                            extend_stk := ext1.set 0
                              (extBlkFlag ||| extPermFlag ||| BitVec.setWidth 32 h.d.mv) }
                          have hl' : ArrLensOk h' tumbleFinishArrs vs' := fun a ha => by
                            simp only [tumbleFinishArrs, List.mem_cons, List.not_mem_nil,
                              or_false] at ha
                            rcases ha with rfl | rfl
                            · exact hfdl1
                            · dsimp only [ArrVals.get, ArrayFieldTag.elemTy, Val, vs', h',
                                expectedArrLen]
                              rw [List.length_set]
                              exact hesl1
                          refine hQ (h.d.mv + 1#64) vs' _ hl' (fun _ => rfl)
                            (fun hn => absurd htum hn) ?_
                          dsimp only [TumbleFinishMem, ArrSet, tumbleFinishArrs, List.map,
                            ArrSet.sepL, arrAtom, vs', h']
                          have hfr : (h.set_extend_len (h.d.mv + 1#64)).frame_dec = h.frame_dec :=
                            rfl
                          have hexp :
                              (h.set_extend_len (h.d.mv + 1#64)).extend_stk = h.extend_stk := rfl
                          rw [hfr, hexp, hev]
                          framecalc)

end LeanQbe.T.Examples.Kissat.Proofs.Parse
