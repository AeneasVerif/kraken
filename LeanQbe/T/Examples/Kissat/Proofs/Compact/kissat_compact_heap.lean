/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_heap
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_push_heap
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof for `kissat_compact_heap` (`Proofs.Compact.kissat_compact_heap`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

private structure HZeroPosSt (ps : List (BitVec 32)) (ncv : Nat) where
  i : BitVec 64
  psL : List (BitVec 32)
  hi : i.toNat ≤ ncv
  hlen_ps : psL.length = ps.length

private structure HLoop2St (hparr ps : List (BitVec 32)) (old_hlen : Nat) where
  i : BitVec 64
  hlen' : BitVec 64
  hpL : List (BitVec 32)
  psL : List (BitVec 32)
  hi : i.toNat ≤ old_hlen
  hlen_hp : hpL.length = hparr.length
  hlen_ps : psL.length = ps.length

private structure HLoop2NextSt (hparr ps : List (BitVec 32)) where
  hlen' : BitVec 64
  hpL : List (BitVec 32)
  psL : List (BitVec 32)
  hlen_hp : hpL.length = hparr.length
  hlen_ps : psL.length = ps.length

private theorem hsep_lcomm (p q r : Mem 64 → Prop) : (p ⋆ (q ⋆ r)) = (q ⋆ (p ⋆ r)) := by
  rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm p q, Std.ExtHashMap.sep_assoc]

private theorem hmem_to_push {h : FullHdr} {hp : BitVec 64}
    {sc : List (BitVec 64)} {hpL psL : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 h.score sc ⋆ array (t := i32) h.heap hpL ⋆
      array (t := i32) h.pos psL ⋆ R) m) :
    (HeapMem hp h hpL psL sc ⋆ R) m := by
  simp only [HeapMem, Std.ExtHashMap.sep_assoc] at hm ⊢
  rw [hsep_lcomm (array64 h.score sc) (array (t := i32) h.heap hpL)] at hm
  rw [hsep_lcomm (array64 h.score sc) (array (t := i32) h.pos psL) R] at hm
  exact hm

private theorem hmem_from_push {h : FullHdr} {hp : BitVec 64}
    {sc : List (BitVec 64)} {hpL psL : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (HeapMem hp h hpL psL sc ⋆ R) m) :
    (Eq (h.At hp) ⋆ array64 h.score sc ⋆ array (t := i32) h.heap hpL ⋆
      array (t := i32) h.pos psL ⋆ R) m := by
  simp only [HeapMem, Std.ExtHashMap.sep_assoc] at hm ⊢
  rw [hsep_lcomm (array (t := i32) h.pos psL) (array64 h.score sc) R] at hm
  rw [hsep_lcomm (array (t := i32) h.heap hpL) (array64 h.score sc)] at hm
  exact hm

/-- Canonical FrameCalc WP proof for `kissat_compact_heap`. -/
public theorem kissat_compact_heap_wp (Γ : Env)
    (hpush : Γ.Has "kissat_push_heap" pushHeapSpec) :
    ∀ a m Q X, compactHeapSpec a m Q X →
      Func.wp Γ kissat_compact_heap_body a m Q X := by
  rintro ⟨hp, ncv, ⟨⟩⟩ m Q X ⟨h, sc, hparr, ps, fl, map, R, hOk, hm, hQ⟩
  rcases hOk with ⟨hmax_lt, hcv_le, hncv_le, hsc_len, hhp_len, hps_len, hfl_len, hmap_len⟩
  have hmax_bd : h.max_vars.toNat < 2 ^ 32 := by unfold Ref.dimacsBound at hmax_lt; omega
  have hcv_bd : h.cur_vars.toNat < 2 ^ 32 := by omega
  let h0 := h.set_heap_len 0#64
  have h0_heap : h0.heap = h.heap := rfl
  have h0_pos : h0.pos = h.pos := rfl
  have h0_score : h0.score = h.score := rfl
  have h0_flags : h0.flags = h.flags := rfl
  have h0_ws1 : h0.work_stk1 = h.work_stk1 := rfl
  unfold Func.wp kissat_compact_heap_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state1 (fun x : BitVec 64 => x)
        (fun cap_hl mC => cap_hl.toNat ≤ h.max_vars.toNat ∧ mC = m) ?_ ?_
      · intro J cap_hl mC ⟨hcap, hmC⟩
        subst hmC
        rw [Blocks.get_here]; dsimp only
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_while_state
              (fun st : HZeroPosSt ps ncv.toNat => (st.i, ()))
              (fun st => ncv.toNat - st.i.toNat)
              (fun st m1 => (Eq (h0.At hp) ⋆ array64 h.score sc ⋆ array (t := i32) h.heap hparr ⋆
                array (t := i32) h.pos st.psL ⋆ array (t := i32) h.flags fl ⋆
                array (t := i32) h.work_stk1 map ⋆ R) m1)
              ?_ ?_
            · intro J1 hJ1
              rename_i m0 hm0
              exact hJ1 ⟨0#64, ps, Nat.zero_le _, rfl⟩ m0
                (by simp only [h0, Std.ExtHashMap.sep_assoc] at hm0 ⊢; exact hm0)
            · rintro J1 st1 m1 hm1 hstep1
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hi_ps : st1.i.toNat < st1.psL.length := by rw [st1.hlen_ps]; omega
                    have hi4_div : (st1.i * 4#64).toNat / 4 = st1.i.toNat :=
                      bv64_mul4_div4 (by omega)
                    have hi4_mod : (st1.i * 4#64).toNat % 4 = 0 :=
                      bv64_mul4_mod4 (by omega)
                    sym =>
                      fsteps
                      ftactic =>
                        rename_i m1a ps1 hps1 hlen_ps1 hm1a
                        have hi1 : (st1.i + 1#64).toNat = st1.i.toNat + 1 :=
                          bv64_add1_toNat (by omega)
                        exact hstep1 ⟨st1.i + 1#64, ps1, by omega, by rw [hlen_ps1, st1.hlen_ps]⟩
                          m1a (by dsimp only; rw [hi1]; have := hc; omega)
                          (by simp only [Std.ExtHashMap.sep_assoc] at hm1a ⊢; exact hm1a)
                · ftactic =>
                    refine wp_while_state
                      (fun st2 : HLoop2St hparr ps cap_hl.toNat => (st2.i, ()))
                      (fun st2 => cap_hl.toNat - st2.i.toNat)
                      (fun st2 m2 => (Eq ((h.set_heap_len st2.hlen').At hp) ⋆
                        array64 h.score sc ⋆ array (t := i32) h.heap st2.hpL ⋆
                        array (t := i32) h.pos st2.psL ⋆ array (t := i32) h.flags fl ⋆
                        array (t := i32) h.work_stk1 map ⋆ R) m2)
                      ?_ ?_
                    · intro J2 hJ2
                      exact hJ2 ⟨0#64, 0#64, hparr, st1.psL, Nat.zero_le _, rfl, st1.hlen_ps⟩ m1
                        (by simp only [h0, Std.ExtHashMap.sep_assoc] at hm1 ⊢; exact hm1)
                    · rintro J2 st2 m2 hm2 hstep2
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hi_hp : st2.i.toNat < st2.hpL.length := by rw [st2.hlen_hp]; omega
                            have hi4_div : (st2.i * 4#64).toNat / 4 = st2.i.toNat :=
                              bv64_mul4_div4 (by omega)
                            have hi4_mod : (st2.i * 4#64).toNat % 4 = 0 :=
                              bv64_mul4_mod4 (by omega)
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                let ov := st2.hpL[(st2.i * 4#64).toNat / 4]'(by
                                  rw [hi4_div]; exact hi_hp)
                                refine wp_join_state
                                  (fun _ : HLoop2NextSt hparr ps => ())
                                  (fun stN mN => (Eq ((h.set_heap_len stN.hlen').At hp) ⋆
                                    array64 h.score sc ⋆ array (t := i32) h.heap stN.hpL ⋆
                                    array (t := i32) h.pos stN.psL ⋆ array (t := i32) h.flags fl ⋆
                                    array (t := i32) h.work_stk1 map ⋆ R) mN)
                                  ?_ ?_
                                · rintro _ stN mN hmN
                                  rw [Blocks.get_here]
                                  have hi1 : (st2.i + 1#64).toNat = st2.i.toNat + 1 :=
                                    bv64_add1_toNat (by omega)
                                  sym =>
                                    fstep
                                    ftactic =>
                                      exact hstep2 ⟨st2.i + 1#64, stN.hlen', stN.hpL, stN.psL,
                                        by omega, stN.hlen_hp, stN.hlen_ps⟩ mN
                                        (by dsimp only; rw [hi1]; have := hc; omega) hmN
                                · intro Js_next hJs_next
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hov_lt : ov.toNat < h.max_vars.toNat := by
                                          dsimp only [ov]; have := hc; grind (instances := 0)
                                        have hov_map :
                                            (ov.setWidth 64 * 4#64).toNat / 4 < map.length := by
                                          have : (ov.setWidth 64 * 4#64).toNat / 4 = ov.toNat := by
                                            grind (instances := 0)
                                          omega
                                        have hov_mod : (ov.setWidth 64 * 4#64).toNat % 4 = 0 := by
                                          grind (instances := 0)
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            let nv := map[(ov.setWidth 64 * 4#64).toNat / 4]'hov_map
                                            refine wp_join_state
                                              (fun _ : HLoop2NextSt hparr ps => ())
                                              (fun stD mD =>
                                                (Eq ((h.set_heap_len stD.hlen').At hp) ⋆
                                                  array64 h.score sc ⋆
                                                  array (t := i32) h.heap stD.hpL ⋆
                                                  array (t := i32) h.pos stD.psL ⋆
                                                  array (t := i32) h.flags fl ⋆
                                                  array (t := i32) h.work_stk1 map ⋆ R) mD)
                                              ?_ ?_
                                            · rintro _ stD mD hmD
                                              rw [Blocks.get_here]
                                              exact hJs_next stD mD hmD
                                            · intro Js_done hJs_done
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    let h' := h.set_heap_len st2.hlen'
                                                    let R_p := (array (t := i32) h.flags fl ⋆
                                                      array (t := i32) h.work_stk1 map ⋆ R)
                                                    let Pp : Post [] := fun _ m' =>
                                                      ∃ (hl' : BitVec 64)
                                                        (hp' ps' : List (BitVec 32)),
                                                        hp'.length = st2.hpL.length ∧
                                                        ps'.length = st2.psL.length ∧
                                                        (HeapMem hp (h.set_heap_len hl')
                                                          hp' ps' sc ⋆ R_p) m'
                                                    have hOk_p :
                                                        HeapOk h' st2.hpL st2.psL sc :=
                                                      ⟨hcv_bd,
                                                        (by change h.cur_vars.toNat ≤ _
                                                            rw [st2.hlen_hp]; omega),
                                                        (by change h.cur_vars.toNat ≤ _
                                                            rw [st2.hlen_ps]; omega),
                                                        (by change h.cur_vars.toNat ≤ _; omega)⟩
                                                    have hm2' : (Eq (h'.At hp) ⋆
                                                        array64 h'.score sc ⋆
                                                        array (t := i32) h'.heap st2.hpL ⋆
                                                        array (t := i32) h'.pos st2.psL ⋆
                                                        R_p) m2 := by
                                                      simp only [R_p, h', Std.ExtHashMap.sep_assoc]
                                                        at hm2 ⊢
                                                      exact hm2
                                                    unfold wp
                                                    dsimp only [vals, Arg.val]
                                                    refine ⟨Pp, X, hpush _ m2 Pp X ?_,
                                                      fun _ m' hm' => ?_, fun _ _ _ _ hx => hx⟩
                                                    · refine ⟨h', st2.hpL, st2.psL, sc, R_p, hOk_p,
                                                        hmem_to_push hm2', ?_⟩
                                                      intro hl' hp' ps' m' hhp' hps' hm''
                                                      exact ⟨hl', hp', ps', hhp', hps', hm''⟩
                                                    · rcases hm' with
                                                        ⟨hl', hp', ps', hhp', hps', hm''⟩
                                                      have hm_back := hmem_from_push hm''
                                                      simp only [R_p,
                                                        Std.ExtHashMap.sep_assoc] at hm_back
                                                      sym =>
                                                        fstep
                                                        ftactic =>
                                                          exact hJs_done ⟨hl', hp', ps',
                                                            hhp'.trans st2.hlen_hp,
                                                            hps'.trans st2.hlen_ps⟩ m' (by
                                                            simp only [Std.ExtHashMap.sep_assoc]
                                                            exact hm_back)
                                                · ftactic =>
                                                    exact hJs_done ⟨st2.hlen', st2.hpL, st2.psL,
                                                      st2.hlen_hp, st2.hlen_ps⟩ m2 hm2
                                                · ftactic =>
                                                    exact hJs_done ⟨st2.hlen', st2.hpL, st2.psL,
                                                      st2.hlen_hp, st2.hlen_ps⟩ m2 hm2
                                                · ftactic =>
                                                    exact hJs_done ⟨st2.hlen', st2.hpL, st2.psL,
                                                      st2.hlen_hp, st2.hlen_ps⟩ m2 hm2
                                    · ftactic =>
                                        exact hJs_next ⟨st2.hlen', st2.hpL, st2.psL,
                                          st2.hlen_hp, st2.hlen_ps⟩ m2 hm2
                        · ftactic =>
                            exact hQ st2.hlen' st2.hpL st2.psL m2 st2.hlen_hp st2.hlen_ps (by
                              simp only [Std.ExtHashMap.sep_assoc] at hm2 ⊢; exact hm2)
      · intro J hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact ⟨Nat.le_refl _, rfl⟩
          · ftactic =>
              have hle : h.heap_len.toNat ≤ h.max_vars.toNat := by
                have := hc; omega
              exact ⟨hle, rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Compact
