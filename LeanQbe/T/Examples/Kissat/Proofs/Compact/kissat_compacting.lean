/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compacting
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_mul
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_div
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_from_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_to_u64
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof for `kissat_compacting` (`Proofs.Compact.kissat_compacting`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

private structure CompactingSt (h : FullHdr) where
  act : BitVec 64
  v : BitVec 64
  hv : v.toNat ≤ h.cur_vars.toNat
  hact : act.toNat ≤ v.toNat

/-- Canonical FrameCalc WP proof for `kissat_compacting`. -/
public theorem kissat_compacting_wp (Γ : Env)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hDiv : Γ.Has "f64u_div" f64uDivSpec)
    (hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hTo : Γ.Has "f64u_to_u64" f64uToU64Spec) :
    ∀ a m Q X, compactNeededSpec a m Q X →
      Func.wp Γ kissat_compacting_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X hs
  obtain ⟨h, fl, R, hmx_lt, hcv_le, hfl_len, hm, hQ⟩ := hs
  unfold dimacsBound at hmx_lt
  unfold Func.wp kissat_compacting_body
  sym =>
    fsteps_nogrp
    · ftactic => exact fun hf => Bool.noConfusion hf
    · ftactic =>
        have hdm0 : h.dense_mode = 0#64 := by assumption
        refine wp_while_state
          (fun st : CompactingSt h => (st.act, st.v, ()))
          (fun st => h.cur_vars.toNat - st.v.toNat)
          (fun _ m'' => m'' = m ∧ (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ R) m'')
          ?_ ?_
        · intro Jloop hJloop
          sym =>
            fstep
            ftactic => exact hJloop ⟨0#64, 0#64, Nat.zero_le _, Nat.zero_le _⟩ m ⟨rfl, hm⟩
        · rintro Jloop st mL ⟨hm_eq, hmL⟩ hstep
          rw [Blocks.get_here]; dsimp only
          sym =>
            fstep
            fstep
            · ftactic =>
                have hv_lt : st.v.toNat < h.cur_vars.toNat := hc
                have hact_le := st.hact
                have hv_fl : st.v.toNat < fl.length := by omega
                have hv4_div : (st.v * 4#64).toNat / 4 = st.v.toNat := by grind (instances := 0)
                have hv1_eq : (st.v + 1#64).toNat = st.v.toNat + 1 := by grind (instances := 0)
                have hact1_eq : (st.act + (1 : BitVec 64)).toNat = st.act.toNat + 1 := by
                  grind (instances := 0)
                refine wp_join_group (ts := [i64])
                  (fun (act', ()) mN => act'.toNat ≤ st.v.toNat + 1 ∧ mN = mL) ?_ ?_
                · rintro _ ⟨act', ⟨⟩⟩ mN ⟨hact', hmN⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hstep ⟨act', st.v + 1#64, by rw [hv1_eq]; omega,
                        by rw [hv1_eq]; exact hact'⟩ mN (by dsimp only; rw [hv1_eq]; omega)
                        ⟨hmN.trans hm_eq, hmN ▸ hmL⟩
                · intro Js hJs
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨by rw [hact1_eq]; omega, rfl⟩
                    · ftactic => exact ⟨by omega, rfl⟩
            · ftactic =>
                have hv_ge : ¬ st.v.toNat < h.cur_vars.toNat := by assumption
                have hv_eq : st.v = h.cur_vars := BitVec.eq_of_toNat_eq (by have := st.hv; omega)
                have hact_le : st.act.toNat ≤ h.cur_vars.toNat := hv_eq ▸ st.hact
                clear hstep Jloop
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_of_spec _ _ (hDiv _ mL _ X fun r1 => ?_)
                    dsimp only [Arg.val]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_of_spec _ _ (hFrom _ mL _ X fun r2 => ?_)
                        dsimp only [Arg.val]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_call_of_spec _ _ (hMul _ mL _ X fun r3 => ?_)
                            dsimp only [Arg.val]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_call_of_spec _ _ (hTo _ mL _ X fun r4 => ?_)
                                dsimp only [Arg.val]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rw [hm_eq]
                                    refine hQ (BitVec.ult r4 (h.cur_vars - st.act)) fun hres => ?_
                                    have hsub : (h.cur_vars - st.act).toNat =
                                        h.cur_vars.toNat - st.act.toNat :=
                                      bv64_sub_toNat hact_le
                                    rw [BitVec.ult_iff_toNat_lt, hsub] at hres
                                    exact ⟨hdm0, by omega⟩

end LeanQbe.T.Examples.Kissat.Proofs.Compact
