/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
public import LeanQbe.T.Examples.Bitblast.Spec.Driver
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_eval_miter_with_retry` (`Proofs.ArtSolver.bv_eval_miter_with_retry`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_eval_miter_with_retry` against
`bvEvalMiterWithRetrySpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver

open Std Std.ExtHashMap Std.Tactic.BVDecide LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver

open scoped LeanQbe.T.C0Grind

private def evalRetryOuterInv (progPtr workBase maxBbAvail : BitVec 64)
    (progBytes : List UInt8) (R : Mem 64 → Prop) : BitVec 64 → Mem 64 → Prop :=
  fun bb ml =>
    bb.toNat ≤ maxBbAvail.toNat ∧
    (128 ≤ maxBbAvail.toNat → 128 ≤ bb.toNat) ∧
    (bytes progPtr progBytes ⋆ region workBase maxBbAvail.toNat ⋆ R) ml

private theorem bv64_shr1_toNat (x : BitVec 64) :
    (x >>> (OfNat.ofNat 1 : Nat)).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_shl1_toNat {x : BitVec 64} (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< (OfNat.ofNat 1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (x.toNat * 2 ^ 1) % 2 ^ 64 = 2 * x.toNat
  rw [Nat.pow_one, Nat.mod_eq_of_lt (by c0_grind)]; c0_grind

private theorem bv64_add1_of_lt128 {zi : BitVec 64} (hc : zi.toNat < (128 : BitVec 64).toNat) :
    zi.toNat < 128 ∧ (zi + (1 : BitVec 64)).toNat = zi.toNat + 1 := by
  rw [show (128 : BitVec 64).toNat = 128 from rfl] at hc
  refine ⟨hc, ?_⟩
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hc 1) (by decide))]

private abbrev init_branches := @split_init_branches

private theorem retry_collapse_blast_clean {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {workBase maxBbAvail progPtr : BitVec 64} {progBytes : List UInt8}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {bb : BitVec 64} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr ab so aw ht lp)
    (hwb : cfg.work_base = workBase) (hav : cfg.avail = bb.toNat)
    (hbb_le : bb.toNat ≤ maxBbAvail.toNat) (_hmax_64 : maxBbAvail.toNat ≤ 2 ^ 64)
    (hm : (bytes progPtr progBytes ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆
      region (workBase + bb) (maxBbAvail.toNat - bb.toNat) ⋆ R) m) :
    (bytes progPtr progBytes ⋆ region workBase maxBbAvail.toNat ⋆ R) m := by
  rw [show workBase + bb = workBase + BitVec.ofNat 64 bb.toNat by simp] at hm
  have h1 : ((region workBase bb.toNat ⋆
      region (workBase + BitVec.ofNat 64 bb.toNat) (maxBbAvail.toNat - bb.toNat)) ⋆
      bytes progPtr progBytes ⋆ R) m := by
    sep_frame hm; exact fun _ hx => hwb ▸ hav ▸ bvBlastMem_to_region hok hx
  rw [region_merge_eq (n := maxBbAvail.toNat) (by c0_grind) _hmax_64] at h1
  fperm h1

private theorem retry_split_bb {progPtr workBase maxBbAvail bb : BitVec 64}
    {progBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hbb_le : bb.toNat ≤ maxBbAvail.toNat) (_hmax_64 : maxBbAvail.toNat ≤ 2 ^ 64)
    (hm : (bytes progPtr progBytes ⋆ region workBase maxBbAvail.toNat ⋆ R) m) :
    (bytes progPtr progBytes ⋆ region workBase bb.toNat ⋆
      (region (workBase + bb) (maxBbAvail.toNat - bb.toNat) ⋆ R)) m := by
  rw [show workBase + bb = workBase + BitVec.ofNat 64 bb.toNat by simp]
  rw [show maxBbAvail.toNat = bb.toNat + (maxBbAvail.toNat - bb.toNat) by c0_grind,
    region_split (by c0_grind)] at hm
  fperm hm

/-- FrameCalc WP soundness proof for `bv_eval_miter_with_retry` against
`bvEvalMiterWithRetrySpec`. -/
public theorem bv_eval_miter_with_retry_wp (Γ : Env)
    (hInit : Γ.Has "bv_init_workspace" bvInitWorkspaceSpec)
    (hEval : Γ.Has "bv_eval_program" bvEvalProgramSpec) :
    bvEvalMiterWithRetrySpec.Le (Func.wp Γ bv_eval_miter_with_retry_body) := by
  rintro ⟨progPtr, workBase, maxBbAvail, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, hprog_fit, hwb_fit, hm, hQ⟩
  have hmax_64 : maxBbAvail.toNat ≤ 2 ^ 64 := Nat.le_of_lt maxBbAvail.isLt
  unfold Func.wp bv_eval_miter_with_retry_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state1 (t := i64) (α := BitVec 64) (fun bb => bb)
        (fun bb ml =>
          bb.toNat ≤ maxBbAvail.toNat ∧
          (128 ≤ maxBbAvail.toNat → 128 ≤ bb.toNat) ∧
          ml = m) ?_ ?_
      · rintro J bb0 ml0 ⟨hbb0_le, hbb0_ge, hml0⟩
        subst ml0
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_while_state1 (fun bb : BitVec 64 => bb)
              (fun bb => maxBbAvail.toNat - bb.toNat)
              (evalRetryOuterInv progPtr workBase maxBbAvail progBytes R) ?_ ?_
            · intro Jw hJw
              sym =>
                fsteps
                ftactic => exact ⟨hbb0_le, hbb0_ge, hm⟩
            · rintro Jw bb ml ⟨hbb_le, hbb_ge, hml⟩ ih
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rw [show (128 : BitVec 64).toNat = 128 from rfl] at hc
                    have hbb_128 : 128 ≤ bb.toNat := hc
                    clear hc
                    have hav_128 : 128 ≤ maxBbAvail.toNat := Nat.le_trans hbb_128 hbb_le
                    refine wp_while_state1 (fun zi : BitVec 64 => zi)
                      (fun zi => 128 - zi.toNat)
                      (fun zi mz => zi.toNat ≤ 128 ∧
                        (bytes progPtr progBytes ⋆ region workBase maxBbAvail.toNat ⋆ R) mz)
                      ?_ ?_
                    · intro Jz hJz
                      sym =>
                        fsteps
                        ftactic => exact hml
                    · rintro Jz zi mz ⟨hzi_le, hmz⟩ ihz
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            obtain ⟨hzi_lt, hzi1⟩ := bv64_add1_of_lt128 hc
                            rw [hzi1]; c0_grind
                        · ftactic =>
                            obtain ⟨hzi_lt, hzi1⟩ := bv64_add1_of_lt128 hc
                            exact ⟨by rw [hzi1]; c0_grind,
                              by
                                rename_i bs hbs _ pk _ hpkLen hm'
                                have hr : (region workBase pk.length ⋆
                                    (bytes progPtr progBytes ⋆ R)) _ :=
                                  sep_mono (P := bytes workBase pk)
                                    (fun _ h => bytes_to_region h) (by fperm hm')
                                rw [hpkLen, hbs.1] at hr; fperm hr⟩
                        · ftactic =>
                            clear hc
                            have hm_split := retry_split_bb hbb_le hmax_64 hmz
                            refine wp_join0 (fun mj =>
                              (bytes progPtr progBytes ⋆
                                region workBase maxBbAvail.toNat ⋆ R) mj) ?_ ?_
                            · intro Js mj hmj
                              sym =>
                                fsteps
                                · ftactic => exact (hQ 0#64 mj).1 rfl hmj
                                · ftactic => c0_grind
                                · ftactic => exact ⟨le_refl _, fun _ => hav_128, hmj⟩
                                · ftactic =>
                                    rw [bv64_shr1_toNat maxBbAvail] at hc
                                    have hshl := bv64_shl1_toNat (x := bb)
                                      (by have := maxBbAvail.isLt; c0_grind)
                                    rw [hshl]; c0_grind
                                · ftactic =>
                                    rw [bv64_shr1_toNat maxBbAvail] at hc
                                    have hshl := bv64_shl1_toNat (x := bb)
                                      (by have := maxBbAvail.isLt; c0_grind)
                                    exact ⟨by rw [hshl]; omega, fun _ => by rw [hshl]; omega, hmj⟩
                            · intro Js hJs
                              refine wp_call_of_spec _ _ (hInit _ _ _ _
                                ⟨progBytes, vars, cwords, nodes, prog,
                                  region (workBase + bb) (maxBbAvail.toNat - bb.toNat) ⋆ R,
                                  rfl, hp, hprog_fit,
                                  by dsimp only [vals, Arg.val, Prod.fst, Prod.snd]; c0_grind,
                                  hm_split, init_branches ?_ ?_⟩)
                              · intro cfg hdr ab so aw ht lp m1 hcfg_wb hcfg_av hoom1 hinv1 hm1
                                sym =>
                                  fsteps
                                  ftactic =>
                                    refine wp_call_of_spec _ _ (hEval _ _ _ _
                                      ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr,
                                        ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩,
                                        ab, so, aw, ht, lp,
                                        region (workBase + bb) (maxBbAvail.toNat - bb.toNat) ⋆ R,
                                        hcfg_wb.symm, hoom1, hinv1, hm1,
                                        fun ret hdr' g' so' aw' ht' lp' m2
                                          hok' _ _ _ hret_t _ hm2 => ?_⟩)
                                    sym =>
                                      fsteps
                                      · ftactic =>
                                          obtain ⟨hoom', hinv'⟩ := hret_t ‹ret = true›
                                          exact (hQ bb m2).2
                                            (by intro h0; rw [h0, BitVec.toNat_zero] at hbb_128
                                                c0_grind)
                                            hbb_128 hbb_le cfg hdr' g' ab so' aw' ht' lp'
                                            hcfg_wb hcfg_av hoom' hinv' (by fperm hm2)
                                      · ftactic =>
                                          exact retry_collapse_blast_clean hok' hcfg_wb hcfg_av
                                            hbb_le hmax_64 (by fperm hm2)
                              · intro _
                                sym =>
                                  fsteps
                                  ftactic => exact hmz
                · ftactic =>
                    exact (hQ 0#64 ml).1 rfl hml
      · intro J hJ
        sym =>
          fsteps
          · ftactic =>
              rw [show (8388608 : BitVec 64).toNat = 8388608 from rfl] at *
              exact ⟨by c0_grind, fun _ => by c0_grind, rfl⟩
          · ftactic =>
              exact ⟨le_refl _, fun h => h, rfl⟩

end LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
