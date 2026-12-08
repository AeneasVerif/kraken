/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Vibesat.Sbva.Src
public import LeanQbe.T.Examples.Vibesat.Sbva.Spec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.ListSimp

/-!
# FrameCalc WP Proofs for SBVA 3-Hop VIG Helpers (`Vibesat.Sbva.ProofsVig`)

Verifies (`<= std3`, `0` sorry):
- `vibesat_sbva_vig3_build_wp`: `5`-array 2-hop VIG score table builder in `work_stk2`.
- `vibesat_sbva_vig3_eval_wp`: strictly read-only `4`-array 3-hop VIG score evaluator.
- `vibesat_sbva_scan_candidates_wp`: 3-hop VIG tie-breaking wrapper preserving
  `Kissat.Spec.Factor.factorScanCandidatesSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Vibesat.Sbva.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Vibesat.Sbva.Src
open LeanQbe.T.Examples.Vibesat.Sbva.Spec

/-! ## 1. Pure BitVec & Footprint Helpers -/

private theorem bv64_dv_mul_csz_ne_zero (d0 d1 csz : BitVec 32)
    (hlo : 2 ≤ csz.toNat) (hhi : csz.toNat ≤ 8) :
    (BitVec.setWidth 64 d0 + BitVec.setWidth 64 d1 + 1#64) * BitVec.setWidth 64 csz ≠ 0#64 := by
  have hdv : (BitVec.setWidth 64 d0 + BitVec.setWidth 64 d1 + 1#64).toNat =
      d0.toNat + d1.toNat + 1 := by c0_grind
  have hcsz : (BitVec.setWidth 64 csz).toNat = csz.toNat := by c0_grind
  intro h0; have hz := congrArg BitVec.toNat h0; have := d0.isLt; have := d1.isLt
  have hlt : (d0.toNat + d1.toNat + 1) * csz.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul_left (d0.toNat + d1.toNat + 1) hhi; omega
  rw [BitVec.toNat_mul, hdv, hcsz, Nat.mod_eq_of_lt hlt] at hz
  exact absurd hz (Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega)))

private theorem vig3_clamp_ok (wsz : BitVec 32) (lim : BitVec 64) (k : Nat)
    (h : (lim = BitVec.setWidth 64 wsz ∧ wsz.toNat < k) ∨ (lim.toNat = k ∧ k ≤ wsz.toNat)) :
    lim.toNat ≤ wsz.toNat ∧ lim.toNat ≤ k := by c0_grind

private abbrev Vig3BuildMem (hp : BitVec 64) (h : FullHdr)
    (wvec deg ar wstk w2 : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.repr deg ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_stk wstk ⋆
    array (t := i32) h.work_stk2 w2 ⋆ R

fc_unfold Vig3BuildMem

private abbrev Vig3EvalMem (hp : BitVec 64) (h : FullHdr)
    (wvec ar wstk w2 : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.arena ar ⋆
    array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.work_stk2 w2

fc_unfold Vig3EvalMem

private theorem vig3BuildMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs vs ⋆ R) m) :
    Vig3BuildMem hp h vs.watch_vec vs.repr vs.arena vs.watch_stk vs.work_stk2 R m := by
  unfold Vig3BuildMem
  simp only [sbvaVig3BuildArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm
  framecalc using hm

private theorem vig3BuildMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {w2' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : Vig3BuildMem hp h vs.watch_vec vs.repr vs.arena vs.watch_stk w2' R m) :
    (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs (vs.set .work_stk2 w2') ⋆ R) m := by
  unfold Vig3BuildMem at hm
  simp only [sbvaVig3BuildArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, ArrVals.set]
  framecalc using hm

private theorem vig3EvalMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h sbvaVig3EvalArrs vs ⋆ R) m) :
    (Vig3EvalMem hp h vs.watch_vec vs.arena vs.watch_stk vs.work_stk2 ⋆ R) m := by
  unfold Vig3EvalMem
  simp only [sbvaVig3EvalArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm
  framecalc using hm

/-! ## 2. `vibesat_sbva_vig3_hop1_lit`, `hop2_lit`, and `build` WP Proofs -/

private abbrev Vig3Inv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ w2 : List (BitVec 32), w2.length = vs.work_stk2.length ∧
    Vig3BuildMem hp h vs.watch_vec vs.repr vs.arena vs.watch_stk w2 R m

private theorem vig3Inv_of {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {w2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : Vig3BuildMem hp h vs.watch_vec vs.repr vs.arena vs.watch_stk w2 R m)
    (hw2 : w2.length = vs.work_stk2.length := by c0_grind) :
    Vig3Inv hp h vs R m :=
  ⟨w2, hw2, hm⟩

private c0_subexpr! hop1ClauseSub from vibesat_sbva_vig3_hop1_lit_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzF]

private c0_subexpr! hop2ClauseSub from vibesat_sbva_vig3_hop2_lit_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzF]

private theorem hop1_clause_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {v0 n1a w0 : BitVec 32} {w2a : List (BitVec 32)} {m1 : Mem 64}
    {Jwb : Cont [i32]}
    (hdeg_len : vs.repr.length = 2 * h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hw2_len : vs.work_stk2.length = 2 * h.max_vars.toNat)
    (_hmx_lt : h.max_vars.toNat < 2 * 268435456)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (_hac_lt : h.arena_cap.toNat < 2 * 268435456)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hm1 : Vig3BuildMem hp h vs.watch_vec vs.repr vs.arena vs.watch_stk w2a R m1)
    (hw2a : w2a.length = vs.work_stk2.length)
    (hJwb : ∀ (xs : Tup Val [i32]) (m2 : Mem 64), Vig3Inv hp h vs R m2 → Jwb xs m2) :
    wp Γ Q X (hop1ClauseSub v0 h.cur_vars h.arena h.repr h.work_stk2 h.arena_len n1a w0 (Jwb, ()))
      m1 := by
  unfold hop1ClauseSub
  sym =>
    fjoin! (fun _ m2 => Vig3Inv hp h vs R m2)
    · ftactic => exact vig3Inv_of (by framecalc)
    · fsteps_nogrp
      · fjoin! (fun _ m2 => Vig3Inv hp h vs R m2)
        · ftactic => exact vig3Inv_of (by framecalc) (by omega)
        · fsteps_nogrp
          · floop_inv
              (inv := fun (_n1c, _j, ()) m2 => Vig3Inv hp h vs R m2)
              (μ := fun (_n1c, j, ()) => 8 - j.toNat)
            · fsteps_nogrp
              · ftactic => exact ⟨w2a, hw2a, hm1⟩
            · fsteps_nogrp
              · fjoin! (fun (_n1d, ()) m3 => Vig3Inv hp h vs R m3)
                · fsteps_nogrp
                  · ftactic => c0_grind
                  · ftactic => exact vig3Inv_of (by framecalc) (by omega)
                · fsteps_nogrp
                  · ftactic => exact bv64_dv_mul_csz_ne_zero _ _ _ (by c0_grind) (by c0_grind)
                  · fjoin_same
                    · fjoin! (fun (_n1e, ()) m3 => Vig3Inv hp h vs R m3)
                      · fsteps_nogrp
                        fjoin_same
                        · fsteps_nogrp
                          · ftactic => exact vig3Inv_of (by framecalc)
                        · fsteps_nogrp
                      · fsteps_nogrp
                        · ftactic => exact vig3Inv_of (by framecalc)
                        · ftactic => exact vig3Inv_of (by framecalc)
                        · ftactic => exact vig3Inv_of (by framecalc)
                        · ftactic => exact vig3Inv_of (by framecalc)
                    · fsteps_nogrp
                  · ftactic => exact vig3Inv_of (by framecalc)
                  · ftactic => exact vig3Inv_of (by framecalc)
              · ftactic => exact vig3Inv_of (by framecalc)
          · ftactic => exact ⟨w2a, hw2a, hm1⟩
          · ftactic => exact ⟨w2a, hw2a, hm1⟩
          · ftactic => exact ⟨w2a, hw2a, hm1⟩
          · ftactic => exact ⟨w2a, hw2a, hm1⟩
      · ftactic => exact ⟨w2a, hw2a, hm1⟩

private theorem hop2_clause_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {v0 v1 w1 w0 : BitVec 32} {w2a : List (BitVec 32)} {m1 : Mem 64}
    {Jwb : Cont []}
    (hdeg_len : vs.repr.length = 2 * h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hw2_len : vs.work_stk2.length = 2 * h.max_vars.toNat)
    (_hmx_lt : h.max_vars.toNat < 2 * 268435456)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (_hac_lt : h.arena_cap.toNat < 2 * 268435456)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hm1 : Vig3BuildMem hp h vs.watch_vec vs.repr vs.arena vs.watch_stk w2a R m1)
    (hw2a : w2a.length = vs.work_stk2.length)
    (hJwb : ∀ (m2 : Mem 64), Vig3Inv hp h vs R m2 → Jwb () m2) :
    wp Γ Q X (hop2ClauseSub v0 v1 w1 h.cur_vars h.arena h.repr h.work_stk2 h.arena_len w0 (Jwb, ()))
      m1 := by
  unfold hop2ClauseSub
  sym =>
    fjoin0! (Vig3Inv hp h vs R)
    · ftactic => exact vig3Inv_of (by framecalc) (by omega)
    · fsteps_nogrp
      · fjoin0! (Vig3Inv hp h vs R)
        · ftactic => exact vig3Inv_of (by framecalc) (by omega)
        · fsteps_nogrp
          · floop_inv
              (inv := fun (_j, ()) m2 => Vig3Inv hp h vs R m2)
              (μ := fun (j, ()) => 8 - j.toNat)
            · fsteps_nogrp
              · ftactic => exact ⟨w2a, hw2a, hm1⟩
            · fsteps_nogrp
              · fjoin0! (Vig3Inv hp h vs R)
                · fsteps_nogrp
                  · ftactic => c0_grind
                  · ftactic => exact vig3Inv_of (by framecalc) (by omega)
                · fsteps_nogrp
                  · ftactic => exact bv64_dv_mul_csz_ne_zero _ _ _ (by c0_grind) (by c0_grind)
                  · fjoin_same
                    · fsteps_nogrp
                      · ftactic => exact vig3Inv_of (by framecalc)
                    · fsteps_nogrp
                  · ftactic => exact vig3Inv_of (by framecalc)
                  · ftactic => exact vig3Inv_of (by framecalc)
                  · ftactic => exact vig3Inv_of (by framecalc)
              · ftactic => exact vig3Inv_of (by framecalc)
          · ftactic => exact ⟨w2a, hw2a, hm1⟩
          · ftactic => exact ⟨w2a, hw2a, hm1⟩
          · ftactic => exact ⟨w2a, hw2a, hm1⟩
          · ftactic => exact ⟨w2a, hw2a, hm1⟩
      · ftactic => exact ⟨w2a, hw2a, hm1⟩

public theorem vibesat_sbva_vig3_hop1_lit_wp (Γ : Env) :
    ∀ a m Q X, sbvaVig3Hop1Spec a m Q X → Func.wp Γ vibesat_sbva_vig3_hop1_lit_body a m Q X := by
  rintro ⟨hp, sl, v0, n1_0, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm_raw, hQ⟩
  have hm := vig3BuildMem_of_arrSet hm_raw
  have hwvec_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hdeg_len : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hwstk_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hw2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hmx_lt : h.max_vars.toNat < 2 * dimacsBound := hb.max_vars_lt
  have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := hb.arena_len_le
  have hwl_le : h.wlen.toNat ≤ h.wcap.toNat := hb.wlen_le
  have hac_lt : h.arena_cap.toNat < 2 * dimacsBound := hb.arena_cap_lt
  have hwc_lt : h.wcap.toNat < 2 * dimacsBound := hb.wcap_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
  unfold dimacsBound at hmx_lt hac_lt hwc_lt
  have hret0 : Q (n1_0, ()) m :=
    hQ n1_0 vs.work_stk2 m rfl (vig3BuildMem_to_arrSet hm)
  clear hm_raw
  unfold Func.wp vibesat_sbva_vig3_hop1_lit_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => have hsl_lt : sl.toNat < 2 * h.cur_vars.toNat := by c0_grind
      fjoin_same (fun (lim, ()) =>
        lim.toNat ≤ (vs.watch_vec[2 * sl.toNat + 1]'(by omega)).toNat ∧ lim.toNat ≤ 16)
      · floop_inv
          (inv := fun (_n1a, wi, ()) m1 => wi.toNat ≤ lim.toNat ∧ Vig3Inv hp h vs R m1)
          (μ := fun (_n1a, wi, ()) => lim.toNat - wi.toNat)
        · fsteps_nogrp
          · ftactic => exact ⟨Nat.zero_le _, vs.work_stk2, rfl, hm⟩
        · fsteps_nogrp
          · fjoin! (fun _ m2 => Vig3Inv hp h vs R m2)
            · fsteps_nogrp
              · ftactic => c0_grind
              · ftactic => exact ⟨by c0_grind, vig3Inv_of (by framecalc)⟩
            · fsteps_nogrp
              · fjoin! (fun _ m2 => Vig3Inv hp h vs R m2)
                · ftactic => exact vig3Inv_of (by framecalc)
                · fsteps_nogrp
                  · fjoin! (fun _ m2 => Vig3Inv hp h vs R m2)
                    · fsteps_nogrp
                      fjoin_same
                      · fsteps_nogrp
                        · ftactic => exact vig3Inv_of (by framecalc)
                      · fsteps_nogrp
                    · fsteps_nogrp
                      · ftactic => exact vig3Inv_of (by framecalc)
                      · ftactic => exact vig3Inv_of (by framecalc)
                      · ftactic => exact vig3Inv_of (by framecalc)
                      · ftactic => exact vig3Inv_of (by framecalc)
                  · ftactic => exact vig3Inv_of (by framecalc)
                  · ftactic => exact vig3Inv_of (by framecalc)
              · ftactic =>
                  exact hop1_clause_wp (hp := hp) (R := R) hdeg_len har_len hw2_len hmx_lt
                    hal_le hac_lt hcv_le (by framecalc) (by c0_grind) (by assumption)
          · ftactic =>
              refine hQ _ _ _ ?_ (vig3BuildMem_to_arrSet (hp := hp) (R := R) (by framecalc))
              c0_grind
      · fsteps_nogrp
        · ftactic => refine vig3_clamp_ok _ _ _ ?_; c0_grind
        · ftactic => refine vig3_clamp_ok _ _ _ ?_; c0_grind

public theorem vibesat_sbva_vig3_hop2_lit_wp (Γ : Env) :
    ∀ a m Q X, sbvaVig3Hop2Spec a m Q X → Func.wp Γ vibesat_sbva_vig3_hop2_lit_body a m Q X := by
  rintro ⟨hp, l1, v0, v1, w1, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm_raw, hQ⟩
  have hm := vig3BuildMem_of_arrSet hm_raw
  have hwvec_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hdeg_len : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hwstk_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hw2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hmx_lt : h.max_vars.toNat < 2 * dimacsBound := hb.max_vars_lt
  have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := hb.arena_len_le
  have hwl_le : h.wlen.toNat ≤ h.wcap.toNat := hb.wlen_le
  have hac_lt : h.arena_cap.toNat < 2 * dimacsBound := hb.arena_cap_lt
  have hwc_lt : h.wcap.toNat < 2 * dimacsBound := hb.wcap_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
  unfold dimacsBound at hmx_lt hac_lt hwc_lt
  have hret0 : Q () m := hQ vs.work_stk2 m rfl (vig3BuildMem_to_arrSet hm)
  clear hm_raw
  unfold Func.wp vibesat_sbva_vig3_hop2_lit_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => have hl1_lt : l1.toNat < 2 * h.cur_vars.toNat := by c0_grind
      fjoin_same (fun (lim, ()) =>
        lim.toNat ≤ (vs.watch_vec[2 * l1.toNat + 1]'(by omega)).toNat ∧ lim.toNat ≤ 8)
      · floop_inv
          (inv := fun (wi, ()) m1 => wi.toNat ≤ lim.toNat ∧ Vig3Inv hp h vs R m1)
          (μ := fun (wi, ()) => lim.toNat - wi.toNat)
        · fsteps_nogrp
          · ftactic => exact ⟨Nat.zero_le _, vs.work_stk2, rfl, hm⟩
        · fsteps_nogrp
          · fjoin0! (Vig3Inv hp h vs R)
            · fsteps_nogrp
              · ftactic => c0_grind
              · ftactic => exact ⟨by c0_grind, vig3Inv_of (by framecalc)⟩
            · fsteps_nogrp
              · fjoin0! (Vig3Inv hp h vs R)
                · ftactic => exact vig3Inv_of (by framecalc)
                · fsteps_nogrp
                  · fjoin_same
                    · fsteps_nogrp
                      · ftactic => exact vig3Inv_of (by framecalc)
                    · fsteps_nogrp
                  · ftactic => exact vig3Inv_of (by framecalc)
                  · ftactic => exact vig3Inv_of (by framecalc)
                  · ftactic => exact vig3Inv_of (by framecalc)
              · ftactic =>
                  exact hop2_clause_wp (hp := hp) (R := R) hdeg_len har_len hw2_len hmx_lt
                    hal_le hac_lt hcv_le (by framecalc) (by c0_grind) (by assumption)
          · ftactic =>
              refine hQ _ _ ?_ (vig3BuildMem_to_arrSet (hp := hp) (R := R) (by framecalc))
              c0_grind
      · fsteps_nogrp
        · ftactic => refine vig3_clamp_ok _ _ _ ?_; c0_grind
        · ftactic => refine vig3_clamp_ok _ _ _ ?_; c0_grind

public theorem vibesat_sbva_vig3_build_wp (Γ : Env)
    (hHop1 : Γ.Has "vibesat_sbva_vig3_hop1_lit" sbvaVig3Hop1Spec)
    (hHop2 : Γ.Has "vibesat_sbva_vig3_hop2_lit" sbvaVig3Hop2Spec) :
    ∀ a m Q X, sbvaVig3BuildSpec a m Q X → Func.wp Γ vibesat_sbva_vig3_build_body a m Q X := by
  rintro ⟨hp, f0, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm_raw, hQ⟩
  have hm := vig3BuildMem_of_arrSet hm_raw
  have hw2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hmx_lt : h.max_vars.toNat < 2 * dimacsBound := hb.max_vars_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
  unfold dimacsBound at hmx_lt
  have hret0 : Q (0#32, ()) m := hQ 0#32 vs.work_stk2 m rfl (vig3BuildMem_to_arrSet hm)
  clear hm_raw
  have hlen_w2 : ∀ {w2 : List (BitVec 32)}, w2.length = vs.work_stk2.length →
      ArrLensOk h sbvaVig3BuildArrs (vs.set .work_stk2 w2) :=
    fun hw2 => arrLensOk_set hlen .work_stk2 _ (hw2.trans hw2_len)
  have call_hop1 : ∀ {sl v0 n1 : BitVec 32} {w2 : List (BitVec 32)} {mc : Mem 64}
      {args : Tup (Arg Val) [i64, i32, i32, i32]}
      {k : Tup Val [i32] → Expr Val Cont [i32]},
      vals args = (hp, sl, v0, n1, ()) →
      w2.length = vs.work_stk2.length →
      Vig3BuildMem hp h vs.watch_vec vs.repr vs.arena vs.watch_stk w2 R mc →
      (∀ n1' w2' mc', w2'.length = vs.work_stk2.length →
        Vig3BuildMem hp h vs.watch_vec vs.repr vs.arena vs.watch_stk w2' R mc' →
        wp Γ Q X (k (n1', ())) mc') →
      wp Γ Q X (Expr.call "vibesat_sbva_vig3_hop1_lit" args k) mc := by
    intro sl v0 n1 w2 mc args k ha hw2 hmc hk
    refine wp_call_of_spec _ _ (ha ▸ hHop1 _ mc _ X
      ⟨h, vs.set .work_stk2 w2, R, hb, hlen_w2 hw2, vig3BuildMem_to_arrSet hmc, ?_⟩)
    intro n1' w2' mc' hw2' hmc'
    have hsi : (vs.set .work_stk2 w2).set .work_stk2 w2' = vs.set .work_stk2 w2' := by
      cases vs; rfl
    rw [hsi] at hmc'
    exact hk n1' w2' mc' (hw2'.trans hw2) (vig3BuildMem_of_arrSet hmc')
  have call_hop2 : ∀ {l1 v0 v1 w1 : BitVec 32} {w2 : List (BitVec 32)} {mc : Mem 64}
      {args : Tup (Arg Val) [i64, i32, i32, i32, i32]}
      {k : Tup Val [] → Expr Val Cont [i32]},
      vals args = (hp, l1, v0, v1, w1, ()) →
      w2.length = vs.work_stk2.length →
      Vig3BuildMem hp h vs.watch_vec vs.repr vs.arena vs.watch_stk w2 R mc →
      (∀ w2' mc', w2'.length = vs.work_stk2.length →
        Vig3BuildMem hp h vs.watch_vec vs.repr vs.arena vs.watch_stk w2' R mc' →
        wp Γ Q X (k ()) mc') →
      wp Γ Q X (Expr.call "vibesat_sbva_vig3_hop2_lit" args k) mc := by
    intro l1 v0 v1 w1 w2 mc args k ha hw2 hmc hk
    refine wp_call_of_spec _ _ (ha ▸ hHop2 _ mc _ X
      ⟨h, vs.set .work_stk2 w2, R, hb, hlen_w2 hw2, vig3BuildMem_to_arrSet hmc, ?_⟩)
    intro w2' mc' hw2' hmc'
    have hsi : (vs.set .work_stk2 w2).set .work_stk2 w2' = vs.set .work_stk2 w2' := by
      cases vs; rfl
    rw [hsi] at hmc'
    exact hk w2' mc' (hw2'.trans hw2) (vig3BuildMem_of_arrSet hmc')
  unfold Func.wp vibesat_sbva_vig3_build_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret0
    · ftactic => exact hret0
    · floop_inv
        (inv := fun (vi, ()) m1 => vi.toNat ≤ h.cur_vars.toNat ∧ Vig3Inv hp h vs R m1)
        (μ := fun (vi, ()) => h.cur_vars.toNat - vi.toNat)
      · fsteps_nogrp
        · ftactic => exact ⟨Nat.zero_le _, vs.work_stk2, rfl, hm⟩
      · fsteps_nogrp
        · ftactic => c0_grind
        · ftactic => exact ⟨by c0_grind, vig3Inv_of (by framecalc)⟩
        · ftactic =>
            refine call_hop1 rfl ‹_ = vs.work_stk2.length› ‹Vig3BuildMem _ _ _ _ _ _ _ _ _›
              fun _ _ _ hw2_1 hm2 => ?_
            sym =>
              fsteps_nogrp
              ftactic =>
                refine call_hop1 rfl hw2_1 hm2 fun _ w2_2 m3 hw2_2 hm3 => ?_
                sym =>
                  fjoin_same (fun (n1c, ()) => n1c.toNat ≤ 16)
                  · fjoin_same (fun (n1d, ()) => n1d.toNat ≤ h.cur_vars.toNat)
                    · floop_inv
                        (inv := fun (hi, ()) m4 =>
                          hi.toNat ≤ n1d.toNat ∧ Vig3Inv hp h vs R m4)
                        (μ := fun (hi, ()) => n1d.toNat - hi.toNat)
                      · fsteps_nogrp
                        · ftactic => exact ⟨Nat.zero_le _, w2_2, hw2_2, hm3⟩
                      · fsteps_nogrp
                        · fjoin0! (Vig3Inv hp h vs R)
                          · fsteps_nogrp
                            · ftactic => c0_grind
                            · ftactic => exact ⟨by c0_grind, vig3Inv_of (by framecalc)⟩
                          · fsteps_nogrp
                            · fjoin0! (Vig3Inv hp h vs R)
                              · ftactic => exact vig3Inv_of (by framecalc)
                              · fsteps_nogrp
                                · ftactic =>
                                    refine call_hop2 rfl ‹_ = vs.work_stk2.length›
                                      ‹Vig3BuildMem _ _ _ _ _ _ _ _ _› fun _ _ hw2_4 hm5 => ?_
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine call_hop2 rfl hw2_4 hm5 fun w2_5 m6 hw2_5 hm6 =>
                                          ‹∀ m', Vig3Inv hp h vs R m' → _› m6 ⟨w2_5, hw2_5, hm6⟩
                                · ftactic => exact vig3Inv_of (by framecalc)
                            · ftactic => exact vig3Inv_of (by framecalc)
                        · ftactic =>
                            refine hQ n1d _ _ ?_
                              (vig3BuildMem_to_arrSet (hp := hp) (R := R) (by framecalc))
                            c0_grind
                    · fsteps_nogrp
                      · ftactic => c0_grind
                      · ftactic => c0_grind
                  · fsteps_nogrp
                    · ftactic => c0_grind
                    · ftactic => c0_grind

/-! ## 3. `vibesat_sbva_vig3_eval` WP Proof -/

public theorem vibesat_sbva_vig3_eval_wp (Γ : Env) :
    ∀ a m Q X, sbvaVig3EvalSpec a m Q X → Func.wp Γ vibesat_sbva_vig3_eval_body a m Q X := by
  rintro ⟨hp, cand, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm_raw, hQ⟩
  have hm := vig3EvalMem_of_arrSet hm_raw; clear hm_raw
  have hwvec_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hwstk_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hw2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hmx_lt : h.max_vars.toNat < 2 * dimacsBound := hb.max_vars_lt
  have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := hb.arena_len_le
  have hwl_le : h.wlen.toNat ≤ h.wcap.toNat := hb.wlen_le
  have hac_lt : h.arena_cap.toNat < 2 * dimacsBound := hb.arena_cap_lt
  have hwc_lt : h.wcap.toNat < 2 * dimacsBound := hb.wcap_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
  unfold dimacsBound at hmx_lt hac_lt hwc_lt
  fbox_ctx (keep := [hQ])
  unfold Func.wp vibesat_sbva_vig3_eval_body
  sym =>
    fsteps_nogrp
    ftactic => have hcand_lt : cand.toNat < 2 * h.cur_vars.toNat := by c0_grind
    fjoin_same
    · fsteps_nogrp
      fjoin_same
      · fsteps_nogrp
      · fsteps_nogrp
        fjoin_same (fun (lim, ()) =>
          lim.toNat ≤ (vs.watch_vec[2 * cand.toNat + 1]'(by omega)).toNat ∧ lim.toNat ≤ 16)
        · floop_inv
            (inv := fun (_acc, wi, ()) => wi.toNat ≤ lim.toNat)
            (μ := fun (_acc, wi, ()) => lim.toNat - wi.toNat)
          · fsteps_nogrp
            · ftactic => exact Nat.zero_le _
          · fsteps_nogrp
            fjoin_same
            · fsteps_nogrp
              · ftactic => c0_grind
              · ftactic => c0_grind
            · fsteps_nogrp
              · fjoin_same
                fsteps_nogrp
                fjoin_same
                fsteps_nogrp
              · fjoin_same
                fsteps_nogrp
                fjoin_same
                fsteps_nogrp
                floop_inv
                  (inv := fun (_acc2, _j, ()) => True)
                  (μ := fun (_acc2, j, ()) => 8 - j.toNat)
                · fsteps_nogrp
                  · ftactic => trivial
                · fsteps_nogrp
                  fjoin_same
                  · fsteps_nogrp
                    · ftactic => c0_grind
                    · ftactic => trivial
                  · fsteps_nogrp
                    fjoin_same
                    fsteps_nogrp
        · fsteps_nogrp
          · ftactic => refine vig3_clamp_ok _ _ _ ?_; c0_grind
          · ftactic => refine vig3_clamp_ok _ _ _ ?_; c0_grind
    · fsteps_nogrp

/-! ## 4. `vibesat_sbva_scan_candidates` WP Proof -/

private abbrev ScanTieArrs : List ArrayFieldTag :=
  [.repr, .wsort, .work_stk1, .scratch_buf]

private abbrev ScanTieMem (hp : BitVec 64) (h : FullHdr)
    (deg cnt cntd scr : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.repr deg ⋆ array (t := i32) h.wsort cnt ⋆
    array (t := i32) h.work_stk1 cntd ⋆ array (t := i32) h.scratch_buf scr

fc_unfold ScanTieMem

private theorem scanTie_carve {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorScanArrs vs ⋆ R) m) :
    (ScanTieMem hp h vs.repr vs.wsort vs.work_stk1 vs.scratch_buf ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ ScanTieArrs)) vs ⋆ R)) m := by
  fcarve for ScanTieArrs at hm
  simp only [ScanTieMem, ScanTieArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm ⊢
  framecalc using hm

private theorem arrVals_scan_projs (v : ArrVals) (ar ws wk1 wk2 : List (BitVec 32)) :
    let v' := (((v.set .arena ar).set .wsort ws).set .work_stk1 wk1).set .work_stk2 wk2
    v'.repr = v.repr ∧ v'.wsort = ws ∧ v'.work_stk1 = wk1 ∧ v'.scratch_buf = v.scratch_buf := by
  cases v; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem arrVals_set_w2_projs (v : ArrVals) (wk2 : List (BitVec 32)) :
    (v.set .work_stk2 wk2).repr = v.repr ∧ (v.set .work_stk2 wk2).wsort = v.wsort ∧
    (v.set .work_stk2 wk2).work_stk1 = v.work_stk1 ∧
    (v.set .work_stk2 wk2).scratch_buf = v.scratch_buf := by
  cases v; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem scanTie_merge {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {deg cnt' cntd' scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ScanTieMem hp h deg cnt' cntd' scr ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ ScanTieArrs)) vs ⋆ R)) m)
    (hd : deg = vs.repr) (hs : scr = vs.scratch_buf) :
    (Eq (h.At hp) ⋆ ArrSet h factorScanArrs
      ((vs.set .wsort cnt').set .work_stk1 cntd') ⋆ R) m := by
  subst hd hs
  fcarve for ScanTieArrs
  have hrem : ArrSet h (factorScanArrs.filter (· ∉ ScanTieArrs))
      ((vs.set .wsort cnt').set .work_stk1 cntd') =
      ArrSet h (factorScanArrs.filter (· ∉ ScanTieArrs)) vs := by arr_congr
  rw [hrem]
  simp only [ScanTieMem, ScanTieArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp,
    ArrVals.set] at hm ⊢
  framecalc using hm

private theorem scanTie_uncarve {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {deg cnt cntd scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ScanTieMem hp h deg cnt cntd scr ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ ScanTieArrs)) vs ⋆ R)) m)
    (hd : deg = vs.repr) (hc : cnt = vs.wsort)
    (hcd : cntd = vs.work_stk1) (hs : scr = vs.scratch_buf) :
    (Eq (h.At hp) ⋆ ArrSet h factorScanArrs vs ⋆ R) m := by
  subst hc hcd
  have h0 := scanTie_merge hm hd hs
  rwa [show (vs.set .wsort vs.wsort).set .work_stk1 vs.work_stk1 = vs by cases vs; rfl] at h0

public theorem vibesat_sbva_scan_candidates_wp (Γ : Env)
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hBuild : Γ.Has "vibesat_sbva_vig3_build" sbvaVig3BuildSpec)
    (hEval : Γ.Has "vibesat_sbva_vig3_eval" sbvaVig3EvalSpec) :
    ∀ a m Q X, factorScanCandidatesSpec a m Q X →
      Func.wp Γ vibesat_sbva_scan_candidates_body a m Q X := by
  rintro ⟨hp, row_off, cur_qn, init_lits, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, R, hb, hlen, har_inv, hfw, hcl0, hdm, hlm_ok, hrow_le, hrow_ok, hm, hQ⟩
  unfold Func.wp vibesat_sbva_scan_candidates_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _
        (hScan (hp, row_off, cur_qn, init_lits, ()) m _ X
          ⟨F_cur, h, vs, R, hb, hlen, har_inv, hfw, hcl0, hdm, hlm_ok, hrow_le, hrow_ok, hm, ?_⟩)
      intro ncntd ar1 ws1 ws1_1 ws2_1 ant1 m1 h1 vs1 hlen1 har_rel hnc_le hws1_ok hm1
      have hcfg1 : h.CfgEq h1 := by cases h; rfl
      have hb1 : FactorHdrBounds h1 := ⟨{ hb.toDenseHdrBounds with }, hb.scratch_cap_lt⟩
      have hret_m1 : Q (ncntd, ()) m1 :=
        hQ ncntd ar1 ws1 ws1_1 ws2_1 ant1 m1 hlen1 har_rel hnc_le hws1_ok hm1
      obtain ⟨hrp1, hws1_p, hwk1_p, hsc1⟩ := arrVals_scan_projs vs ar1 ws1 ws1_1 ws2_1
      have hdeg1_len : vs.repr.length = 2 * h1.max_vars.toNat := hrp1 ▸ hlen1 .repr (by decide)
      have hcnt1_len : ws1.length = 2 * h1.max_vars.toNat := hws1_p ▸ hlen1 .wsort (by decide)
      have hcntd1_len : ws1_1.length = 2 * h1.max_vars.toNat :=
        hwk1_p ▸ hlen1 .work_stk1 (by decide)
      have hscr1_len : vs.scratch_buf.length = h1.scratch_cap.toNat :=
        hsc1 ▸ hlen1 .scratch_buf (by decide)
      have hcv_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat := hb1.cur_vars_le
      have hnc_le1 : ncntd.toNat ≤ 2 * h1.max_vars.toNat := hnc_le
      have hmx_lt : h1.max_vars.toNat < 2 * dimacsBound := hb1.max_vars_lt
      unfold dimacsBound at hmx_lt
      have hws1_lt : ∀ i < ncntd.toNat,
          (ws1_1[i]?.getD 0#32).toNat ≤ init_lits.toNat ∧
          (ws1_1[i]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat := by
        intro i hi; simpa [h1, FullHdr.set_ant_sz] using hws1_ok i hi
      have hm1_tie := scanTie_carve hm1
      rw [hrp1, hws1_p, hwk1_p, hsc1] at hm1_tie
      clear hm1
    fsteps_nogrp
    · ftactic => exact hret_m1
    · ftactic => exact hret_m1
    · ftactic => exact hret_m1
    · ftactic => have hscr_pos : 0 < vs.scratch_buf.length := by c0_grind
      floop_inv
        (inv := fun (_best_c, _ties, ci, ()) => ci.toNat ≤ ncntd.toNat)
        (μ := fun (_best_c, _ties, ci, ()) => ncntd.toNat - ci.toNat)
      · fsteps_nogrp
        · ftactic => exact Nat.zero_le _
      · fsteps_nogrp
        · ftactic =>
            have hci_lt : ci.toNat < ncntd.toNat := by c0_grind
            have hcl_lt : (ws1_1[ci.toNat]'(by omega)).toNat < 2 * h1.cur_vars.toNat := by
              have := (hws1_lt ci.toNat hci_lt).2; flist at this; exact this
          fsteps_nogrp
          fjoin_same
          · fsteps_nogrp
            · ftactic => c0_grind
            · ftactic => c0_grind
          · fsteps_nogrp
            fjoin_same
            fsteps_nogrp
        · ftactic => exact hret_m1
        · ftactic => exact hret_m1
        · ftactic => exact hret_m1
        · ftactic =>
            have hm1_u :=
              scanTie_uncarve hm1_tie hrp1.symm hws1_p.symm hwk1_p.symm hsc1.symm
            clear hm1_tie
          fcall! hBuild using hm1_u
          ftactic =>
            clear hm1_u
            have hret_m2 : ∀ {w2' : List (BitVec 32)} {m' : Mem 64},
                (Eq (h1.At hp) ⋆ ArrSet h1 factorScanArrs (vs1.set .work_stk2 w2') ⋆ R) m' →
                w2'.length = vs1.work_stk2.length → Q (ncntd, ()) m' := by
              intro w2' m' hm' hw2'
              have hvs_eq : vs1.set .work_stk2 w2' =
                  (((vs.set .arena ar1).set .wsort ws1).set .work_stk1 ws1_1).set
                    .work_stk2 w2' := by cases vs; rfl
              have hlen2 : ArrLensOk h1 factorScanArrs (vs1.set .work_stk2 w2') :=
                arrLensOk_set hlen1 .work_stk2 w2' (hw2'.trans (hlen1 .work_stk2 (by decide)))
              exact hQ ncntd ar1 ws1 ws1_1 w2' ant1 m'
                (hvs_eq ▸ hlen2) har_rel hnc_le hws1_ok (hvs_eq ▸ hm')
            obtain ⟨w2_2, hw2_2, hm2_raw⟩ : ∃ w2_2, w2_2.length = vs1.work_stk2.length ∧
                (Eq (h1.At hp) ⋆ ArrSet h1 factorScanArrs (vs1.set .work_stk2 w2_2) ⋆ R) _ :=
              ⟨_, ‹_ = vs1.work_stk2.length›,
               sep_cast ‹(Eq (h1.toBytes.At hp) ⋆
                 (ArrSet h1 factorScanArrs (vs1.set .work_stk2 _) ⋆ R)) _› (by ac_rfl)⟩
            clear
              ‹(Eq (h1.toBytes.At hp) ⋆ (ArrSet h1 factorScanArrs (vs1.set .work_stk2 _) ⋆ R)) _›
            have hlen2 : ArrLensOk h1 factorScanArrs (vs1.set .work_stk2 w2_2) :=
              arrLensOk_set hlen1 .work_stk2 w2_2 (hw2_2.trans (hlen1 .work_stk2 (by decide)))
            have hret2 : Q (ncntd, ()) _ := hret_m2 hm2_raw hw2_2
            obtain ⟨hrp2, hws2_p, hwk2_p, hsc2⟩ := arrVals_set_w2_projs vs1 w2_2
            have hm2_tie := scanTie_carve hm2_raw
            rw [hrp2, hrp1, hws2_p, hws1_p, hwk2_p, hwk1_p, hsc2, hsc1] at hm2_tie
            clear hm2_raw
          floop_inv
            (inv := fun (ci2, bl, _bv, _bd, ()) => ci2.toNat ≤ ncntd.toNat ∧
              (bl = 0xFFFFFFFF#32 ∨
                (bl.toNat ≤ init_lits.toNat ∧ bl.toNat < 2 * h1.cur_vars.toNat)))
            (μ := fun (ci2, _bl, _bv, _bd, ()) => ncntd.toNat - ci2.toNat)
          · fsteps_nogrp
            · ftactic => exact ⟨Nat.zero_le _, Or.inl rfl⟩
          · fsteps_nogrp
            · ftactic =>
                have hci2_lt : ci2.toNat < ncntd.toNat := by c0_grind
                have hcl2_ok : (ws1_1[ci2.toNat]'(by omega)).toNat ≤ init_lits.toNat ∧
                    (ws1_1[ci2.toNat]'(by omega)).toNat < 2 * h1.cur_vars.toNat := by
                  have h2 := hws1_lt ci2.toNat hci2_lt; flist at h2; exact h2
              fsteps_nogrp
              fjoin_same (fun (bl', _bv', _bd', ()) =>
                bl' = 0xFFFFFFFF#32 ∨
                  (bl'.toNat ≤ init_lits.toNat ∧ bl'.toNat < 2 * h1.cur_vars.toNat))
              · fsteps_nogrp
                · ftactic => c0_grind
                · ftactic => exact ⟨by c0_grind, by assumption⟩
              · fsteps_nogrp
                · ftactic =>
                    have hm2_u := scanTie_uncarve hm2_tie
                      (hrp2.trans hrp1).symm (hws2_p.trans hws1_p).symm
                      (hwk2_p.trans hwk1_p).symm (hsc2.trans hsc1).symm
                  fcall! hEval using hm2_u
                  ftactic => clear hm2_u
                  fsteps_nogrp
                  fjoin_same (fun (bl'', _bv'', _bd'', ()) =>
                    bl'' = 0xFFFFFFFF#32 ∨
                      (bl''.toNat ≤ init_lits.toNat ∧ bl''.toNat < 2 * h1.cur_vars.toNat))
                  · ftactic => assumption
                  · fsteps_nogrp
                    · ftactic => exact Or.inr ⟨‹_›, ‹_›⟩
                    · ftactic => exact Or.inr ⟨‹_›, ‹_›⟩
                    · ftactic => exact Or.inr ⟨‹_›, ‹_›⟩
                    · ftactic => assumption
                    · ftactic => assumption
                · ftactic => assumption
            · ftactic => exact hret2
            · ftactic =>
                have hbl_valid : bl.toNat ≤ init_lits.toNat ∧ bl.toNat < 2 * h1.cur_vars.toNat := by
                  rcases ‹bl = _ ∨ _› with rfl | hok
                  · exact absurd rfl ‹¬_›
                  · exact hok
              floop_inv
                (inv := fun (ci3, ()) m3 => ci3.toNat ≤ ncntd.toNat ∧
                  ∃ cnt3 : List (BitVec 32), cnt3.length = ws1.length ∧
                    (ScanTieMem hp h1 vs.repr cnt3 ws1_1 vs.scratch_buf ⋆
                      (ArrSet h1 (factorScanArrs.filter (· ∉ ScanTieArrs))
                        (vs1.set .work_stk2 w2_2) ⋆ R)) m3)
                (μ := fun (ci3, ()) => ncntd.toNat - ci3.toNat)
              · fsteps_nogrp
                · ftactic => exact ⟨Nat.zero_le _, ws1, rfl, hm2_tie⟩
              · fsteps_nogrp
                · ftactic =>
                    have hci3_lt : ci3.toNat < ncntd.toNat := by c0_grind
                    have hcl3_lt : (ws1_1[ci3.toNat]'(by omega)).toNat < 2 * h1.cur_vars.toNat := by
                      have := (hws1_lt ci3.toNat hci3_lt).2; flist at this; exact this
                  fsteps_nogrp
                  · ftactic => c0_grind
                  · ftactic => refine ⟨by c0_grind, _, ?_, by framecalc⟩; c0_grind
                · ftactic =>
                    have hnc_gt1 : 1 < ncntd.toNat := by c0_grind
                  fsteps_nogrp
                  · ftactic =>
                      refine (fun {ws' ws1' mf}
                          (hmf : (ScanTieMem hp h1 vs.repr ws' ws1' vs.scratch_buf ⋆
                            (ArrSet h1 (factorScanArrs.filter (· ∉ ScanTieArrs))
                              (vs1.set .work_stk2 w2_2) ⋆ R)) mf)
                          (hw1 : ws'.length = ws1.length)
                          (hwk1 : ws1' = ws1_1.set 0 bl) =>
                          hQ 1#32 ar1 ws' ws1' w2_2 ant1 mf ?_ har_rel (by c0_grind) ?_ ?_)
                        (by framecalc) (by c0_grind) (by assumption)
                      · have hvs_fin :
                            ((vs1.set .work_stk2 w2_2).set .wsort ws').set .work_stk1 ws1' =
                            (((vs.set .arena ar1).set .wsort ws').set .work_stk1 ws1').set
                              .work_stk2 w2_2 := by cases vs; rfl
                        have hl_ws := arrLensOk_set
                          (arrLensOk_set hlen2 .wsort ws' (hw1.trans hcnt1_len))
                          .work_stk1 ws1' (hwk1 ▸ (List.length_set ..).trans hcntd1_len)
                        exact hvs_fin ▸ hl_ws
                      · subst hwk1; intro i hi
                        have hi0 : i = 0 := by c0_grind
                        subst hi0; flist; exact ⟨‹_›, ‹_›⟩
                      · have hvs_fin :
                            ((vs1.set .work_stk2 w2_2).set .wsort ws').set .work_stk1 ws1' =
                            (((vs.set .arena ar1).set .wsort ws').set .work_stk1 ws1').set
                              .work_stk2 w2_2 := by cases vs; rfl
                        exact hvs_fin ▸ scanTie_merge hmf
                          (hrp2.trans hrp1).symm (hsc2.trans hsc1).symm

end LeanQbe.T.Examples.Vibesat.Sbva.Proofs
