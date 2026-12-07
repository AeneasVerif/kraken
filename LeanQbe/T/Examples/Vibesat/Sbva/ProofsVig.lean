/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Vibesat.Sbva.Src
public import LeanQbe.T.Examples.Vibesat.Sbva.Spec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.ControlComb
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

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

namespace LeanQbe.T.Examples.Vibesat.Sbva.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Vibesat.Sbva.Src
open LeanQbe.T.Examples.Vibesat.Sbva.Spec

/-! ## 1. Pure BitVec & `StateLens` Framing Helpers -/

private theorem bv64_dv_mul_csz_ne_zero (d0 d1 csz : BitVec 32)
    (hlo : 2 ≤ csz.toNat) (hhi : csz.toNat ≤ 8) :
    (BitVec.setWidth 64 d0 + BitVec.setWidth 64 d1 + 1#64) * BitVec.setWidth 64 csz ≠ 0#64 := by
  intro h0
  have hd0 := d0.isLt; have hd1 := d1.isLt
  have hdv : (BitVec.setWidth 64 d0 + BitVec.setWidth 64 d1 + 1#64).toNat =
      d0.toNat + d1.toNat + 1 := by c0_grind
  have hcsz : (BitVec.setWidth 64 csz).toNat = csz.toNat := by c0_grind
  have hmul : ((BitVec.setWidth 64 d0 + BitVec.setWidth 64 d1 + 1#64) *
      BitVec.setWidth 64 csz).toNat = (d0.toNat + d1.toNat + 1) * csz.toNat := by
    rw [BitVec.toNat_mul, hdv, hcsz, Nat.mod_eq_of_lt]
    have := Nat.mul_le_mul (by omega : d0.toNat + d1.toNat + 1 ≤ 2 ^ 32 + 2 ^ 32) hhi; omega
  have hz := congrArg BitVec.toNat h0
  rw [hmul] at hz
  have : 0 < (d0.toNat + d1.toNat + 1) * csz.toNat := Nat.mul_pos (by omega) (by omega)
  simp only [BitVec.toNat_ofNat] at hz; omega

private c0_state_lens! Vig3BuildWs (h : FullHdr) where
  [wvec : u32 at h.watch_vec, deg : u32 at h.repr, ar : u32 at h.arena,
   wstk : u32 at h.watch_stk, w2 : u32 at h.work_stk2]

private abbrev vig3BuildWsOf (wvec deg ar wstk w2 : List (BitVec 32)) : Vig3BuildWs :=
  ⟨fun | .wvec => wvec | .deg => deg | .ar => ar | .wstk => wstk | .w2 => w2⟩

private abbrev Vig3BuildMem (hp : BitVec 64) (h : FullHdr)
    (wvec deg ar wstk w2 : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Vig3BuildWs.At h (vig3BuildWsOf wvec deg ar wstk w2) ⋆ (Eq (h.At hp) ⋆ R)

fc_unfold Vig3BuildMem

private theorem vig3BuildWs_at_eq (h : FullHdr) (vs : ArrVals) :
    Vig3BuildWs.At h (vig3BuildWsOf vs.watch_vec vs.repr vs.arena vs.watch_stk vs.work_stk2) =
      ArrSet h sbvaVig3BuildArrs vs := by
  simp [Vig3BuildWs.At, Ws.At, Vig3BuildWs.lens, SetLens.toStateLens, Vig3BuildWs.Tag.all,
    Ws.sepL, Vig3BuildWs.pred, Vig3BuildWs.get,
    sbvaVig3BuildArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp]

private abbrev Vig3EvalMem (hp : BitVec 64) (h : FullHdr)
    (wvec ar wstk w2 : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆ array (t := i32) h.arena ar ⋆
    array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.work_stk2 w2

fc_unfold Vig3EvalMem

private theorem vig3BuildMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs vs ⋆ R) m) :
    Vig3BuildMem hp h vs.watch_vec vs.repr vs.arena vs.watch_stk vs.work_stk2 R m := by
  unfold Vig3BuildMem; rw [vig3BuildWs_at_eq]; exact sep_cast hm (by ac_rfl)

private theorem vig3BuildMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {w2' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : Vig3BuildMem hp h vs.watch_vec vs.repr vs.arena vs.watch_stk w2' R m) :
    (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs (vs.set .work_stk2 w2') ⋆ R) m := by
  have heq : Vig3BuildWs.At h (vig3BuildWsOf vs.watch_vec vs.repr vs.arena vs.watch_stk w2') =
      ArrSet h sbvaVig3BuildArrs (vs.set .work_stk2 w2') := by
    simpa [ArrVals.set] using vig3BuildWs_at_eq h (vs.set .work_stk2 w2')
  unfold Vig3BuildMem at hm; rw [heq] at hm; exact sep_cast hm (by ac_rfl)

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

private theorem vig3Inv_of_ws_at {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {s : Vig3BuildWs} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Vig3BuildWs.At h s ⋆ (Eq (h.At hp) ⋆ R)) m)
    (hlen : (s.fn .w2).length = vs.work_stk2.length := by
      simp [Vig3BuildWs.lens, Vig3BuildWs.set]; omega)
    (h1 : s.fn .wvec = vs.watch_vec := by simp [Vig3BuildWs.lens, Vig3BuildWs.set])
    (h2 : s.fn .deg = vs.repr := by simp [Vig3BuildWs.lens, Vig3BuildWs.set])
    (h3 : s.fn .ar = vs.arena := by simp [Vig3BuildWs.lens, Vig3BuildWs.set])
    (h4 : s.fn .wstk = vs.watch_stk := by simp [Vig3BuildWs.lens, Vig3BuildWs.set]) :
    Vig3Inv hp h vs R m := by
  refine ⟨s.fn .w2, hlen, ?_⟩
  have hs : s = vig3BuildWsOf vs.watch_vec vs.repr vs.arena vs.watch_stk (s.fn .w2) := by
    cases s; congr 1; funext t; cases t <;> first | exact h1 | exact h2 | exact h3 | exact h4 | rfl
  rwa [hs] at hm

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
    (hw2a : w2a.length = vs.work_stk2.length)
    (hm1 : Vig3BuildMem hp h vs.watch_vec vs.repr vs.arena vs.watch_stk w2a R m1)
    (hJwb : ∀ (n1c : BitVec 32) (m2 : Mem 64), Vig3Inv hp h vs R m2 → Jwb (n1c, ()) m2) :
    wp Γ Q X (hop1ClauseSub v0 h.cur_vars h.arena h.repr h.work_stk2 h.arena_len n1a w0 (Jwb, ()))
      m1 := by
  unfold hop1ClauseSub
  apply wp_join_state (id : Tup Val [i32] → _) (fun _ m2 => Vig3Inv hp h vs R m2)
  · intro Jcl ⟨n1c, ⟨⟩⟩ m2 h2
    dsimp only [id_eq]; rw [Blocks.get]; exact hJwb n1c m2 h2
  · intro Jcl hJcl
    have hm1_u := hm1
    dsimp only [Vig3BuildMem] at hm1
    focus_slice .ar at hm1
    sym =>
      fsteps_nogrp
      · ftactic =>
          apply wp_join_state (id : Tup Val [i32] → _) (fun _ m2 => Vig3Inv hp h vs R m2)
          · intro Jcl2 ⟨n1c, ⟨⟩⟩ m2 h2
            dsimp only [id_eq]; rw [Blocks.get]; exact hJcl (n1c, ()) m2 h2
          · intro Jcl2 hJcl2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  apply wp_while_state (id : Tup Val [i32, i32] → _)
                    (fun st => 8 - st.2.1.toNat) (fun _ m2 => Vig3Inv hp h vs R m2)
                  · intro Jc hJc
                    exact hJc (n1a, 0#32, ()) m1 ⟨w2a, hw2a, hm1_u⟩
                  · intro Jc ⟨n1c, j, ⟨⟩⟩ m2 ⟨w2c, hw2c, hm2⟩ hrecc
                    dsimp only [id_eq] at hrecc ⊢; rw [Blocks.get]
                    have hm2_u := hm2
                    dsimp only [Vig3BuildMem] at hm2
                    focus_slice [.ar, .deg, .w2] at hm2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          apply wp_join_state (id : Tup Val [i32] → _)
                            (fun _ m3 => Vig3Inv hp h vs R m3)
                          · intro Jcb ⟨n1d, ⟨⟩⟩ m3 ⟨w2d, hw2d, hm3⟩
                            dsimp only [id_eq]; rw [Blocks.get]
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hj_lt : j.toNat < 8 := by bv_omega
                                  bv_omega
                              · ftactic => exact ⟨w2d, hw2d, hm3⟩
                          · intro Jcb hJcb
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact bv64_dv_mul_csz_ne_zero _ _ _ (by bv_omega) (by bv_omega)
                              · ftactic =>
                                  apply wp_join_state_pure (id : Tup Val [i32] → _) (fun _ => True)
                                  · intro Jadd ⟨add32, ⟨⟩⟩ _
                                    dsimp only [id_eq]; rw [Blocks.get]
                                    apply wp_join_state (id : Tup Val [i32] → _)
                                      (fun _ m3 => Vig3Inv hp h vs R m3)
                                    · intro Jn1k ⟨n1e, ⟨⟩⟩ m3 ⟨w2e, hw2e, hm3⟩
                                      dsimp only [id_eq]; rw [Blocks.get]
                                      dsimp only [Vig3BuildMem] at hm3
                                      focus_slice .w2 at hm3
                                      sym => fsteps_nogrp; ftactic =>
                                      apply wp_join_state_pure (id : Tup Val [i32] → _)
                                        (fun _ => True)
                                      · intro Jsat ⟨nv, ⟨⟩⟩ _
                                        dsimp only [id_eq]; rw [Blocks.get]
                                        sym => fsteps_nogrp; ftactic =>
                                        rename_i hm3'
                                        unfocus_slice at hm3'
                                        exact vig3Inv_of_ws_at hm3'
                                      · intro Jsat hJsat
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => trivial
                                          · ftactic => trivial
                                    · intro Jn1k hJn1k
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            rename_i hm2'
                                            unfocus_slice at hm2'
                                            exact vig3Inv_of_ws_at hm2'
                                        · ftactic => exact ⟨w2c, hw2c, hm2_u⟩
                                        · ftactic => exact ⟨w2c, hw2c, hm2_u⟩
                                        · ftactic => exact ⟨w2c, hw2c, hm2_u⟩
                                  · intro Jadd hJadd
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => trivial
                                      · ftactic => trivial
                              · ftactic => exact ⟨w2c, hw2c, hm2_u⟩
                              · ftactic => exact ⟨w2c, hw2c, hm2_u⟩
                      · ftactic => exact ⟨w2c, hw2c, hm2_u⟩
              · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
              · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
              · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
              · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
      · ftactic => exact ⟨w2a, hw2a, hm1_u⟩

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
    (hw2a : w2a.length = vs.work_stk2.length)
    (hm1 : Vig3BuildMem hp h vs.watch_vec vs.repr vs.arena vs.watch_stk w2a R m1)
    (hJwb : ∀ (m2 : Mem 64), Vig3Inv hp h vs R m2 → Jwb () m2) :
    wp Γ Q X (hop2ClauseSub v0 v1 w1 h.cur_vars h.arena h.repr h.work_stk2 h.arena_len w0 (Jwb, ()))
      m1 := by
  unfold hop2ClauseSub
  apply wp_join0 (Vig3Inv hp h vs R)
  · rintro _ m2 h2; exact hJwb m2 h2
  · intro Jcl hJcl
    have hm1_u := hm1
    dsimp only [Vig3BuildMem] at hm1
    focus_slice .ar at hm1
    sym =>
      fsteps_nogrp
      · ftactic =>
          apply wp_join0 (Vig3Inv hp h vs R)
          · rintro _ m2 h2; exact hJcl m2 h2
          · intro Jcl2 hJcl2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  apply wp_while_state (id : Tup Val [i32] → _)
                    (fun st => 8 - st.1.toNat) (fun _ m2 => Vig3Inv hp h vs R m2)
                  · intro Jc hJc
                    exact hJc (0#32, ()) m1 ⟨w2a, hw2a, hm1_u⟩
                  · intro Jc ⟨j, ⟨⟩⟩ m2 ⟨w2c, hw2c, hm2⟩ hrecc
                    dsimp only [id_eq] at hrecc ⊢; rw [Blocks.get]
                    have hm2_u := hm2
                    dsimp only [Vig3BuildMem] at hm2
                    focus_slice [.ar, .deg, .w2] at hm2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          apply wp_join0 (Vig3Inv hp h vs R)
                          · rintro _ m3 ⟨w2d, hw2d, hm3⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hj_lt : j.toNat < 8 := by bv_omega
                                  bv_omega
                              · ftactic => exact ⟨w2d, hw2d, hm3⟩
                          · intro Jcb hJcb
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact bv64_dv_mul_csz_ne_zero _ _ _ (by bv_omega) (by bv_omega)
                              · ftactic =>
                                  apply wp_join_state_pure (id : Tup Val [i32] → _) (fun _ => True)
                                  · intro Jsat ⟨nv, ⟨⟩⟩ _
                                    dsimp only [id_eq]; rw [Blocks.get]
                                    sym => fsteps_nogrp; ftactic =>
                                    rename_i hm2'
                                    unfocus_slice at hm2'
                                    exact vig3Inv_of_ws_at hm2'
                                  · intro Jsat hJsat
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => trivial
                                      · ftactic => trivial
                              · ftactic => exact ⟨w2c, hw2c, hm2_u⟩
                              · ftactic => exact ⟨w2c, hw2c, hm2_u⟩
                              · ftactic => exact ⟨w2c, hw2c, hm2_u⟩
                      · ftactic => exact ⟨w2c, hw2c, hm2_u⟩
              · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
              · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
              · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
              · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
      · ftactic => exact ⟨w2a, hw2a, hm1_u⟩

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
  unfold dimacsBound at hmx_lt hac_lt hwc_lt
  have hret0 : Q (n1_0, ()) m := hQ n1_0 vs.work_stk2 m rfl (by
    have hset : vs.set .work_stk2 vs.work_stk2 = vs := by cases vs; rfl
    rw [hset]; exact hm_raw)
  clear hm_raw
  unfold Func.wp vibesat_sbva_vig3_hop1_lit_body
  dsimp only [Vig3BuildMem] at hm
  focus_slice .wvec at hm
  sym =>
    fsteps_nogrp
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic =>
        unfocus_slice at hm
        have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
        have hsl_lt : sl.toNat < 2 * h.cur_vars.toNat := by bv_omega
        apply wp_join_state_pure (id : Tup Val [i64] → _)
          (fun st => st.1.toNat ≤ (vs.watch_vec[2 * sl.toNat + 1]'(by omega)).toNat ∧
            st.1.toNat ≤ 16)
        · intro Jlim ⟨lim, ⟨⟩⟩ ⟨hlim_wsz, hlim_16⟩
          dsimp only [id_eq] at hlim_wsz hlim_16 ⊢
          rw [Blocks.get]
          apply wp_while_state (id : Tup Val [i32, i64] → _)
            (fun st => lim.toNat - st.2.1.toNat)
            (fun st m1 => st.2.1.toNat ≤ lim.toNat ∧ Vig3Inv hp h vs R m1)
          · intro Jw hJw
            exact hJw (n1_0, 0#64, ()) m ⟨Nat.zero_le _, vs.work_stk2, rfl, hm⟩
          · intro Jw ⟨n1a, wi, ⟨⟩⟩ m1 ⟨hwi_le, w2a, hw2a, hm1⟩ hrecw
            dsimp only [id_eq] at hwi_le hrecw ⊢
            rw [Blocks.get]
            dsimp only [Vig3BuildMem] at hm1
            focus_slice .wstk at hm1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  unfocus_slice at hm1
                  apply wp_join_state (id : Tup Val [i32] → _)
                    (fun _ m2 => Vig3Inv hp h vs R m2)
                  · intro Jwb ⟨n1b, ⟨⟩⟩ m2 ⟨w2b, hw2b, hm2⟩
                    dsimp only [id_eq]; rw [Blocks.get]
                    sym =>
                      fsteps_nogrp
                      · ftactic => bv_omega
                      · ftactic => exact ⟨by bv_omega, w2b, hw2b, hm2⟩
                  · intro Jwb hJwb
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          apply wp_join_state (id : Tup Val [i32] → _)
                            (fun _ m2 => Vig3Inv hp h vs R m2)
                          · intro Jbin ⟨n1c, ⟨⟩⟩ m2 h2
                            dsimp only [id_eq]; rw [Blocks.get]; exact hJwb (n1c, ()) m2 h2
                          · intro Jbin hJbin
                            have hm1_u := hm1
                            focus_slice [.deg, .w2] at hm1
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  apply wp_join_state (id : Tup Val [i32] → _)
                                    (fun _ m2 => Vig3Inv hp h vs R m2)
                                  · intro Jpush ⟨n1c, ⟨⟩⟩ m2 ⟨w2c, hw2c, hm2⟩
                                    dsimp only [id_eq]; rw [Blocks.get]
                                    dsimp only [Vig3BuildMem] at hm2
                                    focus_slice .w2 at hm2
                                    sym => fsteps_nogrp; ftactic =>
                                    apply wp_join_state_pure (id : Tup Val [i32] → _)
                                      (fun _ => True)
                                    · intro Jsat ⟨nv, ⟨⟩⟩ _
                                      dsimp only [id_eq]; rw [Blocks.get]
                                      sym => fsteps_nogrp; ftactic =>
                                      rename_i hm2'
                                      unfocus_slice at hm2'
                                      exact vig3Inv_of_ws_at hm2'
                                    · intro Jsat hJsat
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => trivial
                                        · ftactic => trivial
                                  · intro Jpush hJpush
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          rename_i hm1'
                                          unfocus_slice at hm1'
                                          exact vig3Inv_of_ws_at hm1'
                                      · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
                                      · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
                                      · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
                              · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
                              · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
                      · ftactic =>
                          exact hop1_clause_wp hdeg_len har_len hw2_len hmx_lt hal_le hac_lt
                            hcv_le hw2a hm1 (fun n1c m2 h2 => hJwb (n1c, ()) m2 h2)
              · ftactic =>
                unfocus_slice at hm1
                exact hQ n1a w2a m1 hw2a (vig3BuildMem_to_arrSet hm1)
        · intro Jlim hJlim
          have h16 : (16 : BitVec 64).toNat = 16 := rfl
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hlt16 : (vs.watch_vec[2 * sl.toNat + 1]'(by omega)).toNat < 16 := by
                  rw [← h16]; simpa [BitVec.toNat_setWidth] using hc
                exact ⟨by simp [BitVec.toNat_setWidth]; exact Nat.mod_le _ _,
                  by rw [BitVec.toNat_setWidth]; omega⟩
            · ftactic =>
                have hge16 : ¬((vs.watch_vec[2 * sl.toNat + 1]'(by omega)).toNat < 16) := by
                  rw [← h16]; simpa [BitVec.toNat_setWidth] using hc
                exact ⟨by rw [h16]; omega, by decide⟩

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
  unfold dimacsBound at hmx_lt hac_lt hwc_lt
  have hret0 : Q () m := hQ vs.work_stk2 m rfl (by
    have hset : vs.set .work_stk2 vs.work_stk2 = vs := by cases vs; rfl
    rw [hset]; exact hm_raw)
  clear hm_raw
  unfold Func.wp vibesat_sbva_vig3_hop2_lit_body
  dsimp only [Vig3BuildMem] at hm
  focus_slice .wvec at hm
  sym =>
    fsteps_nogrp
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic =>
        unfocus_slice at hm
        have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
        have hl1_lt : l1.toNat < 2 * h.cur_vars.toNat := by bv_omega
        apply wp_join_state_pure (id : Tup Val [i64] → _)
          (fun st => st.1.toNat ≤ (vs.watch_vec[2 * l1.toNat + 1]'(by omega)).toNat ∧
            st.1.toNat ≤ 8)
        · intro Jlim ⟨lim, ⟨⟩⟩ ⟨hlim_wsz, hlim_8⟩
          dsimp only [id_eq] at hlim_wsz hlim_8 ⊢
          rw [Blocks.get]
          apply wp_while_state (id : Tup Val [i64] → _)
            (fun st => lim.toNat - st.1.toNat)
            (fun st m1 => st.1.toNat ≤ lim.toNat ∧ Vig3Inv hp h vs R m1)
          · intro Jw hJw
            exact hJw (0#64, ()) m ⟨Nat.zero_le _, vs.work_stk2, rfl, hm⟩
          · intro Jw ⟨wi, ⟨⟩⟩ m1 ⟨hwi_le, w2a, hw2a, hm1⟩ hrecw
            dsimp only [id_eq] at hwi_le hrecw ⊢
            rw [Blocks.get]
            dsimp only [Vig3BuildMem] at hm1
            focus_slice .wstk at hm1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  unfocus_slice at hm1
                  apply wp_join0 (Vig3Inv hp h vs R)
                  · rintro _ m2 ⟨w2b, hw2b, hm2⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic => bv_omega
                      · ftactic => exact ⟨by bv_omega, w2b, hw2b, hm2⟩
                  · intro Jwb hJwb
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          apply wp_join0 (Vig3Inv hp h vs R)
                          · rintro _ m2 h2; exact hJwb m2 h2
                          · intro Jbin hJbin
                            have hm1_u := hm1
                            focus_slice [.deg, .w2] at hm1
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  apply wp_join_state_pure (id : Tup Val [i32] → _) (fun _ => True)
                                  · intro Jsat ⟨nv, ⟨⟩⟩ _
                                    dsimp only [id_eq]; rw [Blocks.get]
                                    sym => fsteps_nogrp; ftactic =>
                                    rename_i hm1'
                                    unfocus_slice at hm1'
                                    exact vig3Inv_of_ws_at hm1'
                                  · intro Jsat hJsat
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => trivial
                                      · ftactic => trivial
                              · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
                              · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
                              · ftactic => exact ⟨w2a, hw2a, hm1_u⟩
                      · ftactic =>
                          exact hop2_clause_wp hdeg_len har_len hw2_len hmx_lt hal_le hac_lt
                            hcv_le hw2a hm1 hJwb
              · ftactic =>
                unfocus_slice at hm1
                exact hQ w2a m1 hw2a (vig3BuildMem_to_arrSet hm1)
        · intro Jlim hJlim
          have h8 : (8 : BitVec 64).toNat = 8 := rfl
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hlt8 : (vs.watch_vec[2 * l1.toNat + 1]'(by omega)).toNat < 8 := by
                  rw [← h8]; simpa [BitVec.toNat_setWidth] using hc
                exact ⟨by simp [BitVec.toNat_setWidth]; exact Nat.mod_le _ _,
                  by rw [BitVec.toNat_setWidth]; omega⟩
            · ftactic =>
                have hge8 : ¬((vs.watch_vec[2 * l1.toNat + 1]'(by omega)).toNat < 8) := by
                  rw [← h8]; simpa [BitVec.toNat_setWidth] using hc
                exact ⟨by rw [h8]; omega, by decide⟩

public theorem vibesat_sbva_vig3_build_wp (Γ : Env)
    (hHop1 : Γ.Has "vibesat_sbva_vig3_hop1_lit" sbvaVig3Hop1Spec)
    (hHop2 : Γ.Has "vibesat_sbva_vig3_hop2_lit" sbvaVig3Hop2Spec) :
    ∀ a m Q X, sbvaVig3BuildSpec a m Q X → Func.wp Γ vibesat_sbva_vig3_build_body a m Q X := by
  rintro ⟨hp, f0, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm_raw, hQ⟩
  have hm := vig3BuildMem_of_arrSet hm_raw
  have hw2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hmx_lt : h.max_vars.toNat < 2 * dimacsBound := hb.max_vars_lt
  unfold dimacsBound at hmx_lt
  have hret0 : Q (0#32, ()) m := hQ 0#32 vs.work_stk2 m rfl (by
    have hset : vs.set .work_stk2 vs.work_stk2 = vs := by cases vs; rfl
    rw [hset]; exact hm_raw)
  clear hm_raw
  have hlen_set : ∀ w2 : List (BitVec 32), w2.length = vs.work_stk2.length →
      ArrLensOk h sbvaVig3BuildArrs (vs.set .work_stk2 w2) := by
    intro w2 hw2 a ha
    by_cases h2 : a = .work_stk2
    · subst h2; exact hw2.trans (hlen .work_stk2 ha)
    · rw [ArrVals.get_set_ne _ h2 w2]; exact hlen a ha
  unfold Func.wp vibesat_sbva_vig3_build_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic => exact hret0
    · ftactic =>
        have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
        apply wp_while_state (id : Tup Val [i64] → _)
          (fun st => h.cur_vars.toNat - st.1.toNat)
          (fun st m1 => st.1.toNat ≤ h.cur_vars.toNat ∧ Vig3Inv hp h vs R m1)
        · intro J0 hJ0
          exact hJ0 (0#64, ()) m ⟨Nat.zero_le _, vs.work_stk2, rfl, hm⟩
        · intro J0 ⟨vi, ⟨⟩⟩ m1 ⟨hvi_le, w2_0, hw2_0, hm1⟩ hrec0
          dsimp only [id_eq] at hvi_le hrec0 ⊢
          rw [Blocks.get]
          dsimp only [Vig3BuildMem] at hm1
          focus_slice .w2 at hm1
          sym =>
            fsteps_nogrp
            · ftactic => bv_omega
            · ftactic =>
                rename_i hm1'
                unfocus_slice at hm1'
                exact ⟨by bv_omega, vig3Inv_of_ws_at hm1'⟩
            · ftactic =>
                unfocus_slice at hm1
                refine wp_call_of_spec _ _
                  (hHop1 (hp, f0, f0 >>> (1 : Nat), 0#32, ()) m1 _ X
                    ⟨h, vs.set .work_stk2 w2_0, R, hb, hlen_set w2_0 hw2_0,
                     vig3BuildMem_to_arrSet hm1, ?_⟩)
                intro n1a w2_1 m2 hw2_1 hm2_a
                have hw2_1' : w2_1.length = vs.work_stk2.length := hw2_1.trans hw2_0
                have hset_idem1 : (vs.set .work_stk2 w2_0).set .work_stk2 w2_1 =
                    vs.set .work_stk2 w2_1 := by cases vs; rfl
                rw [hset_idem1] at hm2_a
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine wp_call_of_spec _ _
                        (hHop1 (hp, f0 ^^^ 1#32, f0 >>> (1 : Nat), n1a, ()) m2 _ X
                          ⟨h, vs.set .work_stk2 w2_1, R, hb, hlen_set w2_1 hw2_1', hm2_a, ?_⟩)
                      intro n1b w2_2 m3 hw2_2 hm3_a
                      have hw2_2' : w2_2.length = vs.work_stk2.length := hw2_2.trans hw2_1'
                      have hset_idem2 : (vs.set .work_stk2 w2_1).set .work_stk2 w2_2 =
                          vs.set .work_stk2 w2_2 := by cases vs; rfl
                      rw [hset_idem2] at hm3_a
                      have hm3 := vig3BuildMem_of_arrSet hm3_a
                      clear hm3_a
                      apply wp_join_state_pure (id : Tup Val [i32] → _) (fun st => st.1.toNat ≤ 16)
                      · intro Jc1 ⟨n1c, ⟨⟩⟩ hn1c_16
                        dsimp only [id_eq] at hn1c_16 ⊢
                        rw [Blocks.get]
                        apply wp_join_state_pure (id : Tup Val [i32] → _)
                          (fun st => st.1.toNat ≤ h.cur_vars.toNat)
                        · intro Jc2 ⟨n1d, ⟨⟩⟩ hn1d_cv
                          dsimp only [id_eq] at hn1d_cv ⊢
                          rw [Blocks.get]
                          apply wp_while_state (id : Tup Val [i32] → _)
                            (fun st => n1d.toNat - st.1.toNat)
                            (fun st m4 => st.1.toNat ≤ n1d.toNat ∧ Vig3Inv hp h vs R m4)
                          · intro Jh hJh
                            exact hJh (0#32, ()) m3 ⟨Nat.zero_le _, w2_2, hw2_2', hm3⟩
                          · intro Jh ⟨hi, ⟨⟩⟩ m4 ⟨hhi_le, w2_3, hw2_3, hm4⟩ hrech
                            dsimp only [id_eq] at hhi_le hrech ⊢; rw [Blocks.get]
                            have hm4_u := hm4
                            dsimp only [Vig3BuildMem] at hm4
                            focus_slice .w2 at hm4
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  apply wp_join0 (Vig3Inv hp h vs R)
                                  · rintro _ m5 ⟨w2_4, hw2_4, hm5⟩
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => bv_omega
                                      · ftactic => exact ⟨by bv_omega, w2_4, hw2_4, hm5⟩
                                  · intro Jhi hJhi
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          apply wp_join0 (Vig3Inv hp h vs R)
                                          · rintro _ m5 h5; exact hJhi m5 h5
                                          · intro Jw1 hJw1
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  refine wp_call_of_spec _ _
                                                    (hHop2 _ m4 _ X
                                                      ⟨h, vs.set .work_stk2 w2_3, R, hb,
                                                       hlen_set w2_3 hw2_3,
                                                       vig3BuildMem_to_arrSet hm4_u, ?_⟩)
                                                  intro w2_4 m5 hw2_4 hm5_a
                                                  have hw2_4' :
                                                      w2_4.length = vs.work_stk2.length :=
                                                    hw2_4.trans hw2_3
                                                  have hsi4 :
                                                      (vs.set .work_stk2 w2_3).set .work_stk2
                                                        w2_4 = vs.set .work_stk2 w2_4 := by
                                                    cases vs; rfl
                                                  rw [hsi4] at hm5_a
                                                  sym => fsteps_nogrp; ftactic =>
                                                  refine wp_call_of_spec _ _
                                                    (hHop2 _ m5 _ X
                                                      ⟨h, vs.set .work_stk2 w2_4, R, hb,
                                                       hlen_set w2_4 hw2_4', hm5_a, ?_⟩)
                                                  intro w2_5 m6 hw2_5 hm6_a
                                                  have hw2_5' :
                                                      w2_5.length = vs.work_stk2.length :=
                                                    hw2_5.trans hw2_4'
                                                  have hsi5 :
                                                      (vs.set .work_stk2 w2_4).set .work_stk2
                                                        w2_5 = vs.set .work_stk2 w2_5 := by
                                                    cases vs; rfl
                                                  rw [hsi5] at hm6_a
                                                  exact hJw1 m6
                                                    ⟨w2_5, hw2_5', vig3BuildMem_of_arrSet hm6_a⟩
                                              · ftactic => exact ⟨w2_3, hw2_3, hm4_u⟩
                                      · ftactic => exact ⟨w2_3, hw2_3, hm4_u⟩
                              · ftactic => exact hQ n1d w2_3 m4 hw2_3 (vig3BuildMem_to_arrSet hm4_u)
                        · intro Jc2 hJc2
                          sym =>
                            fsteps_nogrp
                            · ftactic => bv_omega
                            · ftactic => bv_omega
                      · intro Jc1 hJc1
                        have h16_32 : (16 : BitVec 32).toNat = 16 := rfl
                        sym =>
                          fsteps_nogrp
                          · ftactic => decide
                          · ftactic => rw [h16_32] at hc; omega

/-! ## 3. `vibesat_sbva_vig3_eval` WP Proof -/

public theorem vibesat_sbva_vig3_eval_wp (Γ : Env) :
    ∀ a m Q X, sbvaVig3EvalSpec a m Q X → Func.wp Γ vibesat_sbva_vig3_eval_body a m Q X := by
  rintro ⟨hp, cand, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm_raw, hQ⟩
  have hm := vig3EvalMem_of_arrSet hm_raw
  have hwvec_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hwstk_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hw2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hmx_lt : h.max_vars.toNat < 2 * dimacsBound := hb.max_vars_lt
  have hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat := hb.arena_len_le
  have hwl_le : h.wlen.toNat ≤ h.wcap.toNat := hb.wlen_le
  have hac_lt : h.arena_cap.toNat < 2 * dimacsBound := hb.arena_cap_lt
  have hwc_lt : h.wcap.toNat < 2 * dimacsBound := hb.wcap_lt
  unfold dimacsBound at hmx_lt hac_lt hwc_lt
  clear hm_raw
  unfold Func.wp vibesat_sbva_vig3_eval_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hb.cur_vars_le
        have hcand_lt : cand.toNat < 2 * h.cur_vars.toNat := by bv_omega
        apply wp_join_state_pure (id : Tup Val [i32] → _) (fun _ => True)
        · intro Jacc ⟨acc0, ⟨⟩⟩ _
          dsimp only [id_eq]
          rw [Blocks.get]
          sym =>
            fsteps_nogrp
            · ftactic =>
                apply wp_join_state_pure (id : Tup Val [i32] → _) (fun _ => True)
                · intro Jend ⟨accF, ⟨⟩⟩ _
                  dsimp only [id_eq]
                  rw [Blocks.get]
                  sym => fsteps_nogrp
                · intro Jend hJend
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        apply wp_join_state_pure (id : Tup Val [i64] → _)
                          (fun st =>
                            st.1.toNat ≤ (vs.watch_vec[2 * cand.toNat + 1]'(by omega)).toNat ∧
                            st.1.toNat ≤ 16)
                        · intro Jlim ⟨lim, ⟨⟩⟩ ⟨hlim_wsz, hlim_16⟩
                          dsimp only [id_eq] at hlim_wsz hlim_16 ⊢; rw [Blocks.get]
                          apply wp_while_state_pure (id : Tup Val [i32, i64] → _)
                            (fun st => lim.toNat - st.2.1.toNat)
                            (fun st => st.2.1.toNat ≤ lim.toNat)
                          · intro Jw hJw; exact hJw (acc0, 0#64, ()) (Nat.zero_le _)
                          · intro Jw ⟨acc, wi, ⟨⟩⟩ hwi_le hrecw
                            dsimp only [id_eq] at hwi_le hrecw ⊢; rw [Blocks.get]
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  apply wp_join_state_pure (id : Tup Val [i32] → _) (fun _ => True)
                                  · intro Jwb ⟨acc1, ⟨⟩⟩ _
                                    dsimp only [id_eq]; rw [Blocks.get]
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => bv_omega
                                      · ftactic => bv_omega
                                  · intro Jwb hJwb
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          apply wp_join_state_pure (id : Tup Val [i32] → _)
                                            (fun _ => True)
                                          · intro Jsat ⟨nv, ⟨⟩⟩ _
                                            dsimp only [id_eq]; rw [Blocks.get]
                                            exact hJwb (nv, ()) trivial
                                          · intro Jsat hJsat
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  apply wp_join_state_pure (id : Tup Val [i32] → _)
                                                    (fun _ => True)
                                                  · intro Jsat2 ⟨nv2, ⟨⟩⟩ _
                                                    dsimp only [id_eq]; rw [Blocks.get]
                                                    exact hJsat (nv2, ()) trivial
                                                  · intro Jsat2 hJsat2
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic => trivial
                                                      · ftactic => trivial
                                              · ftactic => trivial
                                              · ftactic => trivial
                                      · ftactic =>
                                          apply wp_join_state_pure (id : Tup Val [i32] → _)
                                            (fun _ => True)
                                          · intro Jcl ⟨acc_cl, ⟨⟩⟩ _
                                            dsimp only [id_eq]; rw [Blocks.get]
                                            exact hJwb (acc_cl, ()) trivial
                                          · intro Jcl hJcl
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  apply wp_join_state_pure (id : Tup Val [i32] → _)
                                                    (fun _ => True)
                                                  · intro Jcl2 ⟨acc_cl2, ⟨⟩⟩ _
                                                    dsimp only [id_eq]; rw [Blocks.get]
                                                    exact hJcl (acc_cl2, ()) trivial
                                                  · intro Jcl2 hJcl2
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          apply wp_while_state_pure
                                                            (id : Tup Val [i32, i32] → _)
                                                            (fun st => 8 - st.2.1.toNat)
                                                            (fun _ => True)
                                                          · intro Jc hJc
                                                            exact hJc (acc, 0#32, ()) trivial
                                                          · intro Jc ⟨acc2, j, ⟨⟩⟩ _ hrecc
                                                            dsimp only [id_eq] at hrecc ⊢
                                                            rw [Blocks.get]
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  apply wp_join_state_pure
                                                                    (id : Tup Val [i32] → _)
                                                                    (fun _ => True)
                                                                  · intro Jcb ⟨acc3, ⟨⟩⟩ _
                                                                    dsimp only [id_eq]
                                                                    rw [Blocks.get]
                                                                    sym =>
                                                                      fsteps_nogrp
                                                                      · ftactic =>
                                                                          have hj_lt : j.toNat < 8
                                                                            := by bv_omega
                                                                          bv_omega
                                                                      · ftactic => trivial
                                                                  · intro Jcb hJcb
                                                                    sym =>
                                                                      fsteps_nogrp
                                                                      · ftactic =>
                                                                          apply wp_join_state_pure
                                                                            (id : Tup Val [i32] → _)
                                                                            (fun _ => True)
                                                                          · intro Jsat ⟨nv, ⟨⟩⟩ _
                                                                            dsimp only [id_eq]
                                                                            rw [Blocks.get]
                                                                            exact hJcb (nv, ())
                                                                              trivial
                                                                          · intro Jsat hJsat
                                                                            sym =>
                                                                              fsteps_nogrp
                                                                              · ftactic => trivial
                                                                              · ftactic => trivial
                                                                      · ftactic => trivial
                                                                      · ftactic => trivial
                                                              · ftactic => trivial
                                                      · ftactic => trivial
                                                      · ftactic => trivial
                                                      · ftactic => trivial
                                                      · ftactic => trivial
                                              · ftactic => trivial
                              · ftactic => trivial
                        · intro Jlim hJlim
                          have h16 : (16 : BitVec 64).toNat = 16 := rfl
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hlt16 :
                                    (vs.watch_vec[2 * cand.toNat + 1]'(by omega)).toNat < 16 := by
                                  rw [← h16]; simpa [BitVec.toNat_setWidth] using hc
                                exact ⟨by simp [BitVec.toNat_setWidth]; exact Nat.mod_le _ _,
                                  by rw [BitVec.toNat_setWidth]; omega⟩
                            · ftactic =>
                                have hge16 :
                                    ¬((vs.watch_vec[2 * cand.toNat + 1]'(by omega)).toNat < 16) :=
                                  by rw [← h16]; simpa [BitVec.toNat_setWidth] using hc
                                exact ⟨by rw [h16]; omega, by decide⟩
                    · ftactic => trivial
                    · ftactic => trivial
        · intro Jacc hJacc
          sym =>
            fsteps_nogrp
            · ftactic => trivial
            · ftactic => trivial

/-! ## 4. `vibesat_sbva_scan_candidates` WP Proof -/

private theorem factorScan_carve_vig3Build {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorScanArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs vs ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ sbvaVig3BuildArrs)) vs ⋆ R)) m := by
  have hsub : sbvaVig3BuildArrs ⊆ factorScanArrs := by decide
  have hnd1 : factorScanArrs.Nodup := by decide
  have hnd2 : sbvaVig3BuildArrs.Nodup := by decide
  rw [ArrSet.carve sbvaVig3BuildArrs hsub hnd1 hnd2] at hm
  framecalc using hm

private theorem factorScan_merge_vig3Build {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {w2' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h sbvaVig3BuildArrs (vs.set .work_stk2 w2') ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ sbvaVig3BuildArrs)) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ ArrSet h factorScanArrs (vs.set .work_stk2 w2') ⋆ R) m := by
  have hsub : sbvaVig3BuildArrs ⊆ factorScanArrs := by decide
  have hnd1 : factorScanArrs.Nodup := by decide
  have hnd2 : sbvaVig3BuildArrs.Nodup := by decide
  have hfilt : ArrSet h (factorScanArrs.filter (· ∉ sbvaVig3BuildArrs)) (vs.set .work_stk2 w2') =
      ArrSet h (factorScanArrs.filter (· ∉ sbvaVig3BuildArrs)) vs := by
    apply ArrSet.congr_vals
    intro a ha
    have hne : a ≠ .work_stk2 := fun heq => by
      have := (List.mem_filter.mp ha).2
      subst heq; simp [sbvaVig3BuildArrs] at this
    exact ArrVals.get_set_ne vs hne w2'
  rw [ArrSet.carve sbvaVig3BuildArrs hsub hnd1 hnd2, hfilt]
  framecalc using hm

private theorem factorScan_carve_vig3Eval {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorScanArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sbvaVig3EvalArrs vs ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ sbvaVig3EvalArrs)) vs ⋆ R)) m := by
  have hsub : sbvaVig3EvalArrs ⊆ factorScanArrs := by decide
  have hnd1 : factorScanArrs.Nodup := by decide
  have hnd2 : sbvaVig3EvalArrs.Nodup := by decide
  rw [ArrSet.carve sbvaVig3EvalArrs hsub hnd1 hnd2] at hm
  framecalc using hm

private abbrev ScanTieArrs : List ArrayFieldTag :=
  [.repr, .wsort, .work_stk1, .scratch_buf]

private abbrev ScanTieMem (hp : BitVec 64) (h : FullHdr)
    (deg cnt cntd scr : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.repr deg ⋆ array (t := i32) h.wsort cnt ⋆
    array (t := i32) h.work_stk1 cntd ⋆ array (t := i32) h.scratch_buf scr

fc_unfold ScanTieMem

private theorem factorScan_carve_tie {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorScanArrs vs ⋆ R) m) :
    (ScanTieMem hp h vs.repr vs.wsort vs.work_stk1 vs.scratch_buf ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ ScanTieArrs)) vs ⋆ R)) m := by
  have hsub : ScanTieArrs ⊆ factorScanArrs := by decide
  have hnd1 : factorScanArrs.Nodup := by decide
  have hnd2 : ScanTieArrs.Nodup := by decide
  rw [ArrSet.carve ScanTieArrs hsub hnd1 hnd2] at hm
  unfold ScanTieMem
  simp only [ScanTieArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm
  framecalc using hm

private theorem factorScan_merge_tie {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {cnt' cntd' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ScanTieMem hp h vs.repr cnt' cntd' vs.scratch_buf ⋆
      (ArrSet h (factorScanArrs.filter (· ∉ ScanTieArrs)) vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ ArrSet h factorScanArrs
      ((vs.set .wsort cnt').set .work_stk1 cntd') ⋆ R) m := by
  have hsub : ScanTieArrs ⊆ factorScanArrs := by decide
  have hnd1 : factorScanArrs.Nodup := by decide
  have hnd2 : ScanTieArrs.Nodup := by decide
  have hfilt : ArrSet h (factorScanArrs.filter (· ∉ ScanTieArrs))
      ((vs.set .wsort cnt').set .work_stk1 cntd') =
      ArrSet h (factorScanArrs.filter (· ∉ ScanTieArrs)) vs := by
    apply ArrSet.congr_vals
    intro a ha
    have hnot : a ∉ ScanTieArrs := by simpa using (List.mem_filter.mp ha).2
    have h1 : a ≠ .work_stk1 := fun h => hnot (h ▸ by decide)
    have h2 : a ≠ .wsort := fun h => hnot (h ▸ by decide)
    rw [ArrVals.get_set_ne _ h1 cntd', ArrVals.get_set_ne _ h2 cnt']
  rw [ArrSet.carve ScanTieArrs hsub hnd1 hnd2, hfilt]
  unfold ScanTieMem at hm
  simp only [ScanTieArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, ArrVals.set]
  framecalc using hm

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
    · ftactic =>
        refine wp_call_of_spec _ _
          (hScan (hp, row_off, cur_qn, init_lits, ()) m _ X
            ⟨F_cur, h, vs, R, hb, hlen, har_inv, hfw, hcl0, hdm, hlm_ok, hrow_le, hrow_ok, hm, ?_⟩)
        intro ncntd ar1 ws1 ws1_1 ws2_1 ant1 m1 h1 vs1 hlen1 har_rel hnc_le hws1_ok hm1
        have hcfg1 : h.CfgEq h1 := by cases h; rfl
        have hb1 : FactorHdrBounds h1 := by
          refine ⟨{ hb.toDenseHdrBounds with }, hb.scratch_cap_lt⟩
        have hret_orig : ∀ w2' m', w2'.length = ws2_1.length →
            (Eq (h1.At hp) ⋆ ArrSet h1 factorScanArrs (vs1.set .work_stk2 w2') ⋆ R) m' →
            Q (ncntd, ()) m' := by
          intro w2' m' hw2' hm'
          have hvs_eq : vs1.set .work_stk2 w2' =
              (((vs.set .arena ar1).set .wsort ws1).set .work_stk1 ws1_1).set .work_stk2 w2' := by
            cases vs; rfl
          have hlen' : ArrLensOk h1 factorScanArrs
              ((((vs.set .arena ar1).set .wsort ws1).set .work_stk1 ws1_1).set .work_stk2 w2') := by
            intro a ha
            by_cases h2 : a = .work_stk2
            · subst h2; exact hw2'.trans (hlen1 .work_stk2 ha)
            · rw [ArrVals.get_set_ne _ h2 w2']
              simpa [vs1, ArrVals.get_set_ne _ h2 ws2_1] using hlen1 a ha
          exact hQ ncntd ar1 ws1 ws1_1 w2' ant1 m' hlen' har_rel hnc_le hws1_ok (hvs_eq ▸ hm')
        have hret_m1 : Q (ncntd, ()) m1 :=
          hQ ncntd ar1 ws1 ws1_1 ws2_1 ant1 m1 hlen1 har_rel hnc_le hws1_ok hm1
        have hm1_tie := factorScan_carve_tie hm1
        clear hm1
        have hdeg1_len : vs1.repr.length = 2 * h1.max_vars.toNat := hlen1 .repr (by decide)
        have hcnt1_len : vs1.wsort.length = 2 * h1.max_vars.toNat := hlen1 .wsort (by decide)
        have hcntd1_len : vs1.work_stk1.length = 2 * h1.max_vars.toNat :=
          hlen1 .work_stk1 (by decide)
        have hscr1_len : vs1.scratch_buf.length = h1.scratch_cap.toNat :=
          hlen1 .scratch_buf (by decide)
        have hcv_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat := hb1.cur_vars_le
        have hmx_eq : h1.max_vars = h.max_vars := rfl
        have hnc_le1 : ncntd.toNat ≤ 2 * h1.max_vars.toNat := hmx_eq ▸ hnc_le
        have hmx_lt : h1.max_vars.toNat < 2 * dimacsBound := hb1.max_vars_lt
        unfold dimacsBound at hmx_lt
        have hws1_eq : vs1.work_stk1 = ws1_1 := rfl
        have hws1_lt : ∀ i < ncntd.toNat,
            (vs1.work_stk1[i]?.getD 0#32).toNat ≤ init_lits.toNat ∧
            (vs1.work_stk1[i]?.getD 0#32).toNat < 2 * h1.cur_vars.toNat := by
          intro i hi; simpa [hws1_eq, h1, FullHdr.set_ant_sz] using hws1_ok i hi
        sym =>
          fsteps_nogrp
          · ftactic => exact hret_m1
          · ftactic => exact hret_m1
          · ftactic => exact hret_m1
          · ftactic =>
              -- Loop 1: find `best_c` and `ties`
              apply wp_while_state_pure (id : Tup Val [i32, i32, i32] → _)
                (fun st => ncntd.toNat - st.2.2.1.toNat)
                (fun st => st.2.2.1.toNat ≤ ncntd.toNat)
              · intro J1 hJ1
                exact hJ1 (0#32, 0#32, 0#32, ()) (Nat.zero_le _)
              · intro J1 ⟨best_c, ties, ci, ⟨⟩⟩ hci_le hrec1
                dsimp only [id_eq] at hci_le hrec1 ⊢
                rw [Blocks.get]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hci_lt : ci.toNat < ncntd.toNat := by bv_omega
                      have hcl_lt_raw := (hws1_lt ci.toNat hci_lt).2
                      have hcl_eq :
                          vs1.work_stk1[ci.toNat]'(by omega) =
                            vs1.work_stk1[ci.toNat]?.getD 0#32 := by
                        simp [List.getElem?_eq_getElem
                          (by omega : ci.toNat < vs1.work_stk1.length)]
                      have hcl_lt :
                          (vs1.work_stk1[ci.toNat]'(by omega)).toNat < 2 * h1.cur_vars.toNat := by
                        rw [hcl_eq]; exact hcl_lt_raw
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            apply wp_join_state_pure (id : Tup Val [i32, i32] → _) (fun _ => True)
                            · intro Jt ⟨bc', t', ⟨⟩⟩ _
                              dsimp only [id_eq]; rw [Blocks.get]
                              sym =>
                                fsteps_nogrp
                                · ftactic => bv_omega
                                · ftactic => bv_omega
                            · intro Jt hJt
                              sym =>
                                fsteps_nogrp
                                · ftactic => trivial
                                · ftactic =>
                                    apply wp_join_state_pure (id : Tup Val [i32] → _)
                                      (fun _ => True)
                                    · intro Jt2 ⟨t2, ⟨⟩⟩ _
                                      dsimp only [id_eq]; rw [Blocks.get]
                                      exact hJt (best_c, t2, ()) trivial
                                    · intro Jt2 hJt2
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => trivial
                                        · ftactic => trivial
                                        · ftactic => trivial
                  · ftactic => exact hret_m1
                  · ftactic => exact hret_m1
                  · ftactic => exact hret_m1
                  · ftactic =>
                    -- Call `vibesat_sbva_vig3_build(h, f0)`
                    have h_hm1_rec : (Eq (h1.At hp) ⋆ ArrSet h1 factorScanArrs vs1 ⋆ R) m1 := by
                      have hset_id :
                          (vs1.set .wsort vs1.wsort).set .work_stk1 vs1.work_stk1 = vs1 := by
                        cases vs1; rfl
                      exact hset_id ▸ factorScan_merge_tie hm1_tie
                    refine wp_call_of_spec _ _
                      (hBuild _ m1 _ X
                        ⟨h1, vs1, _, hb1,
                         Kissat.Proofs.Lib.arrLensOk_subset
                           (by decide : sbvaVig3BuildArrs ⊆ factorScanArrs) hlen1,
                         factorScan_carve_vig3Build h_hm1_rec, ?_⟩)
                    intro _n1 w2_2 m2 hw2_2 hm2_b
                    have hm2 := factorScan_merge_vig3Build hm2_b
                    let vs2 := vs1.set .work_stk2 w2_2
                    have hlen2 : ArrLensOk h1 factorScanArrs vs2 := by
                      intro a ha
                      by_cases h2 : a = .work_stk2
                      · subst h2; exact hw2_2.trans (hlen1 .work_stk2 ha)
                      · rw [ArrVals.get_set_ne _ h2 w2_2]; exact hlen1 a ha
                    have hm2_tie := factorScan_carve_tie hm2
                    have hret_m2 : Q (ncntd, ()) m2 := hret_orig w2_2 m2 hw2_2 hm2
                    have hdeg2_len : vs2.repr.length = 2 * h1.max_vars.toNat :=
                      hlen2 .repr (by decide)
                    have hcnt2_len : vs2.wsort.length = 2 * h1.max_vars.toNat :=
                      hlen2 .wsort (by decide)
                    have hcntd2_len : vs2.work_stk1.length = 2 * h1.max_vars.toNat :=
                      hlen2 .work_stk1 (by decide)
                    clear hm2 hm2_b
                    -- Loop 2: find `best_lit` maximizing `(vig3, deg)` among `cnt[clit] == best_c`
                    apply wp_while_state_pure (id : Tup Val [i32, i32, i32, i32] → _)
                      (fun st => ncntd.toNat - st.1.toNat)
                      (fun st => st.1.toNat ≤ ncntd.toNat ∧
                        (st.2.1 = 0xFFFFFFFF#32 ∨
                          (st.2.1.toNat ≤ init_lits.toNat ∧
                           st.2.1.toNat < 2 * h1.cur_vars.toNat)))
                    · intro J2 hJ2
                      exact hJ2 (0#32, 0xFFFFFFFF#32, 0#32, 0#32, ()) ⟨Nat.zero_le _, Or.inl rfl⟩
                    · intro J2 ⟨ci2, bl, bv, bd, ⟨⟩⟩ ⟨hci2_le, hbl_ok⟩ hrec2
                      dsimp only [id_eq] at hci2_le hbl_ok hrec2 ⊢; rw [Blocks.get]
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hci2_lt : ci2.toNat < ncntd.toNat := by bv_omega
                            have hcl2 := hws1_lt ci2.toNat hci2_lt
                            have hcl2_eq : vs2.work_stk1[ci2.toNat]'(by omega) =
                                vs1.work_stk1[ci2.toNat]?.getD 0#32 := by
                              simp [vs2, ArrVals.set, List.getElem?_eq_getElem
                                (by omega : ci2.toNat < vs1.work_stk1.length)]
                            have hcl2_lt : (vs2.work_stk1[ci2.toNat]'(by omega)).toNat <
                                2 * h1.cur_vars.toNat := by rw [hcl2_eq]; exact hcl2.2
                            apply wp_join_state_pure (id : Tup Val [i32, i32, i32] → _)
                              (fun st => st.1 = 0xFFFFFFFF#32 ∨
                                (st.1.toNat ≤ init_lits.toNat ∧
                                 st.1.toNat < 2 * h1.cur_vars.toNat))
                            · intro J2b ⟨bl', bv', bd', ⟨⟩⟩ hbl'
                              dsimp only [id_eq] at hbl' ⊢; rw [Blocks.get]
                              sym =>
                                fsteps_nogrp
                                · ftactic => bv_omega
                                · ftactic => exact ⟨by bv_omega, hbl'⟩
                            · intro J2b hJ2b
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hm2_re :
                                        (Eq (h1.At hp) ⋆ ArrSet h1 factorScanArrs vs2 ⋆ R) m2 := by
                                      have hset_id : (vs2.set .wsort vs2.wsort).set
                                          .work_stk1 vs2.work_stk1 = vs2 := by cases vs2; rfl
                                      exact hset_id ▸ factorScan_merge_tie hm2_tie
                                    refine wp_call_of_spec _ _
                                      (hEval (hp, vs2.work_stk1[ci2.toNat]'(by omega), ()) m2 _ X
                                        ⟨h1, vs2, _, hb1,
                                         Kissat.Proofs.Lib.arrLensOk_subset
                                           (by decide : sbvaVig3EvalArrs ⊆ factorScanArrs) hlen2,
                                         factorScan_carve_vig3Eval hm2_re, fun score => ?_⟩)
                                    sym => fsteps_nogrp; ftactic =>
                                    apply wp_join_state_pure (id : Tup Val [i32, i32, i32] → _)
                                      (fun st => st.1 = 0xFFFFFFFF#32 ∨
                                        (st.1.toNat ≤ init_lits.toNat ∧
                                         st.1.toNat < 2 * h1.cur_vars.toNat))
                                    · intro J2c ⟨bl'', bv'', bd'', ⟨⟩⟩ hbl''
                                      dsimp only [id_eq] at hbl'' ⊢; rw [Blocks.get]
                                      exact hJ2b (bl'', bv'', bd'', ()) hbl''
                                    · intro J2c hJ2c
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact Or.inr (hcl2_eq ▸ hcl2)
                                        · ftactic => exact Or.inr (hcl2_eq ▸ hcl2)
                                        · ftactic => exact Or.inr (hcl2_eq ▸ hcl2)
                                        · ftactic => exact hbl_ok
                                        · ftactic => exact hbl_ok
                                · ftactic => exact hbl_ok
                        · ftactic => exact hret_m2
                        · ftactic =>
                            have hbl_valid : bl.toNat ≤ init_lits.toNat ∧
                                bl.toNat < 2 * h1.cur_vars.toNat := by
                              rcases hbl_ok with rfl | hok
                              · exact absurd rfl hc
                              · exact hok
                            have hws1_l : ws1.length = 2 * h1.max_vars.toNat := hcnt1_len
                            have hnc_gt1 : 1 < ncntd.toNat := by
                              have h1_32 : (1 : BitVec 32).toNat = 1 := rfl
                              have hnot1 : ¬(ncntd.toNat ≤ (1 : BitVec 32).toNat) := by assumption
                              omega
                            -- Loop 3: clear `cnt[cntd[ci]]`
                            apply wp_while_state (id : Tup Val [i32] → _)
                              (fun st => ncntd.toNat - st.1.toNat)
                              (fun st m3 => st.1.toNat ≤ ncntd.toNat ∧
                                ∃ cnt3 : List (BitVec 32), cnt3.length = ws1.length ∧
                                  (ScanTieMem hp h1 vs2.repr cnt3 vs2.work_stk1 vs2.scratch_buf ⋆
                                    (ArrSet h1 (factorScanArrs.filter (· ∉ ScanTieArrs)) vs2 ⋆
                                      R)) m3)
                            · intro J3 hJ3
                              exact hJ3 (0#32, ()) m2 ⟨Nat.zero_le _, ws1, rfl, hm2_tie⟩
                            · intro J3 ⟨ci3, ⟨⟩⟩ m3 ⟨hci3_le, cnt3, hcnt3_len, hm3⟩ hrec3
                              dsimp only [id_eq] at hci3_le hrec3 ⊢; rw [Blocks.get]
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hci3_lt : ci3.toNat < ncntd.toNat := by bv_omega
                                    have hcl3 := (hws1_lt ci3.toNat hci3_lt).2
                                    have hcl3_eq : vs2.work_stk1[ci3.toNat]'(by omega) =
                                        vs1.work_stk1[ci3.toNat]?.getD 0#32 := by
                                      simp [vs2, ArrVals.set, List.getElem?_eq_getElem
                                        (by omega : ci3.toNat < vs1.work_stk1.length)]
                                    have hcl3_lt : (vs2.work_stk1[ci3.toNat]'(by omega)).toNat <
                                        2 * h1.cur_vars.toNat := by rw [hcl3_eq]; exact hcl3
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => bv_omega
                                      · ftactic => refine ⟨by bv_omega, _, ?_, by framecalc⟩; omega
                                · ftactic =>
                                    have hcnt_f : (cnt3.set bl.toNat best_c).length = ws1.length :=
                                      by simp [hcnt3_len]
                                    have hcntd_f :
                                        (vs2.work_stk1.set 0 bl).length = ws1_1.length := by
                                      simp [vs2, vs1, ArrVals.set]
                                    have hvs_final :
                                        ((vs2.set .wsort (cnt3.set bl.toNat best_c)).set
                                          .work_stk1 (vs2.work_stk1.set 0 bl)) =
                                        (((vs.set .arena ar1).set .wsort
                                          (cnt3.set bl.toNat best_c)).set .work_stk1
                                            (vs2.work_stk1.set 0 bl)).set .work_stk2 w2_2 := by
                                      cases vs; rfl
                                    have hlen_f : ArrLensOk h1 factorScanArrs
                                        ((((vs.set .arena ar1).set .wsort
                                          (cnt3.set bl.toNat best_c)).set .work_stk1
                                            (vs2.work_stk1.set 0 bl)).set .work_stk2 w2_2) :=
                                      hvs_final ▸
                                        Kissat.Proofs.Lib.arrLensOk_set
                                          (Kissat.Proofs.Lib.arrLensOk_set hlen2 .wsort _
                                            (hcnt_f.trans (hlen1 .wsort (by decide))))
                                          .work_stk1 _
                                          (hcntd_f.trans (hlen1 .work_stk1 (by decide)))
                                    refine hQ 1#32 ar1 (cnt3.set bl.toNat best_c)
                                      (vs2.work_stk1.set 0 bl) w2_2 ant1 _ hlen_f har_rel
                                      (by
                                        have h1_32 : (1#32 : BitVec 32).toNat = 1 := rfl
                                        have : h1.cur_vars.toNat ≠ 0 := by
                                          intro hz; exact (by assumption : ¬h1.cur_vars = 0)
                                            (BitVec.eq_of_toNat_eq (by simpa using hz))
                                        omega) ?_ ?_
                                    · intro i hi
                                      have hi0 : i = 0 := by
                                        have : (1#32 : BitVec 32).toNat = 1 := rfl; omega
                                      subst hi0
                                      have h0lt : 0 < vs2.work_stk1.length := by omega
                                      simpa [List.getElem?_set_self h0lt, h1, FullHdr.set_ant_sz]
                                        using hbl_valid
                                    · rw [← hvs_final]
                                      exact factorScan_merge_tie (by subst_vars; framecalc)

end LeanQbe.T.Examples.Vibesat.Sbva.Proofs
