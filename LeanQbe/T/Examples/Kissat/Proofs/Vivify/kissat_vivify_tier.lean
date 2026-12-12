/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_large_watches_dedup
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_watch_large_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_get_watermark
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_collect
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_sift
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_schedule
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_clause
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_tier
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.VivDecide
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.TierHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex

/-!
# WP Soundness Proof for `kissat_vivify_tier`
(`Proofs.Vivify.kissat_vivify_tier`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify

private noncomputable abbrev tLet
    {ts qs rs : List Ty} (op : OpCode ts qs) (args : Tup (Arg Val) ts)
    (k : Tup Val qs → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := ts, code := op, args := args } k

private theorem tier_clauseLoop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hGetWm : Γ.Has "kissat_get_watermark" Spec.Tiers.getWatermarkSpec)
    (hClause : Γ.Has "kissat_vivify_clause" vivClauseSpec)
    (hProp : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec)
    {F0 : CNF Nat} {hp bn budget tick_lim pRR : BitVec 64} {h0 hStart : FullHdr}
    {vsStart : ArrVals} {extStart : List (BitVec 64)}
    {vs0 : ArrVals} {ext0 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {Jret : Cont [i64, i64, i64]}
    (hpRR : pRR = h0.red_refs)
    (hinv : VivTierInv F0 hp h0 vs0 ext0 bn extStart hStart vsStart)
    (hm : (Eq (hStart.At hp) ⋆ array64 (hp - 2304#64) extStart ⋆
      ArrSet hStart vivFullArrs vsStart ⋆ R) m)
    (hJret : ∀ (rem' res' bi' : BitVec 64) (ext' : List (BitVec 64)) (h' : FullHdr)
      (vs' : ArrVals) (m' : Mem 64),
      VivTierInv F0 hp h0 vs0 ext0 bn ext' h' vs' →
      (res' = 1#64 ∨ res' = 2#64 ∨ res' = 20#64) → (res' = 20#64 → F0.Unsat) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' vivFullArrs vs' ⋆ R) m' →
      Jret (rem', res', bi', ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun J6 => Blocks.cons (fun p =>
          tLet (OpCode.cmp CmpOp.ult i64 Ty.bool rfl) (Arg.var p.2.1, Arg.var bn, ())
            fun c0 =>
          Expr.jnz (Arg.var c0.1)
            (tLet (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var p.1, Arg.imm 0#64, ())
              fun c1 =>
             Expr.jnz (Arg.var c1.1)
               (tLet (OpCode.add i64) (Arg.var hp, Arg.imm 760#64, ()) fun po =>
                Expr.load i64 (Arg.var po.1) fun oom =>
                tLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var oom, Arg.imm 0#64, ())
                  fun c2 =>
                Expr.jnz (Arg.var c2.1)
                  (tLet (OpCode.add i64) (Arg.var hp, Arg.imm 168#64, ()) fun pf =>
                   Expr.load i64 (Arg.var pf.1) fun fl =>
                   tLet (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var fl, Arg.imm 0#64, ())
                     fun c3 =>
                   Expr.jnz (Arg.var c3.1)
                     (@Expr.call Val Cont rs "kissat_get_watermark" [i64, i64] [i64]
                       (Arg.var hp, Arg.imm 5#64, ()) (fun wm =>
                      tLet (OpCode.cmp CmpOp.ule i64 Ty.bool rfl)
                        (Arg.var wm.1, Arg.var tick_lim, ()) fun c4 =>
                      Expr.jnz (Arg.var c4.1)
                        (tLet (OpCode.sub i64) (Arg.var bn, Arg.imm 1#64, ()) fun s1 =>
                         tLet (OpCode.sub i64) (Arg.var s1.1, Arg.var p.2.1, ()) fun s2 =>
                         tLet (OpCode.mul i64) (Arg.var s2.1, Arg.imm 4#64, ()) fun o =>
                         tLet (OpCode.add i64) (Arg.var pRR, Arg.var o.1, ()) fun pa =>
                         Expr.load i32 (Arg.var pa.1) fun cr =>
                         tLet (OpCode.sub i64) (Arg.var p.1, Arg.imm 1#64, ()) fun rem1 =>
                         @Expr.call Val Cont rs "kissat_vivify_clause" [i64, i32] [i64]
                           (Arg.var hp, Arg.var cr, ()) (fun vc =>
                         tLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                           (Arg.var vc.1, Arg.imm 20#64, ()) fun c20 =>
                         Expr.jnz (Arg.var c20.1)
                           (Expr.jump Jret (Arg.var rem1.1, Arg.imm 20#64, Arg.var p.2.1, ()))
                           (tLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                              (Arg.var vc.1, Arg.imm 2#64, ()) fun c2b =>
                            Expr.jnz (Arg.var c2b.1)
                              (Expr.jump Jret (Arg.var rem1.1, Arg.imm 1#64, Arg.var p.2.1, ()))
                              (Expr.group (sig := [[i64]])
                                (fun _ => Blocks.cons (fun _ =>
                                  tLet (OpCode.add i64) (Arg.var p.2.1, Arg.imm 1#64, ())
                                    fun nbi =>
                                  Expr.jump J6.1 (Arg.var rem1.1, Arg.var nbi.1, ())) Blocks.nil)
                                (fun J7 =>
                                  tLet (OpCode.add i64) (Arg.var hp, Arg.imm 160#64, ()) fun pl =>
                                  Expr.load i64 (Arg.var pl.1) fun cl =>
                                  tLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                                    (Arg.var cl, Arg.imm 0#64, ()) fun ccl =>
                                  Expr.jnz (Arg.var ccl.1)
                                    (tLet (OpCode.add i64) (Arg.var hp, Arg.imm 152#64, ())
                                       fun pp =>
                                     Expr.load i64 (Arg.var pp.1) fun prop =>
                                     tLet (OpCode.add i64) (Arg.var hp, Arg.imm 144#64, ())
                                       fun pt =>
                                     Expr.load i64 (Arg.var pt.1) fun tend =>
                                     tLet (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
                                       (Arg.var prop, Arg.var tend, ()) fun cpr =>
                                     Expr.jnz (Arg.var cpr.1)
                                       (@Expr.call Val Cont rs "kissat_propagate_ignore"
                                          [i64, i64] [i64]
                                          (Arg.var hp, Arg.imm 0xFFFFFFFF#64, ()) (fun pr =>
                                        tLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                                          (Arg.var pr.1, Arg.imm 1#64, ()) fun c1p =>
                                        Expr.jnz (Arg.var c1p.1)
                                          (tLet (OpCode.add i64) (Arg.var hp, Arg.imm 1024#64, ())
                                             fun pi =>
                                           @Expr.store Val Cont rs i64 (Arg.imm 1#64)
                                             (Arg.var pi.1)
                                             (Expr.jump Jret
                                               (Arg.var rem1.1, Arg.imm 20#64, Arg.var p.2.1, ())))
                                          (tLet (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                                             (Arg.var pr.1, Arg.imm 2#64, ()) fun c2p =>
                                           Expr.jnz (Arg.var c2p.1)
                                             (Expr.jump Jret
                                               (Arg.var rem1.1, Arg.imm 1#64, Arg.var p.2.1, ()))
                                             (Expr.jump J7.1 (Arg.imm 1#64, ())))) .auto)
                                       (Expr.jump J7.1 (Arg.imm 1#64, ())))
                                    (Expr.jump J7.1 (Arg.imm 1#64, ())))))) .auto)
                        (Expr.jump Jret (Arg.var p.1, Arg.imm 1#64, Arg.var p.2.1, ()))) .auto)
                     (Expr.jump Jret (Arg.var p.1, Arg.imm 1#64, Arg.var p.2.1, ())))
                  (Expr.jump Jret (Arg.var p.1, Arg.imm 1#64, Arg.var p.2.1, ())))
               (Expr.jump Jret (Arg.var p.1, Arg.imm 1#64, Arg.var p.2.1, ())))
            (Expr.jump Jret (Arg.var p.1, Arg.imm 1#64, Arg.var p.2.1, ()))) Blocks.nil)
        (fun J6 => Expr.jump J6.1 (Arg.var budget, Arg.imm 0#64, ()))) m := by
  let St := BitVec 64 × BitVec 64 × List (BitVec 64) × FullHdr × ArrVals
  let Inv : St → Mem 64 → Prop := fun st ml =>
    VivTierInv F0 hp h0 vs0 ext0 bn st.2.2.1 st.2.2.2.1 st.2.2.2.2 ∧
      (Eq (st.2.2.2.1.At hp) ⋆ array64 (hp - 2304#64) st.2.2.1 ⋆
        ArrSet st.2.2.2.1 vivFullArrs st.2.2.2.2 ⋆ R) ml
  refine wp_while_state (ts := [i64, i64]) (α := St)
    (fun st => (st.1, st.2.1, ())) (fun st => bn.toNat - st.2.1.toNat) Inv ?_ ?_
  · intro _ hL
    sym =>
      fsteps_nogrp
      ftactic => exact hL (budget, 0#64, extStart, hStart, vsStart) m ⟨hinv, hm⟩
  · intro _ ⟨rem, bi, ext1, h1, vs1⟩ m1 ⟨hinv1, hm1⟩ hL
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hbi_nat : bi.toNat < bn.toNat := by assumption
          have hrc_lt : h1.red_cap.toNat < 2 * dimacsBound := hinv1.cap.red_cap_lt
          unfold dimacsBound at hrc_lt
          have hbn_le : bn.toNat ≤ h1.red_cap.toNat := hinv1.bn_le
          have hbi1_lt : bi.toNat + 1 < 2 ^ 64 := by omega
          refine viv_tier_getWm_call hGetWm hinv1 hm1 _ ?_
          intro wm ext2 m2 hinv2 hm2
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hrr_eq : h1.red_refs = pRR :=
                  (congrArg FullHdrCfg.red_refs hinv2.cfg).trans hpRR.symm
                have hrr_len : vs1.red_refs.length = h1.red_cap.toNat := by
                  have := hinv2.lens .red_refs (by decide)
                  dsimp only [ArrVals.get, expectedArrLen] at this
                  exact this
                have hidx_lt : (bn - 1#64 - bi).toNat < vs1.red_refs.length := by
                  have hb1 := Lib.BvIndex.bv64_sub1_toNat (a := bn) (by omega)
                  rw [Lib.BvIndex.bv64_sub_toNat (by rw [hb1]; omega), hb1]; omega
                have hm2_rr := viv_carve_x (sub := [.red_refs]) (by decide)
                  vivFullArrs_nodup (by decide) hm2
                simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hm2_rr
                rw [hrr_eq] at hm2_rr
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    clear hm2_rr
                    have hcr_idx : bn.toNat - (bi.toNat + 1) < bn.toNat := by omega
                    have hidx2 : bn.toNat - (bi.toNat + 1) < vs1.red_refs.length := by omega
                    have hcr_mem :
                        (vs1.red_refs[bn.toNat - (bi.toNat + 1)]'hidx2).toNat ∈
                          arenaClauseRefs vs1.arena h1.arena_len.toNat := by
                      have hmem := hinv2.rr_in (bn.toNat - (bi.toNat + 1)) hcr_idx
                      rwa [List.getElem?_eq_getElem hidx2, Option.getD_some] at hmem
                    refine viv_tier_clause_call hClause hinv2
                      (by assumption : h1.oom = 0#64) hcr_mem hm2 _ ?_
                    intro vc ext3 h3 vs3 m3 hinv3 hvc huns3 hm3
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hJret (rem - 1#64) 20#64 bi ext3 h3 vs3 m3 hinv3
                            (Or.inr (Or.inr rfl))
                            (fun _ => huns3 (by assumption)) hm3
                      · ftactic =>
                          exact hJret (rem - 1#64) 1#64 bi ext3 h3 vs3 m3 hinv3
                            (Or.inl rfl) (fun h => by cases h) hm3
                      · ftactic =>
                          let St7 := BitVec 64 × List (BitVec 64) × FullHdr × ArrVals
                          let Inv7 : St7 → Mem 64 → Prop := fun (_, ext4, h4, vs4) m4 =>
                            VivTierInv F0 hp h0 vs0 ext0 bn ext4 h4 vs4 ∧
                              (Eq (h4.At hp) ⋆ array64 (hp - 2304#64) ext4 ⋆
                                ArrSet h4 vivFullArrs vs4 ⋆ R) m4
                          refine wp_join_state (ts := [i64]) (α := St7)
                            (fun st => (st.1, ())) Inv7 ?_ ?_
                          · intro _ (_, ext4, h4, vs4) m4 ⟨hinv4, hm4⟩
                            rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine hL (rem - 1#64, bi + 1#64, ext4, h4, vs4) m4
                                  (by dsimp only; rw [Lib.BvIndex.bv64_add1_toNat hbi1_lt]; omega)
                                  ⟨hinv4, hm4⟩
                          · intro _ hJ7
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hl3 : h3.cur_level = 0#64 := by assumption
                                  refine viv_tier_prop_call hProp hinv3 hl3 hm3 _ ?_
                                  intro pr ext4 h4 vs4 m4 hinv4 hpr_u hm4
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        rename_i m4i hm4i
                                        obtain ⟨hinv4i, huns4⟩ := hpr_u (by assumption)
                                        have hcfg4i : h4.CfgEq (h4.set_inconsistent 1#64) := by
                                          cases h4; rfl
                                        rw [ArrSet.congr_hdr hcfg4i] at hm4i
                                        exact hJret (rem - 1#64) 20#64 bi ext4
                                          (h4.set_inconsistent 1#64) vs4 m4i hinv4i
                                          (Or.inr (Or.inr rfl)) (fun _ => huns4)
                                          (by framecalc using hm4i)
                                    · ftactic =>
                                        exact hJret (rem - 1#64) 1#64 bi ext4 h4 vs4 m4 hinv4
                                          (Or.inl rfl) (fun h => by cases h) hm4
                                    · ftactic => exact hJ7 (1#64, ext4, h4, vs4) m4 ⟨hinv4, hm4⟩
                              · ftactic => exact hJ7 (1#64, ext3, h3, vs3) m3 ⟨hinv3, hm3⟩
                              · ftactic => exact hJ7 (1#64, ext3, h3, vs3) m3 ⟨hinv3, hm3⟩
            · ftactic =>
                exact hJret rem 1#64 bi ext2 h1 vs1 m2 hinv2 (Or.inl rfl)
                  (fun h => by cases h) hm2
      · ftactic =>
          exact hJret rem 1#64 bi ext1 h1 vs1 m1 hinv1 (Or.inl rfl) (fun h => by cases h) hm1
      · ftactic =>
          exact hJret rem 1#64 bi ext1 h1 vs1 m1 hinv1 (Or.inl rfl) (fun h => by cases h) hm1
      · ftactic =>
          exact hJret rem 1#64 bi ext1 h1 vs1 m1 hinv1 (Or.inl rfl) (fun h => by cases h) hm1
      · ftactic =>
          exact hJret rem 1#64 bi ext1 h1 vs1 m1 hinv1 (Or.inl rfl) (fun h => by cases h) hm1

/-- WP soundness proof for `kissat_vivify_tier` against `vivifyTierSpec`. -/
public theorem kissat_vivify_tier_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hFlushDedup : Γ.Has "kissat_flush_large_watches_dedup" flushLargeWatchesDedupSpec)
    (hCollect : Γ.Has "kissat_vivify_collect" vivCollectSpec)
    (hWatchLarge : Γ.Has "kissat_watch_large_clauses" watchLargeClausesSpec)
    (hSortSift : Γ.Has "kissat_vivify_sort_sift" vivSortSiftSpec)
    (hSortSched : Γ.Has "kissat_vivify_sort_schedule" vivSortScheduleSpec)
    (hGetWm : Γ.Has "kissat_get_watermark" Spec.Tiers.getWatermarkSpec)
    (hClause : Γ.Has "kissat_vivify_clause" vivClauseSpec)
    (hPropIgn : Γ.Has "kissat_propagate_ignore" vivPropIgnoreSpec) :
    ∀ a m Q X, vivifyTierSpec a m Q X →
      Func.wp Γ kissat_vivify_tier_body a m Q X := by
  rintro ⟨hp, tier_mode, budget, tick_lim, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, ext, h, vs, R, hm6, hdb, hcb, hlen, hw, hnd, _, hlm, hmrk, hdm, hm, hQ⟩
  unfold Func.wp kissat_vivify_tier_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ 1#64 ext h vs m rfl hm6 (vivM6Rel_refl ext) hdb hlen ⟨F_cur, hw⟩ hnd hlm hmrk
          hdm id rfl (fun hb => absurd ‹_› hb) (Nat.le_refl _) rfl rfl rfl rfl rfl rfl id
          (fun _ _ => rfl) rfl (Or.inl rfl) (fun h20 => by cases h20) hm
    · ftactic =>
        have hQ_post : VivTierPost F0 hp h vs ext budget R Q := hQ
        refine wp_join_group (ts := [])
          (fun () m1 => ∃ h1 vs1,
            h.CfgEq h1 ∧ DenseHdrBounds h1 ∧ VivCapBounds h1 ∧ ArrLensOk h1 vivFullArrs vs1 ∧
            CoreWitnessInv F0 F_cur h1 vs1 ∧ ArenaVarsNodup h1.arena_len.toNat vs1.arena ∧
            VivLitMarksClear h1.max_vars.toNat vs1.lit_mark ∧
            VivMrkZero h1.max_vars.toNat vs1.mark ∧ h1.dense_mode = 0#64 ∧
            h1.cur_level = 0#64 ∧ h1.probing = h.probing ∧ h1.fuel = h.fuel ∧
            h1.arena_len = h.arena_len ∧ h1.first_reducible = h.first_reducible ∧
            h1.tmp_len = h.tmp_len ∧
            h1.min_clr_len = h.min_clr_len ∧ h1.extend_len = h.extend_len ∧
            vs1.arena = vs.arena ∧ vs1.glue_used[23]? = vs.glue_used[23]? ∧
            (∀ a, a ∉ vivFullArrs → vs1 a = vs a) ∧
            (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h1 vivFullArrs vs1 ⋆ R) m1)
          (fun _ () m1 ⟨h1, vs1, hcfg1, hdb1, hcb1, hlen1, hw1, hnd1, hlm1, hmrk1, hdm1, hcl1,
              hpr1, hfl1, hal1, hfr1, htl1, hmcl1, hext1, har1, hgu1, hun1, hm1⟩ => by
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i m1p hm1p
                clear hm1
                let h2 := h1.set_probing 1#64
                have hcfg12 : h1.CfgEq h2 := by cases h1; rfl
                have hdb2 : DenseHdrBounds h2 :=
                  { max_vars_lt := hdb1.max_vars_lt, arena_cap_lt := hdb1.arena_cap_lt
                    wcap_lt := hdb1.wcap_lt, cur_vars_le := hdb1.cur_vars_le
                    arena_len_le := hdb1.arena_len_le, wlen_le := hdb1.wlen_le
                    trail_end_le := hdb1.trail_end_le, propagated_le := hdb1.propagated_le }
                have hw2 : CoreWitnessInv F0 F_cur h2 vs1 :=
                  viv_core_congr hw1 rfl rfl rfl rfl rfl rfl rfl
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl
                have hm1p' : (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
                    ArrSet h2 vivFullArrs vs1 ⋆ R) m1p := by
                  rw [← ArrSet.congr_hdr hcfg12]; framecalc using hm1p
                clear hm1p
                have hcfg02 : h.CfgEq h2 := FullHdr.CfgEq.trans hcfg1 hcfg12
                refine viv_tier_flush_dedup_call hFlushDedup hcfg02 hm6 hdb2
                  (viv_capBounds_of_cfgEq hcfg12 hcb1) (viv_arrLensOk_of_cfgEq hcfg12 hlen1) hw2
                  hnd1 hlm1 hmrk1 hdm1 hcl1 rfl
                  (by show h1.fuel.toNat ≤ _; rw [hfl1]; exact Nat.le_refl _)
                  htl1 hmcl1 hext1 hal1 hfr1
                  (by show arenaClauseRefs vs1.arena h1.arena_len.toNat = _; rw [hal1, har1])
                  hun1 hgu1 hm1p' _ ?_
                intro h3 vs3 m3 hpre3 hm3
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine viv_tier_collect_call hCollect hpre3 hm3 _ ?_
                    intro bn h4 vs4 m4 hpre4 huns_inc hm4
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hinc4 : h4.inconsistent ≠ 0#64 := by assumption
                          have huns4 : F0.Unsat := huns_inc hinc4
                          refine viv_tier_watch_large_call hWatchLarge hpre4 (bn_out := 0#64)
                            (Nat.zero_le _) (fun _ hk => by simp at hk) hm4 _ ?_
                          intro h5 vs5 m5 hinv5 hcl5 hm5
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i m5p hm5p
                              rw [hpr1] at hm5p
                              exact viv_tier_restore_probing_ret hinv5 hcl5 (Or.inr (Or.inr rfl))
                                (fun _ => huns4) hQ_post (by framecalc using hm5p)
                      · ftactic =>
                          refine viv_tier_watch_large_call hWatchLarge hpre4 (bn_out := 0#64)
                            (Nat.zero_le _) (fun _ hk => by simp at hk) hm4 _ ?_
                          intro h5 vs5 m5 hinv5 hcl5 hm5
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i m5p hm5p
                              rw [hpr1] at hm5p
                              exact viv_tier_restore_probing_ret hinv5 hcl5 (Or.inr (Or.inl rfl))
                                (fun h => by cases h) hQ_post (by framecalc using hm5p)
                      · ftactic =>
                          have hinc0 : h4.inconsistent = 0#64 := by assumption
                          have hoom0 : h4.oom = 0#64 := by assumption
                          refine wp_join_state1 (t := .bool) (α := Bool) id
                            (fun _ mt => mt = m4) ?_ (fun _ _ => by
                              sym =>
                                fsteps_nogrp
                                all_goals ftactic => rfl)
                          intro _ do_sort mt hmt; subst mt
                          rw [Blocks.get_here]; dsimp only
                          let InvS : ArrVals → Mem 64 → Prop := fun vsS mS =>
                            VivTierPreInv F0 hp h vs ext bn h4 vsS ∧
                              (Eq (h4.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
                                ArrSet h4 vivFullArrs vsS ⋆ R) mS
                          refine wp_join_state0 (α := ArrVals) InvS ?_ (fun _ hJs => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine wp_join_state0 (α := ArrVals) InvS
                                    (fun _ vsS mS ⟨hpreS, hmS⟩ => by
                                      rw [Blocks.get_here]; exact hJs vsS mS ⟨hpreS, hmS⟩)
                                    (fun _ hJsi => by
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            refine viv_tier_sortSift_call hSortSift hpre4
                                              hinc0 hoom0 hm4 _ ?_
                                            intro vsS mS hpreS hmS
                                            sym =>
                                              fsteps_nogrp
                                              ftactic => exact hJsi vsS mS ⟨hpreS, hmS⟩
                                        · ftactic =>
                                            refine viv_tier_sortSched_call hSortSched hpre4
                                              hinc0 hoom0 hm4 _ ?_
                                            intro vsS mS hpreS hmS
                                            sym =>
                                              fsteps_nogrp
                                              ftactic => exact hJsi vsS mS ⟨hpreS, hmS⟩)
                              · ftactic => exact hJs vs4 m4 ⟨hpre4, hm4⟩)
                          intro _ vs5 m5 ⟨hpre5, hm5⟩
                          rw [Blocks.get_here]
                          refine viv_tier_watch_large_call hWatchLarge hpre5 (bn_out := bn)
                            hpre5.bn_le (hpre5.rr_in hinc0 hoom0) hm5 _ ?_
                          intro h6 vs6 m6 hinv6 hcl6 hm6
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                rename_i m6p hm6p
                                rw [hpr1] at hm6p
                                exact viv_tier_restore_probing_ret hinv6 hcl6
                                  (Or.inr (Or.inl rfl)) (fun h => by cases h) hQ_post
                                  (by framecalc using hm6p)
                            · ftactic =>
                                let St5 := BitVec 64 × BitVec 64 × BitVec 64 ×
                                  List (BitVec 64) × FullHdr × ArrVals
                                let Inv5 : St5 → Mem 64 → Prop := fun st mk =>
                                  VivTierInv F0 hp h vs ext bn st.2.2.2.1 st.2.2.2.2.1
                                    st.2.2.2.2.2 ∧
                                  (st.2.1 = 1#64 ∨ st.2.1 = 2#64 ∨ st.2.1 = 20#64) ∧
                                  (st.2.1 = 20#64 → F0.Unsat) ∧
                                  (Eq (st.2.2.2.2.1.At hp) ⋆
                                    array64 (hp - 2304#64) st.2.2.2.1 ⋆
                                    ArrSet st.2.2.2.2.1 vivFullArrs st.2.2.2.2.2 ⋆ R) mk
                                refine wp_join_state (ts := [i64, i64, i64]) (α := St5)
                                  (fun st => (st.1, st.2.1, st.2.2.1, ())) Inv5 ?_ ?_
                                · intro _ ⟨_remf, resf, bi_f, extf, hf, vsf⟩ mf
                                    ⟨hinvf, hresf, hunsf, hmf⟩
                                  rw [Blocks.get_here]; dsimp only
                                  let InvBt : FullHdr × ArrVals → Mem 64 → Prop :=
                                    fun (h7, vs7) m7 =>
                                      VivTierInv F0 hp h vs ext bn extf h7 vs7 ∧
                                      h7.cur_level = 0#64 ∧
                                      (Eq (h7.At hp) ⋆ array64 (hp - 2304#64) extf ⋆
                                        ArrSet h7 vivFullArrs vs7 ⋆ R) m7
                                  refine wp_join_state0 (α := FullHdr × ArrVals) InvBt ?_ ?_
                                  · intro _ (h7, vs7) m7 ⟨hinv7, hcl7, hm7⟩
                                    rw [Blocks.get_here]
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        rename_i m_end hm_end
                                        rw [hpr1] at hm_end
                                        exact viv_tier_set_res_sz_probing (bi := bi_f) hinv7
                                          hcl7 hresf hunsf hQ_post (by framecalc using hm_end)
                                  · intro _ hJbt
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hne_f : hf.cur_level ≠ 0#64 := by
                                            assumption
                                          obtain ⟨F_cf, hwf⟩ := hinvf.core
                                          refine viv_tier_bt0_call hBt hinvf.bounds hinvf.cap
                                            hinvf.lens hwf hinvf.nodup hinvf.lm hinvf.mrk
                                            hinvf.dm hne_f hmf _ ?_
                                          intro h7 vs7 m7 hc7 hdb7 hcb7 hlen7 hw7 hnd7 hlm7 hmrk7
                                            hdm7 hcl7 hpr7 hfl7 hal7 hfr7 htl7 hmcl7 hext7 _ hdw7
                                            har7 hrr7 hgu7 hun7 hm7
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              exact hJbt (h7, vs7) m7
                                                ⟨viv_tier_of_bt0 hinvf hc7 hdb7 hcb7 hlen7 hw7
                                                  hcl7 hnd7 hlm7 hmrk7 hdm7 hpr7 hfl7 hal7 hfr7
                                                  htl7 hmcl7 hext7 hdw7 har7 hrr7 hgu7 hun7,
                                                  hcl7, hm7⟩
                                      · ftactic =>
                                          exact hJbt (hf, vsf) mf
                                            ⟨hinvf, by assumption, hmf⟩
                                · intro _ hJ5
                                  exact tier_clauseLoop_wp hGetWm hClause hPropIgn
                                    (pRR := h3.red_refs) (congrArg FullHdrCfg.red_refs hpre3.cfg)
                                    hinv6 hm6
                                    fun remf resf bi_f extf hf vsf mf hinvf hresf hunsf hmf =>
                                      hJ5 (remf, resf, bi_f, extf, hf, vsf) mf
                                        ⟨hinvf, hresf, hunsf, hmf⟩)
          (fun _ hJ1 => by
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine viv_tier_bt0_call hBt hdb hcb hlen hw hnd hlm hmrk hdm ‹_› hm _ ?_
                  intro h1 vs1 m1 hc1 hdb1 hcb1 hlen1 hw1 hnd1 hlm1 hmrk1 hdm1 hcl1 hpr1 hfl1
                    hal1 hfr1 htl1 hmcl1 hext1 _ _ har1 _ hgu1 hun1 hm1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨h1, vs1, hc1, hdb1, hcb1, hlen1, hw1, hnd1, hlm1, hmrk1, hdm1, hcl1,
                        hpr1, hfl1, hal1, hfr1, htl1, hmcl1, hext1, har1, by rw [hgu1], hun1, hm1⟩
              · ftactic =>
                  exact ⟨h, vs, rfl, hdb, hcb, hlen, hw, hnd, hlm, hmrk, hdm, ‹_›, rfl, rfl,
                    rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ _ => rfl), hm⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
