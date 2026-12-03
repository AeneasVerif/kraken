/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Examples.Kissat.Spec.Substitute.kissat_substitute
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas

/-!
# Canonical FrameCalc WP Proof for `kissat_substitute`
(`Proofs.Substitute.kissat_substitute`)

Proves `kissat_substitute_wp_framed` against `substituteSpecWith F` and specializes
`F := substEmpFrame` to `kissat_substitute_wp` against `substituteSpec`
(`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

private theorem sub_wp_call {Γ : Env} {rs ps rets : List Ty} {Q : Post rs} {X : XPost}
    {f : String} {args : Tup (Arg Val) ps} {k : Tup Val rets → Expr Val Cont rs}
    {m : Mem 64} {S : Spec ps rets}
    (hf : Γ.Has f S) (hcall : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hf (vals args) m _ X hcall,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private structure SubstLoopState (HFr : FullHdr → FullHdr → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (F0 : CNF Nat) (hp : BitVec 64) (h0 : FullHdr)
    (ext0 : List (BitVec 64)) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  extRel : ExtRel ext0 ext
  fr : HFr h0 h
  hb : SubstHdrBounds h
  len : ArrLensOk h substArrs vs
  inv : SubstSparseInv F0 h vs
  wat : DenseWatchLargeOk h vs
  cl0 : h.cur_level = 0#64
  fuel : h.fuel.toNat ≤ h0.fuel.toNat

private theorem substM6_focus {F : SubstExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstM6Mem hp h ext substArrs vs ⋆ F hp h ⋆ R) m) :
    (SubstMem hp h substArrs vs ⋆ F hp h ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m := by
  unfold SubstM6Mem at hm; unfold SubstMem; framecalc using hm

private theorem substM6_unfocus {F : SubstExtraFrame} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstMem hp h substArrs vs ⋆ F hp h ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m) :
    (SubstM6Mem hp h ext substArrs vs ⋆ F hp h ⋆ R) m := by
  unfold SubstMem at hm; unfold SubstM6Mem; framecalc using hm

private theorem substSparseInvW_after_prop {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h5 h6 : FullHdr} {vs5 vs6 : ArrVals}
    (hfr : DenseHdrFrame h5 h6) (hsp5 : SubstSparseInvW F0 F_cur h5 vs5)
    (hw6 : CoreWitnessInv F0 F_cur h6 vs6) (hdm6 : h6.dense_mode = 0#64)
    (hal6 : h6.arena_len = h5.arena_len)
    (hperm6 : ArenaPermEq h5.arena_len.toNat vs5.arena vs6.arena)
    (hlm6 : vs6.lit_mark = vs5.lit_mark) (hll6 : vs6.last_learned = vs5.last_learned) :
    SubstSparseInvW F0 F_cur h6 vs6 := by
  have hmv : h6.max_vars = h5.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  exact
    ⟨hw6,
     fun x hx => by rw [hlm6]; exact hsp5.lit_mark_zero x (by rw [← hmv]; exact hx),
     by rw [hal6]; exact arenaPermEq_pres_nodup hperm6 hsp5.arena_nodup,
     by rw [hal6, hll6]; exact arenaPermEq_pres_lastLearned hperm6 hsp5.last_learned,
     hdm6⟩

/-- Framed `substArrs` + `M6HdrExt` WP proof for `kissat_substitute`. -/
public theorem kissat_substitute_wp_framed (F : SubstExtraFrame) (Γ : Env)
    (HFr : FullHdr → FullHdr → Prop) (hHFr : SubstHFrOps HFr)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop) (hExt : SubstExtRelOps ExtRel)
    (hBacktrack : Γ.Has "kissat_backtrack" (backtrackSpecWith F HFr))
    (hTarjan : Γ.Has "kissat_determine_representatives" (tarjanSccCallSpecWith F HFr))
    (hElimVars : Γ.Has "kissat_substitute_eliminate_vars"
      (substElimVarsCallSpecWith F HFr ExtRel))
    (hRewriteBins : Γ.Has "kissat_substitute_binaries" (substBinsCallSpecWith F HFr))
    (hRewriteAr : Γ.Has "kissat_substitute_clauses" (substClausesCallSpecWith F HFr))
    (hSweep : Γ.Has "kissat_sparse_collect" (sparseCollectSpecWith F HFr))
    (hProp : Γ.Has "kissat_search_propagate" (propSearchSpecWith substArrs F ExtRel)) :
    ∀ args m Q X, substituteSpecWith F HFr ExtRel args m Q X →
      Func.wp Γ kissat_substitute_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hlen0, hinv0, hwat0, hm0, hQ⟩
  unfold Func.wp kissat_substitute_body
  have hm0' : (Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h0 substArrs vs0 ⋆
      F hp h0 ⋆ R) m := by
    unfold SubstM6Mem at hm0; framecalc using hm0
  refine wp_join0
    (fun m1 => ∃ h1 vs1, SubstLoopState HFr ExtRel F0 hp h0 ext0 h1 ext0 vs1 ∧
      (SubstM6Mem hp h1 ext0 substArrs vs1 ⋆ F hp h1 ⋆ R) m1)
    (fun _ m1 ⟨h1, vs1, hs1, hm1⟩ => ?_) (fun _ hJbt => ?_)
  · -- After `if (h->cur_level != 0) kissat_backtrack(h, 0);`
    rw [Blocks.get_here]
    have hm1' : (Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆ ArrSet h1 substArrs vs1 ⋆
        F hp h1 ⋆ R) m1 := by
      unfold SubstM6Mem at hm1; framecalc using hm1
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hQ 1#64 h1 ext0 vs1 m1 hs1.m6 hs1.extRel hs1.fr hs1.hb hs1.len hs1.inv
            (fun _ => hs1.wat) hs1.cl0 hs1.fuel (Or.inl rfl) (fun h => by cases h) hm1
      · ftactic =>
          exact hQ 1#64 h1 ext0 vs1 m1 hs1.m6 hs1.extRel hs1.fr hs1.hb hs1.len hs1.inv
            (fun _ => hs1.wat) hs1.cl0 hs1.fuel (Or.inl rfl) (fun h => by cases h) hm1
      · ftactic =>
          clear hm1'
          -- Outer loop with break: `while (round < 2 && h->inconsistent == 0 && h->oom == 0)`
          refine wp_join_group (ts := [i64])
            (fun (_, ()) mb => ∃ hb_s extb vsb, SubstLoopState HFr ExtRel F0 hp h0 ext0 hb_s extb
                vsb ∧ (SubstM6Mem hp hb_s extb substArrs vsb ⋆ F hp hb_s ⋆ R) mb)
            (fun _ ⟨_, ⟨⟩⟩ mb ⟨hb_s, extb, vsb, hsb, hmb⟩ => by
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hQ 1#64 hb_s extb vsb mb hsb.m6 hsb.extRel hsb.fr hsb.hb hsb.len hsb.inv
                    (fun _ => hsb.wat) hsb.cl0 hsb.fuel (Or.inl rfl) (fun h => by cases h) hmb)
            (fun _ hBrk => ?_)
          refine wp_loop_inv (ts := [i64])
            (fun (round, ()) ml => round.toNat ≤ 2 ∧
              ∃ hl extl vsl, SubstLoopState HFr ExtRel F0 hp h0 ext0 hl extl vsl ∧
                (SubstM6Mem hp hl extl substArrs vsl ⋆ F hp hl ⋆ R) ml)
            (fun (round, ()) _ => 2 - round.toNat) ?_ ?_
          · intro _ hLp
            sym =>
              fsteps_nogrp
              ftactic => exact ⟨h1, ext0, vs1, hs1, hm1⟩
          rintro _ ⟨round, ⟨⟩⟩ ml ⟨hr_le, hl, extl, vsl, hsl, hml⟩ hLp
          rw [Blocks.get_here]; dsimp only
          have hml' : (Eq (hl.At hp) ⋆ array64 (hp - 2304#64) extl ⋆ ArrSet hl substArrs vsl ⋆
              F hp hl ⋆ R) ml := by
            unfold SubstM6Mem at hml; framecalc using hml
          sym =>
            fsteps_nogrp
            · ftactic =>
                -- Loop body: `round < 2 && hl.inconsistent == 0 && hl.oom == 0`
                have hr_lt : round.toNat < 2 := by assumption
                have hr1 : (round + 1).toNat = round.toNat + 1 := bv64_add1_toNat (by omega)
                obtain ⟨F_cur, hspw⟩ := hsl.inv
                -- Call 1: `kissat_determine_representatives(h)`
                refine sub_wp_call hTarjan ?_
                dsimp only [vals, Arg.val]
                refine ⟨F0, F_cur, hl, vsl, array64 (hp - 2304#64) extl ⋆ R,
                  hsl.hb, hsl.len, hspw, hsl.wat, hsl.cl0, substM6_focus hml, ?_⟩
                intro ucnt h2 vs2 m2 hfr2 hb2 hlen2 hspw2 hwat2 hcl02 hfl2 huc_le hus2 hrepr2
                  hm2_f
                have hfr02 : HFr h0 h2 := hHFr.trans hsl.fr hfr2
                have hfl02 : h2.fuel.toNat ≤ h0.fuel.toNat := by rw [hfl2]; exact hsl.fuel
                have hm2 := substM6_unfocus hm2_f
                have hm2' : (Eq (h2.At hp) ⋆ array64 (hp - 2304#64) extl ⋆
                    ArrSet h2 substArrs vs2 ⋆ F hp h2 ⋆ R) m2 := by
                  unfold SubstM6Mem at hm2; framecalc using hm2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hinc2 : h2.inconsistent ≠ 0#64 := by assumption
                      exact hQ 20#64 h2 extl vs2 m2 hsl.m6 hsl.extRel hfr02 hb2 hlen2
                        ⟨F_cur, hspw2⟩ (fun h => by cases h) hcl02 hfl02 (Or.inr rfl)
                        (fun _ => hspw2.witness.ext_sound.2
                          (hspw2.witness.inconsistent_sound hinc2)) hm2
                  · ftactic =>
                      have hinc2z : h2.inconsistent = 0#64 := by assumption
                      have hmv2 : h2.max_vars = hl.max_vars :=
                        congrArg FullHdrCfg.max_vars (hHFr.cfg hfr2)
                      -- Call 2: `kissat_substitute_eliminate_vars(h, ucnt)`
                      refine sub_wp_call hElimVars ?_
                      dsimp only [vals, Arg.val]
                      refine ⟨F0, F_cur, h2, extl, vs2, R, hsl.m6, hb2, hlen2, hspw2, hwat2, hcl02,
                        hrepr2 hinc2z, by rw [hmv2]; exact huc_le, hus2, hm2, ?_⟩
                      intro ok3 h3 ext3 vs3 m3 hm63 hext3 hfr3 hb3 hlen3 hspw3 hwat3 hcl03 hfl3
                        hrepr3 hfail3 hm3
                      have hext03 := hExt.trans hsl.extRel hext3
                      have hfr03 := hHFr.trans hfr02 hfr3
                      have hfl03 : h3.fuel.toNat ≤ h0.fuel.toNat := Nat.le_trans hfl3 hfl02
                      have hs3 : SubstLoopState HFr ExtRel F0 hp h0 ext0 h3 ext3 vs3 :=
                        ⟨hm63, hext03, hfr03, hb3, hlen3, ⟨F_cur, hspw3⟩, hwat3, hcl03, hfl03⟩
                      cases ok3
                      · sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hQ 20#64 h3 ext3 vs3 m3 hm63 hext03 hfr03 hb3 hlen3
                              ⟨F_cur, hspw3⟩ (fun h => by cases h) hcl03 hfl03 (Or.inr rfl)
                              (fun _ => hfail3 rfl) hm3
                      · sym =>
                          fsteps_nogrp
                          ftactic =>
                            -- `if (ucnt == 0 && h->subst_cnt == before) { break; }`
                            refine wp_join0 (fun mc => mc = m3)
                              (fun _ mc hmc => ?_) (fun _ hJc => ?_)
                            · subst hmc; rw [Blocks.get_here]
                              -- Call 3: `kissat_substitute_binaries(h)`
                              refine sub_wp_call hRewriteBins ?_
                              dsimp only [vals, Arg.val]
                              refine ⟨F0, F_cur, h3, vs3, array64 (hp - 2304#64) ext3 ⋆ R,
                                hb3, hlen3, hspw3, denseWatchLargeOk_set_oom hwat3, hcl03, hrepr3,
                                substM6_focus hm3, ?_⟩
                              intro ok4 h4 vs4 m4 hfr4 hb4 hlen4 hspw4 hwat4 hcl04 hfl4 hrepr4
                                hfail4 hm4_f
                              have hfr04 := hHFr.trans hfr03 hfr4
                              have hfl04 : h4.fuel.toNat ≤ h0.fuel.toNat := by
                                rw [hfl4]; exact hfl03
                              have hm4 := substM6_unfocus hm4_f
                              have hm4' : (Eq (h4.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
                                  ArrSet h4 substArrs vs4 ⋆ F hp h4 ⋆ R) m4 := by
                                unfold SubstM6Mem at hm4; framecalc using hm4
                              cases ok4
                              · sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact hQ 20#64 h4 ext3 vs4 m4 hm63 hext03 hfr04 hb4 hlen4
                                      ⟨F_cur, hspw4⟩ (fun h => by cases h) hcl04 hfl04 (Or.inr rfl)
                                      (fun _ => hfail4 rfl) hm4
                              · sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hQ 1#64 h4 ext3 vs4 m4 hm63 hext03 hfr04 hb4 hlen4
                                        ⟨F_cur, hspw4⟩
                                        (fun _ => denseWatchLargeOk_of_oom_nz_set_oom hwat4
                                          (by assumption))
                                        hcl04 hfl04 (Or.inl rfl)
                                        (fun h => by cases h) hm4
                                  · ftactic =>
                                      -- Call 4: `kissat_substitute_clauses(h)`
                                      refine sub_wp_call hRewriteAr ?_
                                      dsimp only [vals, Arg.val]
                                      refine ⟨F0, F_cur, h4, vs4,
                                        array64 (hp - 2304#64) ext3 ⋆ R,
                                        hb4, hlen4, hspw4, hwat4, hcl04, hrepr4,
                                        substM6_focus hm4, ?_⟩
                                      intro ok5 h5 vs5 m5 hfr5 hb5 hlen5 hspw5 hwat5 hcl05 hfl5
                                        hfail5 hm5_f
                                      have hfr05 := hHFr.trans hfr04 hfr5
                                      have hfl05 : h5.fuel.toNat ≤ h0.fuel.toNat := by
                                        rw [hfl5]; exact hfl04
                                      have hm5 := substM6_unfocus hm5_f
                                      have hm5' : (Eq (h5.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
                                          ArrSet h5 substArrs vs5 ⋆ F hp h5 ⋆ R) m5 := by
                                        unfold SubstM6Mem at hm5; framecalc using hm5
                                      cases ok5
                                      · sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            exact hQ 20#64 h5 ext3 vs5 m5 hm63 hext03 hfr05 hb5
                                              hlen5 ⟨F_cur, hspw5⟩ (fun h => by cases h) hcl05
                                              hfl05 (Or.inr rfl) (fun _ => hfail5 rfl) hm5
                                      · sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              exact hQ 1#64 h5 ext3 vs5 m5 hm63 hext03 hfr05 hb5
                                                hlen5 ⟨F_cur, hspw5⟩
                                                (fun _ => denseWatchLargeOk_of_oom_nz_set_oom
                                                  hwat5 (by assumption))
                                                hcl05 hfl05 (Or.inl rfl)
                                                (fun h => by cases h) hm5
                                          · ftactic =>
                                              -- Call 5: `kissat_sparse_collect(h)`
                                              refine sub_wp_call hSweep ?_
                                              dsimp only [vals, Arg.val]
                                              refine ⟨F0, F_cur, h5, vs5,
                                                array64 (hp - 2304#64) ext3 ⋆ R,
                                                hb5, hlen5, hspw5, hwat5, hcl05,
                                                substM6_focus hm5, ?_⟩
                                              intro sr h6 vs6 m6 hfr6 hb6 hlen6 hspw6 hwat6 hcl06
                                                hfl6 _ hsr2 hm6_f
                                              have hfr06 := hHFr.trans hfr05 hfr6
                                              have hfl06 : h6.fuel.toNat ≤ h0.fuel.toNat := by
                                                rw [hfl6]; exact hfl05
                                              have hm6 := substM6_unfocus hm6_f
                                              have hm6' : (Eq (h6.At hp) ⋆
                                                  array64 (hp - 2304#64) ext3 ⋆
                                                  ArrSet h6 substArrs vs6 ⋆ F hp h6 ⋆ R) m6 := by
                                                unfold SubstM6Mem at hm6; framecalc using hm6
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hsr_eq2 : sr = 2#64 := by assumption
                                                    exact hQ 20#64 h6 ext3 vs6 m6 hm63 hext03
                                                      hfr06 hb6 hlen6 ⟨F_cur, hspw6⟩
                                                      (fun h => by cases h) hcl06 hfl06
                                                      (Or.inr rfl) (fun _ => hsr2 hsr_eq2) hm6
                                                · ftactic =>
                                                    exact hQ 1#64 h6 ext3 vs6 m6 hm63 hext03
                                                      hfr06 hb6 hlen6 ⟨F_cur, hspw6⟩
                                                      (fun _ => hwat6) hcl06 hfl06
                                                      (Or.inl rfl) (fun h => by cases h) hm6
                                                · ftactic =>
                                                    exact hQ 1#64 h6 ext3 vs6 m6 hm63 hext03
                                                      hfr06 hb6 hlen6 ⟨F_cur, hspw6⟩
                                                      (fun _ => hwat6) hcl06 hfl06
                                                      (Or.inl rfl) (fun h => by cases h) hm6
                                                · ftactic =>
                                                    -- Call 6: `kissat_search_propagate(h)`
                                                    refine sub_wp_call hProp ?_
                                                    dsimp only [vals, Arg.val]
                                                    refine ⟨F0, F_cur, h6, ext3, vs6, R,
                                                      hm63, hb6, hlen6, hspw6.witness, hwat6,
                                                      hspw6.arena_nodup, hcl06, hspw6.dense_zero,
                                                      hm6, ?_⟩
                                                    intro pr h7 ext7 vs7 m7 hm67 hext7 hfr7 hb7
                                                      hlen7 hw7 hwat7 hcl07 hdm7 hal7 hperm7 _ hlm7
                                                      hll7 hfl7 _ hpr1 hm7
                                                    have hext07 := hExt.trans hext03 hext7
                                                    have hfr07 := hHFr.trans hfr06
                                                      (hHFr.of_dense hfr7)
                                                    have hfl07 : h7.fuel.toNat ≤ h0.fuel.toNat :=
                                                      Nat.le_trans hfl7 hfl06
                                                    have hspw7 := substSparseInvW_after_prop hfr7
                                                      hspw6 hw7 hdm7 hal7 hperm7
                                                      (hlm7 (by decide)) (hll7 (by decide))
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          have hpr_eq1 : pr = 1#64 := by assumption
                                                          exact hQ 20#64 h7 ext7 vs7 m7 hm67
                                                            hext07 hfr07 hb7 hlen7 ⟨F_cur, hspw7⟩
                                                            (fun h => by cases h)
                                                            hcl07 hfl07 (Or.inr rfl)
                                                            (fun _ => hpr1 hpr_eq1) hm7
                                                      · ftactic => rw [hr1]; omega
                                                      · ftactic =>
                                                          exact ⟨by rw [hr1]; omega, h7, ext7, vs7,
                                                            ⟨hm67, hext07, hfr07, hb7, hlen7,
                                                              ⟨F_cur, hspw7⟩, hwat7, hcl07, hfl07⟩,
                                                            hm7⟩
                            · have hm3' : (Eq (h3.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
                                  ArrSet h3 substArrs vs3 ⋆ F hp h3 ⋆ R) m3 := by
                                unfold SubstM6Mem at hm3; framecalc using hm3
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact ⟨h3, ext3, vs3, hs3, hm3⟩
                                · ftactic => rfl
                                · ftactic => rfl
            · ftactic => exact ⟨hl, extl, vsl, hsl, hml⟩
            · ftactic => exact ⟨hl, extl, vsl, hsl, hml⟩
            · ftactic => exact ⟨hl, extl, vsl, hsl, hml⟩
  · -- Entry of `if (h->cur_level != 0) kissat_backtrack(h, 0);`
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hcl_ne : h0.cur_level ≠ 0#64 := by assumption
          obtain ⟨F_cur0, hspw0⟩ := hinv0
          refine sub_wp_call hBacktrack ?_
          dsimp only [vals, Arg.val]
          refine ⟨F0, F_cur0, h0, vs0, array64 (hp - 2304#64) ext0 ⋆ R,
            hb0, hlen0, hspw0, hwat0, rfl, hcl_ne, substM6_focus hm0, ?_⟩
          intro h1 vs1 m1 hfr1 hb1 hlen1 hspw1 hwat1 hcl01 hfl1 hm1_f
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ⟨h1, vs1,
                ⟨hm60, hExt.refl ext0, hfr1, hb1, hlen1,
                  ⟨F_cur0, hspw1⟩, hwat1, hcl01, by rw [hfl1]; exact Nat.le_refl _⟩,
                substM6_unfocus hm1_f⟩
      · ftactic =>
          have hcl_z : h0.cur_level = 0#64 := by assumption
          exact ⟨h0, vs0,
            ⟨hm60, hExt.refl ext0, hHFr.refl h0, hb0, hlen0, hinv0, hwat0, hcl_z,
              Nat.le_refl _⟩, hm0⟩

/-- Canonical standalone WP soundness theorem for `kissat_substitute` against
`Spec.Substitute.substituteSpec`. -/
public theorem kissat_substitute_wp (Γ : Env)
    (hBacktrack : Γ.Has "kissat_backtrack" (backtrackSpecWith substEmpFrame))
    (hTarjan : Γ.Has "kissat_determine_representatives" (tarjanSccCallSpecWith substEmpFrame))
    (hElimVars : Γ.Has "kissat_substitute_eliminate_vars"
      (substElimVarsCallSpecWith substEmpFrame))
    (hRewriteBins : Γ.Has "kissat_substitute_binaries" (substBinsCallSpecWith substEmpFrame))
    (hRewriteAr : Γ.Has "kissat_substitute_clauses" (substClausesCallSpecWith substEmpFrame))
    (hSweep : Γ.Has "kissat_sparse_collect" (sparseCollectSpecWith substEmpFrame))
    (hProp : Γ.Has "kissat_search_propagate" (propSearchSpecWith substArrs substEmpFrame)) :
    ∀ args m Q X, substituteSpec args m Q X →
      Func.wp Γ kissat_substitute_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hlen0, hinv0, hwat0, hm0, hQ⟩
  exact kissat_substitute_wp_framed substEmpFrame Γ SubstHdrFrame substHdrFrame_ops
    M6ExtW2aRel m6ExtW2aRel_ops hBacktrack hTarjan hElimVars hRewriteBins
    hRewriteAr hSweep hProp (hp, ()) m Q X ⟨F0, h0, ext0, vs0, R, hm60, hb0, hlen0, hinv0, hwat0,
      by unfold substEmpFrame; framecalc using hm0,
      fun r h' ext' vs' m' hm6' hext' hfr' hb' hlen' hinv' hwat' hcl0' hfl' hr h20 hm' =>
        hQ r h' ext' vs' m' hm6' hext' hfr' hb' hlen' hinv' hwat' hcl0' hfl' hr h20
          (by unfold substEmpFrame at hm'; framecalc using hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
