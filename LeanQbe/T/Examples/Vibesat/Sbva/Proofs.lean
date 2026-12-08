/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Vibesat.Sbva.Ref
public import LeanQbe.T.Examples.Vibesat.Sbva.Src
public import LeanQbe.T.Examples.Vibesat.Sbva.Spec
public import LeanQbe.T.Examples.Vibesat.Sbva.ProofsVig
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_steps_cap
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_connect_clauses
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_flush_large
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_up
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_heap_down
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_pick_candidate
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_filter_row
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_commit
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_update_literal
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode_extended
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_resume_sparse_nosort
import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor_try_literal
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor
import LeanQbe.T.Examples.Kissat.Proofs.Probe.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters2
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Vibesat.Proofs.Lib.Rename
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# End-to-End FrameCalc WP Soundness Proofs for `SBVA` (`Vibesat.Sbva.Proofs`)

Proves (`<= std3`, `0` sorry) all `8` SBVA 3-hop structured BVA functions in `Vibesat.Sbva.Src`:
- `vibesat_sbva_vig3_hop1_lit_wp`, `vibesat_sbva_vig3_hop2_lit_wp`,
  `vibesat_sbva_vig3_build_wp`, `vibesat_sbva_vig3_eval_wp`,
  `vibesat_sbva_scan_candidates_wp` (from `Vibesat.Sbva.ProofsVig`).
- `vibesat_sbva_try_literal_wp`: 1-symbol `RenameCallRel` transport of
  `kissat_factor_try_literal_wp` (`kissat_factor_scan_candidates` → `vibesat_sbva_scan_candidates`).
- `vibesat_sbva_factor_wp`: 1-symbol `RenameCallRel` transport of `kissat_factor_wp`
  (`"kissat_factor_try_literal"` → `"vibesat_sbva_try_literal"`).
- `vibesat_sbva_preprocess_wp`: level-0 sparse-mode SBVA preprocessing pass
  (`enter_dense_mode_extended` → flag active vars → `vibesat_sbva_factor` →
  `resume_sparse_nosort`) preserving `ProbeSparseInv` / `ExtUnsatSound` (`r = 20#64 → F0.Unsat`).
- `cert : TableImpl` assembling all `8` SBVA specifications.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Vibesat.Sbva.Proofs

open Std.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Proofs.Lib LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Spec.Limits LeanQbe.T.Examples.Kissat.Spec.Probe
open LeanQbe.T.Examples.Kissat.Src.Factor LeanQbe.T.Examples.Kissat.Proofs.Factor
open LeanQbe.T.Examples.Kissat.Proofs.Probe LeanQbe.T.Examples.Vibesat.Proofs.Lib
open LeanQbe.T.Examples.Vibesat.Sbva.Src LeanQbe.T.Examples.Vibesat.Sbva.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-! ## 1. `RenameCallRel` Transports (`try_literal` & `factor`) -/

private theorem has_rename_ne {Γ : Env} {oldSym newSym f : Sym} {as bs : List Ty} {S : Spec as bs}
    (hne : f ≠ oldSym) (h : Γ.Has f S) : (renameEnv Γ oldSym newSym).Has f S :=
  fun xs m Q X hs => by simpa [renameEnv, beq_false_of_ne hne] using h xs m Q X hs

private theorem has_rename_eq {Γ : Env} {oldSym newSym : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : Γ.Has newSym S) : (renameEnv Γ oldSym newSym).Has oldSym S :=
  fun xs m Q X hs => by simpa [renameEnv] using h xs m Q X hs

local macro "prove_rename_rel" : tactic => `(tactic|
  repeat (first
    | exact RenameCallRel.ret _ | exact RenameCallRel.hlt
    | exact RenameCallRel.jump _ _ | exact RenameCallRel.exit _ _
    | refine RenameCallRel.let_ _ (fun _ => ?_) | refine RenameCallRel.load _ (fun _ => ?_)
    | refine RenameCallRel.store _ _ ?_ | refine RenameCallRel.jnz _ ?_ ?_
    | refine RenameCallRel.group (fun _ => ?_) (fun _ => ?_)
    | refine RenameCallRel.call _ _ _ rfl (fun _ => ?_)
    | exact RenameBlocksRel.nil | refine RenameBlocksRel.cons (fun _ => ?_) ?_))

public theorem vibesat_sbva_try_literal_wp (Γ : Env)
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hScan : Γ.Has "vibesat_sbva_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec) :
    ∀ a m Q X, factorTryLiteralSpec a m Q X →
      Func.wp Γ vibesat_sbva_try_literal_body a m Q X := by
  intro xs m Q X hs
  have hrel : RenameCallRel "kissat_factor_scan_candidates" "vibesat_sbva_scan_candidates"
      (kissat_factor_try_literal_body Val Cont xs)
      (vibesat_sbva_try_literal_body Val Cont xs) := by
    unfold kissat_factor_try_literal_body vibesat_sbva_try_literal_body; prove_rename_rel
  exact (wp_renameCall hrel).1 <| kissat_factor_try_literal_wp
    (renameEnv Γ "kissat_factor_scan_candidates" "vibesat_sbva_scan_candidates")
    (has_rename_ne (by decide) hCap) (has_rename_eq hScan)
    (has_rename_ne (by decide) hPick) (has_rename_ne (by decide) hFilter)
    (has_rename_ne (by decide) hCommit) xs m Q X hs

public theorem vibesat_sbva_factor_wp (Γ : Env)
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hConn : Γ.Has "kissat_factor_connect_clauses" factorConnectClausesSpec)
    (hFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec)
    (hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec)
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec)
    (hTry : Γ.Has "vibesat_sbva_try_literal" factorTryLiteralSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    (hExtGet : Γ.Has "kissat_ext_get64" extGet64Spec)
    (hExtSet : Γ.Has "kissat_ext_set64" extSet64Spec) :
    ∀ a m Q X, factorSpec a m Q X → Func.wp Γ vibesat_sbva_factor_body a m Q X := by
  intro xs m Q X hs
  have hrel : RenameCallRel "kissat_factor_try_literal" "vibesat_sbva_try_literal"
      (kissat_factor_body Val Cont xs) (vibesat_sbva_factor_body Val Cont xs) := by
    unfold kissat_factor_body vibesat_sbva_factor_body; prove_rename_rel
  exact (wp_renameCall hrel).1 <| kissat_factor_wp
    (renameEnv Γ "kissat_factor_try_literal" "vibesat_sbva_try_literal")
    (has_rename_ne (by decide) hCap) (has_rename_ne (by decide) hConn)
    (has_rename_ne (by decide) hFlush) (has_rename_ne (by decide) hUp)
    (has_rename_ne (by decide) hDown) (has_rename_eq hTry)
    (has_rename_ne (by decide) hUpd) (has_rename_ne (by decide) hExtGet)
    (has_rename_ne (by decide) hExtSet) xs m Q X hs

/-! ## 2. `vibesat_sbva_preprocess` WP Proof -/

fc_unfold ProbeMem

private abbrev FlagMem (hp : BitVec 64) (h1 : FullHdr) (ext1 : List (BitVec 64))
    (vs1 : ArrVals) (R : Mem 64 → Prop) (fl : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h1.At hp) ⋆ array (t := i8) h1.values vs1.values ⋆ array (t := i32) h1.flags fl ⋆
    (array64 (hp - 2304#64) ext1 ⋆
      ArrSet h1 (probeArrs.filter (· ∉ [.values, .flags])) vs1 ⋆ swpSchedRegion h1 ⋆ R)

fc_unfold FlagMem

private theorem probeDenseInv_set_flags {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {fl' : List (BitVec 32)} (hdn : ProbeDenseInv F0 h vs) :
    ProbeDenseInv F0 h (vs.set .flags fl') := by
  rcases hdn with ⟨F_cur, hdW⟩
  exact ⟨F_cur, { hdW with witness := { hdW.witness with } }⟩

@[reducible] private def frameHdr {h h' : FullHdr} (_ : DenseHdrFrame h h') := h'
@[reducible] private def relExt {e e' : List (BitVec 64)} (_ : M6ExtW2aRel e e') := e'
@[reducible] private def lensVals {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (_ : ArrLensOk h as vs) := vs
@[reducible] private def lenList {α : Type} {xs : List α} {n : Nat} (_ : xs.length = n) := xs

private theorem norm_post_hm {hp : BitVec 64} {h h1 : FullHdr} {ext1 : List (BitVec 64)}
    {vs0 vs1 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hc : h.CfgEq h1) (hv : vs0 = vs1)
    (hm : (Eq (h1.At hp) ⋆ (array64 (hp - 2304#64) ext1 ⋆
      (ArrSet h1 probeArrs vs0 ⋆ (swpSchedRegion h ⋆ R)))) m) :
    (ProbeMem hp h1 ext1 vs1 ⋆ R) m := by
  subst hv; rw [← swpSchedRegion_cfgEq hc] at hm; unfold ProbeMem; framecalc using hm

private theorem bind_wp_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (h : ∀ m', m' = m → wp Γ Q X e m') : wp Γ Q X e m :=
  h m rfl

public theorem vibesat_sbva_preprocess_wp (Γ : Env)
    (hEnter : Γ.Has "kissat_enter_dense_mode_extended" enterDenseModeExtendedSpec)
    (hFactor : Γ.Has "vibesat_sbva_factor" factorSpec)
    (hResume : Γ.Has "kissat_resume_sparse_nosort" resumeSparseNosortSpec) :
    ∀ a m Q X, sbvaPreprocessSpec a m Q X →
      Func.wp Γ vibesat_sbva_preprocess_body a m Q X := by
  rintro ⟨hp, budget, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hlen, hsp, hm, hQ⟩
  have hret1 : Q (1#64, ()) m :=
    hQ 1#64 h ext vs m hm6 (FullHdr.CfgEq.refl h) hb hlen (Nat.le_refl _)
      (Or.inl rfl) (fun h20 => by simp at h20) (fun _ => hsp) hm
  have hret20 : h.inconsistent ≠ 0#64 → Q (20#64, ()) m := fun hinc =>
    hQ 20#64 h ext vs m hm6 (FullHdr.CfgEq.refl h) hb hlen (Nat.le_refl _)
      (Or.inr rfl) (fun _ => probeSparseInv_inconsistent_unsat hsp hinc)
      (fun h1 => by simp at h1) hm
  unfold Func.wp vibesat_sbva_preprocess_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret20 hc
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic => exact hret1
    · fjoin0! (fun m_fin =>
        ∃ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals),
          M6Geom hp ext' ∧ h.CfgEq h' ∧ ProbeHdrBounds h' ∧ ArrLensOk h' probeArrs vs' ∧
          h'.fuel.toNat ≤ h.fuel.toNat ∧ ProbeSparseInv F0 h' vs' ∧
          (ProbeMem hp h' ext' vs' ⋆ R) m_fin)
      · fsteps_nogrp
        · ftactic =>
            exact hQ 1#64 _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_›
              (Or.inl rfl) (fun h20 => by simp at h20) (fun _ => ‹_›) ‹_›
      · ftactic =>
          have ⟨F_cur, hspW⟩ := hsp
          have _ := hb.dense; have _ := hb.caps
          have _ : ∃ F_cur, CoreWitnessInv F0 F_cur h vs := ⟨F_cur, hspW.witness⟩
          have _ := hspW.watch_ok; have _ := hspW.arena_nodup; have _ := hspW.last_learned
          have _ : h.dense_mode ≠ 0#64 → h.oom = 0#64 :=
            fun hdnz => absurd hspW.dense_zero hdnz
        fcall! hEnter using hm
        ftactic =>
          have hfr1 := ‹DenseHdrFrame h _›
          let h1 := frameHdr hfr1
          let ext1 := relExt ‹M6ExtW2aRel ext _›
          let vs1_e := lensVals ‹ArrLensOk h1 enterDenseArrs _›
          let vs1 := mergeArrVals enterDenseArrs vs1_e vs
          replace hm := norm_post_hm hfr1.cfg (vs1 := vs1) rfl hm
          have hb1 : ProbeHdrBounds h1 := probeHdrBounds_of_denseFrame hfr1 ‹_› hb
          have hlen1 : ArrLensOk h1 probeArrs vs1 := arrLensOk_merge_sub hfr1.cfg ‹_› hlen
        fsteps_nogrp
        · ftactic =>
            have hdn1 : ProbeDenseInv F0 h1 vs1 :=
              probeDenseInv_of_enterDense hfr1 hsp ⟨_, ‹CoreWitnessInv F0 _ h1 vs1_e›⟩
                ‹_› ‹_› ‹_› (‹_ = true → _› ‹_›) ‹_› ‹_›
            have hvals1_len : vs1.values.length = 2 * h1.max_vars.toNat := hlen1 .values (by decide)
            have hfl1_len : vs1.flags.length = h1.max_vars.toNat := hlen1 .flags (by decide)
            have hcv1_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat := hb1.dense.cur_vars_le
            have hmx1_lt : h1.max_vars.toNat < 2 * dimacsBound := hb1.dense.max_vars_lt
            unfold dimacsBound at hmx1_lt
            fbox_ctx hctx := [hdn1, hb1, hlen1]
          floop_inv
            (inv := fun (v, ()) m2 => v.toNat ≤ h1.cur_vars.toNat ∧
              ∃ fl2, fl2.length = vs1.flags.length ∧ FlagMem hp h1 ext1 vs1 R fl2 m2)
            (μ := fun (v, ()) => h1.cur_vars.toNat - v.toNat)
          · fsteps_nogrp
            · ftactic =>
                refine ⟨Nat.zero_le _, vs1.flags, rfl, ?_⟩
                unfold ProbeMem at hm; fcarve [.values, .flags] at hm
                simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm
                framecalc using hm
          · fsteps_nogrp
            · fjoin0! (fun m3 =>
                ∃ fl3, fl3.length = vs1.flags.length ∧ FlagMem hp h1 ext1 vs1 R fl3 m3)
              · fsteps_nogrp
                · ftactic => c0_grind
                · ftactic => exact ⟨by c0_grind, _, ‹_›, by framecalc⟩
              · fsteps_nogrp
                · ftactic => refine ⟨_, ?_, by framecalc⟩; c0_grind
                · ftactic => exact ⟨_, ‹_›, by framecalc⟩
                · ftactic => exact ⟨_, ‹_›, by framecalc⟩
            · funbox_ctx hctx => [hdn1, hb1, hlen1]
              ftactic =>
                refine bind_wp_mem fun m2 hm2_eq => ?_; subst hm2_eq
                have hfl2_len := ‹List.length _ = vs1.flags.length›
                let fl2 := lenList hfl2_len
                have hm2_p : (ProbeMem hp h1 ext1 (vs1.set .flags fl2) ⋆ R) m2 := by
                  unfold ProbeMem; fcarve [.values, .flags]
                  rw [show ArrSet h1 (probeArrs.filter (· ∉ [.values, .flags]))
                      (vs1.set .flags fl2) =
                    ArrSet h1 (probeArrs.filter (· ∉ [.values, .flags])) vs1 by arr_congr]
                  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, ArrVals.set]
                  framecalc
                have hlen2 := arrLensOk_set hlen1 .flags fl2
                  (hfl2_len.trans (hlen1 .flags (by decide)))
                have hdn2 := probeDenseInv_set_flags (fl' := fl2) hdn1
                refine wp_call_of_spec _ _
                  (hFactor (hp, budget, ()) m2 _ X
                    (Kissat.Proofs.Full.probe_factor_le (hp, budget, ()) m2 _ X
                      ⟨F0, h1, ext1, _, R, ‹M6Geom hp ext1›, hb1, hlen2, hdn2,
                       by simpa [probeEmpFrame, sep_emp] using hm2_p, ?_⟩))
                intro _rf h2 vs3 m3 hcfg2 hb2 hlen3 hdn3 _hcv2 hfl2 _hrf _hm20 hm3_raw
                have hm3 : (ProbeMem hp h2 ext1 vs3 ⋆ R) m3 := by
                  simpa [probeEmpFrame, sep_emp] using hm3_raw
                clear hm2_p hm3_raw
                have ⟨F_cur3, hdW3⟩ := hdn3
                have _ := hb2.dense; have _ := hb2.caps
                have _ : Level0WitnessInv F0 F_cur3 h2 vs3 :=
                  hdW3.witness.toLevel0 hdW3.cur_level_zero
                have _ := hdW3.arena_nodup; have _ := hdW3.last_learned
                have _ := hdW3.dense_nz
                sym =>
                  fcall! hResume using hm3
                  ftactic =>
                    have hfr4 := ‹DenseHdrFrame h2 _›
                    let h4 := frameHdr hfr4
                    let ext4 := relExt ‹M6ExtW2aRel ext1 _›
                    let vs4_r := lensVals ‹ArrLensOk h4 resumeSparseArrs _›
                    let vs4 := mergeArrVals resumeSparseArrs vs4_r vs3
                    replace hm := norm_post_hm hfr4.cfg (vs1 := vs4) rfl hm
                    have hb4 := probeHdrBounds_of_denseFrame hfr4 ‹_› hb2
                    have hlen4 := arrLensOk_merge_sub hfr4.cfg ‹_› hlen3
                    have hcfg_all : h.CfgEq h4 := (hfr1.cfg.trans hcfg2).trans hfr4.cfg
                    have hfl_all : h4.fuel.toNat ≤ h.fuel.toNat :=
                      Nat.le_trans ‹h4.fuel.toNat ≤ h2.fuel.toNat›
                        (Nat.le_trans hfl2 ‹h1.fuel.toNat ≤ h.fuel.toNat›)
                  fsteps_nogrp
                  · ftactic =>
                      exact hQ 20#64 h4 ext4 vs4 _ ‹_› hcfg_all hb4 hlen4 hfl_all
                        (Or.inr rfl)
                        (fun _ => ‹_ = 20#64 → F0.Unsat› (by dsimp [h4] at *; c0_grind))
                        (fun h1 => by simp at h1) hm
                  · ftactic =>
                      exact ⟨h4, ext4, vs4, ‹_›, hcfg_all, hb4, hlen4, hfl_all,
                        probeSparseInv_of_resume hfr4 hdn3
                          ⟨_, ‹Level0WitnessInv F0 _ h4 vs4_r›⟩
                          (‹_ ≠ 20#64 → _› (by dsimp [h4] at *; c0_grind)) ‹_› ‹_› ‹_› ‹_›,
                        hm⟩
        · ftactic =>
            have hsp1 : ProbeSparseInv F0 h1 vs1 :=
              probeSparseInv_of_enterDense_fail hfr1 hsp ⟨_, ‹CoreWitnessInv F0 _ h1 vs1_e›⟩
                (‹_ = false → _› ‹_›) ‹_› ‹_› ‹_› (‹_ = false → _› ‹_›) ‹_› ‹_›
            exact hQ 20#64 h1 ext1 vs1 _ ‹_› hfr1.cfg hb1 hlen1
              ‹h1.fuel.toNat ≤ h.fuel.toNat› (Or.inr rfl)
              (fun _ => probeSparseInv_inconsistent_unsat hsp1 hc)
              (fun h1 => by simp at h1) hm
        · ftactic =>
            have hsp1 : ProbeSparseInv F0 h1 vs1 :=
              probeSparseInv_of_enterDense_fail hfr1 hsp ⟨_, ‹CoreWitnessInv F0 _ h1 vs1_e›⟩
                (‹_ = false → _› ‹_›) ‹_› ‹_› ‹_› (‹_ = false → _› ‹_›) ‹_› ‹_›
            exact ⟨h1, ext1, vs1, ‹_›, hfr1.cfg, hb1, hlen1,
              ‹h1.fuel.toNat ≤ h.fuel.toNat›, hsp1, hm⟩

/-! ## 3. Canonical `TableImpl` Assembly for `Vibesat.Sbva` -/

/-- Upstream Kissat dependencies required by `Vibesat.Sbva.Src.fns`. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"kissat_factor_steps_cap", [i64], [i32], factorStepsCapSpec, true⟩
  , ⟨"kissat_factor_connect_clauses", [i64], [], factorConnectClausesSpec, true⟩
  , ⟨"kissat_factor_flush_large", [i64], [], factorFlushLargeSpec, true⟩
  , ⟨"kissat_factor_heap_up", [i64, i64, i64, i32], [], factorHeapUpSpec, true⟩
  , ⟨"kissat_factor_heap_down", [i64, i64, i64, i32, i32], [], factorHeapDownSpec, true⟩
  , ⟨"kissat_factor_scan_candidates", [i64, i32, i32, i64], [i32], factorScanCandidatesSpec, true⟩
  , ⟨"kissat_factor_pick_candidate", [i64, i32, i32], [i32], factorPickCandidateSpec, true⟩
  , ⟨"kissat_factor_filter_row", [i64, i32, i32, i32, i32, i32], [i32], factorFilterRowSpec, true⟩
  , ⟨"kissat_factor_commit", [i64, i32], [.bool], factorCommitSpec, true⟩
  , ⟨"kissat_factor_update_literal", [i64, i64, i64, i64, i64, i64], [i32],
      factorUpdateLiteralSpec, true⟩
  , ⟨"kissat_ext_get64", [i64, i64], [i64], extGet64Spec, true⟩
  , ⟨"kissat_ext_set64", [i64, i64, i64], [], extSet64Spec, true⟩
  , ⟨"kissat_enter_dense_mode_extended", [i64, .bool], [.bool], enterDenseModeExtendedSpec, true⟩
  , ⟨"kissat_resume_sparse_nosort", [i64], [i64], resumeSparseNosortSpec, true⟩ ]

public theorem specs_sigs : Spec.specs.map SpecEntry.sig = Src.fns.map Fn.sig := by decide

private theorem sat_at {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl) (i : Nat)
    {nm : String} {as bs : List Ty} {S : Spec as bs}
    (hmem : tbl[i]? = some ⟨nm, as, bs, S, true⟩) (hxf : S.XFree) : Γ.Has nm S :=
  Env.Sat.has hSat (List.mem_of_getElem? hmem) hxf

public theorem cert (Γ : Env) (hDeps : Γ.Sat deps) (hSelf : Γ.Sat Spec.specs) :
    TableImpl Γ Src.fns Spec.specs := by
  have hCap := sat_at hDeps 0 rfl (by unfold factorStepsCapSpec; xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_vig3_hop1_lit_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_vig3_hop2_lit_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_vig3_build_wp Γ
      (sat_at hSelf 0 rfl sbvaVig3Hop1Spec_xfree) (sat_at hSelf 1 rfl sbvaVig3Hop2Spec_xfree)⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_vig3_eval_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_scan_candidates_wp Γ
      (sat_at hDeps 5 rfl factorScanCandidatesSpec_xfree)
      (sat_at hSelf 2 rfl sbvaVig3BuildSpec_xfree) (sat_at hSelf 3 rfl sbvaVig3EvalSpec_xfree)⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_try_literal_wp Γ hCap
      (sat_at hSelf 4 rfl factorScanCandidatesSpec_xfree)
      (sat_at hDeps 6 rfl (by unfold factorPickCandidateSpec; xfree))
      (sat_at hDeps 7 rfl (by unfold factorFilterRowSpec; xfree))
      (sat_at hDeps 8 rfl (by unfold factorCommitSpec; xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_factor_wp Γ hCap
      (sat_at hDeps 1 rfl (by unfold factorConnectClausesSpec; xfree))
      (sat_at hDeps 2 rfl (by unfold factorFlushLargeSpec; xfree))
      (sat_at hDeps 3 rfl (by unfold factorHeapUpSpec; xfree))
      (sat_at hDeps 4 rfl (by unfold factorHeapDownSpec; xfree))
      (sat_at hSelf 5 rfl factorTryLiteralSpec_xfree)
      (sat_at hDeps 9 rfl (by unfold factorUpdateLiteralSpec; xfree))
      (sat_at hDeps 10 rfl (by unfold extGet64Spec; xfree))
      (sat_at hDeps 11 rfl (by unfold extSet64Spec; xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_preprocess_wp Γ
      (sat_at hDeps 12 rfl enterDenseModeExtendedSpec_xfree)
      (sat_at hSelf 6 rfl factorSpec_xfree) (sat_at hDeps 13 rfl resumeSparseNosortSpec_xfree)⟩,
    trivial⟩

end LeanQbe.T.Examples.Vibesat.Sbva.Proofs
