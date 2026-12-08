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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Vibesat.Proofs.Lib.Rename
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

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

namespace LeanQbe.T.Examples.Vibesat.Sbva.Proofs

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Probe
open LeanQbe.T.Examples.Kissat.Src.Factor
open LeanQbe.T.Examples.Kissat.Proofs.Factor
open LeanQbe.T.Examples.Kissat.Proofs.Probe
open LeanQbe.T.Examples.Vibesat.Proofs.Lib
open LeanQbe.T.Examples.Vibesat.Sbva.Src
open LeanQbe.T.Examples.Vibesat.Sbva.Spec

/-! ## 1. `RenameCallRel` Transports (`try_literal` & `factor`) -/

private theorem has_rename_ne {Γ : Env} {oldSym newSym f : Sym} {as bs : List Ty} {S : Spec as bs}
    (hne : f ≠ oldSym) (h : Γ.Has f S) :
    (renameEnv Γ oldSym newSym).Has f S := by
  intro xs m Q X hs
  have hbeq : (f == oldSym) = false := beq_false_of_ne hne
  simpa [renameEnv, hbeq] using h xs m Q X hs

private theorem has_rename_eq {Γ : Env} {oldSym newSym : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : Γ.Has newSym S) :
    (renameEnv Γ oldSym newSym).Has oldSym S := by
  intro xs m Q X hs
  simpa [renameEnv] using h xs m Q X hs

private theorem vibesat_sbva_try_literal_rel :
    ∀ p, RenameCallRel "kissat_factor_scan_candidates" "vibesat_sbva_scan_candidates"
      (kissat_factor_try_literal_body Val Cont p)
      (vibesat_sbva_try_literal_body Val Cont p) := by
  intro p
  unfold kissat_factor_try_literal_body vibesat_sbva_try_literal_body
  repeat (first
    | exact RenameCallRel.ret _
    | exact RenameCallRel.hlt
    | exact RenameCallRel.jump _ _
    | exact RenameCallRel.exit _ _
    | refine RenameCallRel.let_ _ (fun _ => ?_)
    | refine RenameCallRel.load _ (fun _ => ?_)
    | refine RenameCallRel.store _ _ ?_
    | refine RenameCallRel.jnz _ ?_ ?_
    | refine RenameCallRel.group (fun _ => ?_) (fun _ => ?_)
    | refine RenameCallRel.call _ _ _ rfl (fun _ => ?_)
    | exact RenameBlocksRel.nil
    | refine RenameBlocksRel.cons (fun _ => ?_) ?_)

public theorem vibesat_sbva_try_literal_wp (Γ : Env)
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hScan : Γ.Has "vibesat_sbva_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec) :
    ∀ a m Q X, factorTryLiteralSpec a m Q X →
      Func.wp Γ vibesat_sbva_try_literal_body a m Q X := by
  intro xs m Q X hs
  unfold Func.wp
  refine (wp_renameCall (vibesat_sbva_try_literal_rel xs)).1 ?_
  exact kissat_factor_try_literal_wp
    (renameEnv Γ "kissat_factor_scan_candidates" "vibesat_sbva_scan_candidates")
    (has_rename_ne (by decide) hCap)
    (has_rename_eq hScan)
    (has_rename_ne (by decide) hPick)
    (has_rename_ne (by decide) hFilter)
    (has_rename_ne (by decide) hCommit)
    xs m Q X hs

private theorem vibesat_sbva_factor_rel :
    ∀ p, RenameCallRel "kissat_factor_try_literal" "vibesat_sbva_try_literal"
      (kissat_factor_body Val Cont p)
      (vibesat_sbva_factor_body Val Cont p) := by
  intro p
  unfold kissat_factor_body vibesat_sbva_factor_body
  repeat (first
    | exact RenameCallRel.ret _
    | exact RenameCallRel.hlt
    | exact RenameCallRel.jump _ _
    | exact RenameCallRel.exit _ _
    | refine RenameCallRel.let_ _ (fun _ => ?_)
    | refine RenameCallRel.load _ (fun _ => ?_)
    | refine RenameCallRel.store _ _ ?_
    | refine RenameCallRel.jnz _ ?_ ?_
    | refine RenameCallRel.group (fun _ => ?_) (fun _ => ?_)
    | refine RenameCallRel.call _ _ _ rfl (fun _ => ?_)
    | exact RenameBlocksRel.nil
    | refine RenameBlocksRel.cons (fun _ => ?_) ?_)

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
  unfold Func.wp
  refine (wp_renameCall (vibesat_sbva_factor_rel xs)).1 ?_
  exact kissat_factor_wp
    (renameEnv Γ "kissat_factor_try_literal" "vibesat_sbva_try_literal")
    (has_rename_ne (by decide) hCap)
    (has_rename_ne (by decide) hConn)
    (has_rename_ne (by decide) hFlush)
    (has_rename_ne (by decide) hUp)
    (has_rename_ne (by decide) hDown)
    (has_rename_eq hTry)
    (has_rename_ne (by decide) hUpd)
    (has_rename_ne (by decide) hExtGet)
    (has_rename_ne (by decide) hExtSet)
    xs m Q X hs

/-! ## 2. `vibesat_sbva_preprocess` WP Proof -/

private abbrev SbvaFlagArrs : List ArrayFieldTag := [.values, .flags]

private abbrev SbvaFlagMem (hp : BitVec 64) (h : FullHdr)
    (vals : List (BitVec 8)) (fl : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.flags fl

fc_unfold SbvaFlagMem

private theorem probeMem_carve_flags {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ProbeMem hp h ext vs ⋆ R) m) :
    (SbvaFlagMem hp h vs.values vs.flags ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (probeArrs.filter (· ∉ SbvaFlagArrs)) vs ⋆
        swpSchedRegion h ⋆ R)) m := by
  have hsub : SbvaFlagArrs ⊆ probeArrs := by decide
  have hnd : SbvaFlagArrs.Nodup := by decide
  unfold ProbeMem at hm
  rw [ArrSet.carve SbvaFlagArrs hsub probeArrs_nodup hnd] at hm
  unfold SbvaFlagMem
  simp only [SbvaFlagArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm
  framecalc using hm

private theorem probeMem_merge_flags {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {fl' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SbvaFlagMem hp h vs.values fl' ⋆
      (array64 (hp - 2304#64) ext ⋆
        ArrSet h (probeArrs.filter (· ∉ SbvaFlagArrs)) vs ⋆
        swpSchedRegion h ⋆ R)) m) :
    (ProbeMem hp h ext (vs.set .flags fl') ⋆ R) m := by
  have hsub : SbvaFlagArrs ⊆ probeArrs := by decide
  have hnd : SbvaFlagArrs.Nodup := by decide
  have hfilt : ArrSet h (probeArrs.filter (· ∉ SbvaFlagArrs)) (vs.set .flags fl') =
      ArrSet h (probeArrs.filter (· ∉ SbvaFlagArrs)) vs := by
    apply ArrSet.congr_vals
    intro a ha
    have hne : a ≠ .flags := fun heq => by
      have := (List.mem_filter.mp ha).2
      subst heq; simp [SbvaFlagArrs] at this
    exact ArrVals.get_set_ne vs hne fl'
  unfold ProbeMem
  rw [ArrSet.carve SbvaFlagArrs hsub probeArrs_nodup hnd, hfilt]
  unfold SbvaFlagMem at hm
  simp only [SbvaFlagArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, ArrVals.set]
  framecalc using hm

private theorem probeDenseInv_set_flags {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {fl' : List (BitVec 32)} (hdn : ProbeDenseInv F0 h vs) :
    ProbeDenseInv F0 h (vs.set .flags fl') := by
  rcases hdn with ⟨F_cur, hdW⟩
  exact ⟨F_cur,
    { witness := { hdW.witness with }
      watch_ok := hdW.watch_ok
      cur_level_zero := hdW.cur_level_zero
      dense_nz := hdW.dense_nz
      marks_clear := hdW.marks_clear
      arena_nodup := hdW.arena_nodup
      last_learned := hdW.last_learned
      swp_sched_len_le := hdW.swp_sched_len_le }⟩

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
  have hm_top : (Eq (h.At hp) ⋆ (array64 (hp - 2304#64) ext ⋆ ArrSet h probeArrs vs ⋆
      swpSchedRegion h ⋆ R)) m := by
    unfold ProbeMem at hm; framecalc using hm
  clear hm
  unfold Func.wp vibesat_sbva_preprocess_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret20 hc
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic =>
        apply wp_join0 (fun m_fin =>
          ∃ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals),
            M6Geom hp ext' ∧ h.CfgEq h' ∧ ProbeHdrBounds h' ∧ ArrLensOk h' probeArrs vs' ∧
            h'.fuel.toNat ≤ h.fuel.toNat ∧ ProbeSparseInv F0 h' vs' ∧
            (ProbeMem hp h' ext' vs' ⋆ R) m_fin)
        · rintro _ m_fin ⟨h', ext', vs', hm6', hcfg', hb', hlen', hfl', hsp', hm'⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hQ 1#64 h' ext' vs' m_fin hm6' hcfg' hb' hlen' hfl'
                  (Or.inl rfl) (fun h20 => by simp at h20) (fun _ => hsp') hm'
        · intro Jret1 hJret1
          -- Call `kissat_enter_dense_mode_extended(h, false)`
          have hm_p : (ProbeMem hp h ext vs ⋆ R) m := by
            unfold ProbeMem; framecalc using hm_top
          have ⟨F_cur, hspW⟩ := hsp
          have hcarve := probeMem_carve_sub enterDenseArrs enterDenseArrs_subset_probeArrs
            enterDenseArrs_nodup hp h ext vs R m hm_p
          refine wp_call_of_spec _ _
            (hEnter (hp, false, ()) m _ X
              ⟨h, F0, ext, vs,
               ArrSet h (probeArrs.filter (· ∉ enterDenseArrs)) vs ⋆ swpSchedRegion h ⋆ R,
               hm6, hb.dense, hb.caps,
               Kissat.Proofs.Lib.arrLensOk_subset enterDenseArrs_subset_probeArrs hlen,
               ⟨F_cur, hspW.witness⟩, hspW.watch_ok, hspW.arena_nodup, hspW.last_learned,
               fun hdnz => absurd hspW.dense_zero hdnz,
               by framecalc using hcarve, ?_⟩)
          intro ok h1 ext1 vs1_e m1 hm6_1 _ hfr1 hd1 hlen1_e hnd1 hll1 hfl1 hcl1 hw1
            hok_t hok_f hwat1 hgu23_1 hlm1 hm1_e
          let vs1 := mergeArrVals enterDenseArrs vs1_e vs
          have hm1 : (ProbeMem hp h1 ext1 vs1 ⋆ R) m1 :=
            probeMem_merge_sub enterDenseArrs enterDenseArrs_subset_probeArrs
              enterDenseArrs_nodup hp hfr1.cfg (by framecalc using hm1_e)
          have hb1 : ProbeHdrBounds h1 := probeHdrBounds_of_denseFrame hfr1 hd1 hb
          have hlen1 : ArrLensOk h1 probeArrs vs1 := arrLensOk_merge_sub hfr1.cfg hlen1_e hlen
          clear hm_top hm_p hcarve hm1_e
          sym =>
            fsteps_nogrp
            · ftactic =>
                -- `ok = true`: dense mode active; flag active unassigned vars, run SBVA, resume
                have hdn1 : ProbeDenseInv F0 h1 vs1 :=
                  probeDenseInv_of_enterDense hfr1 hsp hw1 hnd1 hll1 hcl1 (hok_t hc) hgu23_1 hlm1
                have hm1_fl := probeMem_carve_flags hm1
                have hvals1_len : vs1.values.length = 2 * h1.max_vars.toNat :=
                  hlen1 .values (by decide)
                have hfl1_len : vs1.flags.length = h1.max_vars.toNat := hlen1 .flags (by decide)
                have hcv1_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat := hb1.dense.cur_vars_le
                have hmx1_lt : h1.max_vars.toNat < 2 * dimacsBound := hb1.dense.max_vars_lt
                unfold dimacsBound at hmx1_lt
                clear hm1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      apply wp_while_state (id : Tup Val [i64] → _)
                        (fun st => h1.cur_vars.toNat - st.1.toNat)
                        (fun st m2 => st.1.toNat ≤ h1.cur_vars.toNat ∧
                          ∃ fl2 : List (BitVec 32), fl2.length = vs1.flags.length ∧
                            (SbvaFlagMem hp h1 vs1.values fl2 ⋆
                              (array64 (hp - 2304#64) ext1 ⋆
                                ArrSet h1 (probeArrs.filter (· ∉ SbvaFlagArrs)) vs1 ⋆
                                swpSchedRegion h1 ⋆ R)) m2)
                      · intro Jfl hJfl
                        exact hJfl (0#64, ()) m1 ⟨Nat.zero_le _, vs1.flags, rfl, hm1_fl⟩
                      · intro Jfl ⟨v, ⟨⟩⟩ m2 ⟨hv_le, fl2, hfl2_len, hm2⟩ hrecfl
                        dsimp only [id_eq] at hv_le hrecfl ⊢
                        rw [Blocks.get]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              apply wp_join0 (fun m3 =>
                                ∃ fl3 : List (BitVec 32), fl3.length = vs1.flags.length ∧
                                  (SbvaFlagMem hp h1 vs1.values fl3 ⋆
                                    (array64 (hp - 2304#64) ext1 ⋆
                                      ArrSet h1 (probeArrs.filter (· ∉ SbvaFlagArrs)) vs1 ⋆
                                      swpSchedRegion h1 ⋆ R)) m3)
                              · rintro _ m3 ⟨fl3, hfl3_len, hm3⟩
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => bv_omega
                                  · ftactic => exact ⟨by bv_omega, fl3, hfl3_len, hm3⟩
                              · intro Jflb hJflb
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      refine ⟨_, ?_, by framecalc⟩
                                      omega
                                  · ftactic => exact ⟨fl2, hfl2_len, hm2⟩
                                  · ftactic => exact ⟨fl2, hfl2_len, hm2⟩
                          · ftactic =>
                              -- Call `vibesat_sbva_factor(h, budget)` via `probe_factor_le`
                              let vs2 := vs1.set .flags fl2
                              have hm2_p : (ProbeMem hp h1 ext1 vs2 ⋆ R) m2 :=
                                probeMem_merge_flags hm2
                              have hlen2 : ArrLensOk h1 probeArrs vs2 :=
                                Kissat.Proofs.Lib.arrLensOk_set hlen1 .flags fl2
                                  (hfl2_len.trans (hlen1 .flags (by decide)))
                              have hdn2 : ProbeDenseInv F0 h1 vs2 := probeDenseInv_set_flags hdn1
                              refine wp_call_of_spec _ _
                                (hFactor (hp, budget, ()) m2 _ X
                                  (Kissat.Proofs.Full.probe_factor_le (hp, budget, ()) m2 _ X
                                    ⟨F0, h1, ext1, vs2, R, hm6_1, hb1, hlen2, hdn2,
                                     by simpa [probeEmpFrame, sep_emp] using hm2_p, ?_⟩))
                              intro _rf h2 vs3 m3 hcfg2 hb2 hlen3 hdn3 _hcv2 hfl2 _hrf _hm20 hm3_raw
                              have hm3 : (ProbeMem hp h2 ext1 vs3 ⋆ R) m3 := by
                                simpa [probeEmpFrame, sep_emp] using hm3_raw
                              -- Call `kissat_resume_sparse_nosort(h)`
                              have ⟨F_cur3, hdW3⟩ := hdn3
                              have hcarve3 := probeMem_carve_sub resumeSparseArrs
                                resumeSparseArrs_subset_probeArrs resumeSparseArrs_nodup
                                hp h2 ext1 vs3 R m3 hm3
                              refine wp_call_of_spec _ _
                                (hResume (hp, ()) m3 _ X
                                  ⟨h2, F0, ext1, vs3,
                                   ArrSet h2 (probeArrs.filter (· ∉ resumeSparseArrs)) vs3 ⋆
                                     swpSchedRegion h2 ⋆ R,
                                   hm6_1, hb2.dense, hb2.caps,
                                   Kissat.Proofs.Lib.arrLensOk_subset
                                     resumeSparseArrs_subset_probeArrs hlen3,
                                   ⟨F_cur3, hdW3.witness.toLevel0 hdW3.cur_level_zero⟩,
                                   hdW3.arena_nodup, hdW3.last_learned, hdW3.dense_nz,
                                   by framecalc using hcarve3, ?_⟩)
                              intro r4 h4 ext4 vs4_r m4 hm6_4 _ hfr4 hd4 hlen4_r hw4 hnd4 hll4
                                hdm4 hwat4 hfl4 _hr4 h20_4 hgu23_4 hm4_r
                              let vs4 := mergeArrVals resumeSparseArrs vs4_r vs3
                              have hm4 : (ProbeMem hp h4 ext4 vs4 ⋆ R) m4 :=
                                probeMem_merge_sub resumeSparseArrs
                                  resumeSparseArrs_subset_probeArrs resumeSparseArrs_nodup hp
                                  hfr4.cfg (by framecalc using hm4_r)
                              have hb4 : ProbeHdrBounds h4 :=
                                probeHdrBounds_of_denseFrame hfr4 hd4 hb2
                              have hlen4 : ArrLensOk h4 probeArrs vs4 :=
                                arrLensOk_merge_sub hfr4.cfg hlen4_r hlen3
                              have hcfg_all : h.CfgEq h4 := (hfr1.cfg.trans hcfg2).trans hfr4.cfg
                              have hfl_all : h4.fuel.toNat ≤ h.fuel.toNat :=
                                Nat.le_trans hfl4 (Nat.le_trans hfl2 hfl1)
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    exact hQ 20#64 h4 ext4 vs4 m4 hm6_4 hcfg_all hb4 hlen4 hfl_all
                                      (Or.inr rfl) (fun _ => h20_4 hc) (fun h1 => by simp at h1) hm4
                                · ftactic =>
                                    have hsp4 : ProbeSparseInv F0 h4 vs4 :=
                                      probeSparseInv_of_resume hfr4 hdn3 hw4 (hwat4 hc) hnd4 hll4
                                        hdm4 hgu23_4
                                    exact ⟨h4, ext4, vs4, hm6_4, hcfg_all, hb4, hlen4, hfl_all,
                                      hsp4, hm4⟩
            · ftactic =>
                -- `ok = false`: sparse mode still active
                have hsp1 : ProbeSparseInv F0 h1 vs1 :=
                  probeSparseInv_of_enterDense_fail hfr1 hsp hw1 (hwat1 hc) hnd1 hll1
                    hcl1 (hok_f hc) hgu23_1 hlm1
                have hm1_top : (Eq (h1.At hp) ⋆ (array64 (hp - 2304#64) ext1 ⋆
                    ArrSet h1 probeArrs vs1 ⋆ swpSchedRegion h1 ⋆ R)) m1 := by
                  unfold ProbeMem at hm1; framecalc using hm1
                clear hm1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hQ 20#64 h1 ext1 vs1 m1 hm6_1 hfr1.cfg hb1 hlen1 hfl1
                        (Or.inr rfl) (fun _ => probeSparseInv_inconsistent_unsat hsp1 hc)
                        (fun h1 => by simp at h1) (by unfold ProbeMem; framecalc using hm1_top)
                  · ftactic =>
                      exact ⟨h1, ext1, vs1, hm6_1, hfr1.cfg, hb1, hlen1, hfl1, hsp1,
                        by unfold ProbeMem; framecalc using hm1_top⟩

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

public theorem specs_sigs :
    Spec.specs.map SpecEntry.sig = Src.fns.map Fn.sig := by
  decide

private theorem mem_at {α : Type} (n : Nat) {x : α} {xs : List α}
    (h : xs[n]? = some x) : x ∈ xs :=
  List.mem_of_getElem? h

public theorem cert (Γ : Env) (hDeps : Γ.Sat deps) (hSelf : Γ.Sat Spec.specs) :
    TableImpl Γ Src.fns Spec.specs := by
  have hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec :=
    Env.Sat.has hDeps (mem_at 0 rfl) (by unfold factorStepsCapSpec; xfree)
  have hConn : Γ.Has "kissat_factor_connect_clauses" factorConnectClausesSpec :=
    Env.Sat.has hDeps (mem_at 1 rfl) (by unfold factorConnectClausesSpec; xfree)
  have hFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec :=
    Env.Sat.has hDeps (mem_at 2 rfl) (by unfold factorFlushLargeSpec; xfree)
  have hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec :=
    Env.Sat.has hDeps (mem_at 3 rfl) (by unfold factorHeapUpSpec; xfree)
  have hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec :=
    Env.Sat.has hDeps (mem_at 4 rfl) (by unfold factorHeapDownSpec; xfree)
  have hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec :=
    Env.Sat.has hDeps (mem_at 5 rfl) factorScanCandidatesSpec_xfree
  have hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec :=
    Env.Sat.has hDeps (mem_at 6 rfl) (by unfold factorPickCandidateSpec; xfree)
  have hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec :=
    Env.Sat.has hDeps (mem_at 7 rfl) (by unfold factorFilterRowSpec; xfree)
  have hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec :=
    Env.Sat.has hDeps (mem_at 8 rfl) (by unfold factorCommitSpec; xfree)
  have hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec :=
    Env.Sat.has hDeps (mem_at 9 rfl) (by unfold factorUpdateLiteralSpec; xfree)
  have hExtGet : Γ.Has "kissat_ext_get64" extGet64Spec :=
    Env.Sat.has hDeps (mem_at 10 rfl) (by unfold extGet64Spec; xfree)
  have hExtSet : Γ.Has "kissat_ext_set64" extSet64Spec :=
    Env.Sat.has hDeps (mem_at 11 rfl) (by unfold extSet64Spec; xfree)
  have hEnter : Γ.Has "kissat_enter_dense_mode_extended" enterDenseModeExtendedSpec :=
    Env.Sat.has hDeps (mem_at 12 rfl) enterDenseModeExtendedSpec_xfree
  have hResume : Γ.Has "kissat_resume_sparse_nosort" resumeSparseNosortSpec :=
    Env.Sat.has hDeps (mem_at 13 rfl) resumeSparseNosortSpec_xfree
  have hHop1 : Γ.Has "vibesat_sbva_vig3_hop1_lit" sbvaVig3Hop1Spec :=
    Env.Sat.has hSelf (mem_at 0 rfl) sbvaVig3Hop1Spec_xfree
  have hHop2 : Γ.Has "vibesat_sbva_vig3_hop2_lit" sbvaVig3Hop2Spec :=
    Env.Sat.has hSelf (mem_at 1 rfl) sbvaVig3Hop2Spec_xfree
  have hBuild : Γ.Has "vibesat_sbva_vig3_build" sbvaVig3BuildSpec :=
    Env.Sat.has hSelf (mem_at 2 rfl) sbvaVig3BuildSpec_xfree
  have hEval : Γ.Has "vibesat_sbva_vig3_eval" sbvaVig3EvalSpec :=
    Env.Sat.has hSelf (mem_at 3 rfl) sbvaVig3EvalSpec_xfree
  have hSbvaScan : Γ.Has "vibesat_sbva_scan_candidates" factorScanCandidatesSpec :=
    Env.Sat.has hSelf (mem_at 4 rfl) factorScanCandidatesSpec_xfree
  have hSbvaTry : Γ.Has "vibesat_sbva_try_literal" factorTryLiteralSpec :=
    Env.Sat.has hSelf (mem_at 5 rfl) factorTryLiteralSpec_xfree
  have hSbvaFac : Γ.Has "vibesat_sbva_factor" Factor.factorSpec :=
    Env.Sat.has hSelf (mem_at 6 rfl) factorSpec_xfree
  exact ⟨⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_vig3_hop1_lit_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_vig3_hop2_lit_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_vig3_build_wp Γ hHop1 hHop2⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_vig3_eval_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_scan_candidates_wp Γ hScan hBuild hEval⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_try_literal_wp Γ hCap hSbvaScan hPick hFilter hCommit⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      vibesat_sbva_factor_wp Γ hCap hConn hFlush hUp hDown hSbvaTry hUpd hExtGet hExtSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_sbva_preprocess_wp Γ hEnter hSbvaFac hResume⟩,
    trivial⟩

end LeanQbe.T.Examples.Vibesat.Sbva.Proofs
