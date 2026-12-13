/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Vibesat.Sbva.Src
public import LeanQbe.T.Examples.Vibesat.Sbva.Spec
public import LeanQbe.T.Examples.Vibesat.Sbva.ProofsVig
public import LeanQbe.T.Examples.Vibesat.Sbva.ProofsTryLit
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
import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_down
import LeanQbe.T.Examples.Kissat.Proofs.Factor.kissat_factor
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Probe.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters2
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# End-to-End FrameCalc WP Soundness Proofs for `SBVA` (`Vibesat.Sbva.Proofs`)

Proves (`<= std3`, `0` sorry) all `8` SBVA 3-hop structured BVA functions in `Vibesat.Sbva.Src`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Sbva.Proofs

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Proofs.Lib LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Probe LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Probe
open LeanQbe.T.Examples.Vibesat.Sbva.Src LeanQbe.T.Examples.Vibesat.Sbva.Spec
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

section
open LeanQbe.T.Examples.Kissat.Proofs.Factor

/-! ## 1a. `vibesat_sbva_try_literal` WP Proof -/

public theorem vibesat_sbva_try_literal_wp (Γ : Env)
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hScan : Γ.Has "vibesat_sbva_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec) :
    ∀ a m Q X, factorTryLiteralSpec a m Q X → Func.wp Γ vibesat_sbva_try_literal_body a m Q X :=
  ProofsTryLit.vibesat_sbva_try_literal_wp Γ hCap hScan hPick hFilter hCommit

/-! ## 1b. `vibesat_sbva_factor` WP Proof -/

private def simEnv (Γ : Env) : Env := fun f as rs xs m Q X =>
  if h : f = "kissat_bubble_down" ∧ as = [i64, i32] ∧ rs = [] then
    Heap.bubbleDownSpec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X
  else if h : f = "kissat_factor_try_literal" ∧ as = [i64, i32, i64] ∧ rs = [.bool] then
    Γ "vibesat_sbva_try_literal" [i64, i32, i64] [.bool] (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X
  else Γ f as rs xs m Q X

private theorem has_bd_self (Γ : Env) :
    (simEnv Γ).Has "kissat_bubble_down" Heap.bubbleDownSpec :=
  fun _ _ _ _ hs => by simp [simEnv]; exact hs

private theorem has_try_rename {Γ : Env}
    (h : Γ.Has "vibesat_sbva_try_literal" factorTryLiteralSpec) :
    (simEnv Γ).Has "kissat_factor_try_literal" factorTryLiteralSpec :=
  fun xs m Q X hs => by simp [simEnv]; exact h xs m Q X hs

private theorem has_sim_ne {Γ : Env} {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (hne1 : f ≠ "kissat_bubble_down") (hne2 : f ≠ "kissat_factor_try_literal") (h : Γ.Has f S) :
    (simEnv Γ).Has f S :=
  fun xs m Q X hs => by simp [simEnv, hne1, hne2]; exact h xs m Q X hs

mutual
private inductive DropUnbumpRel : ∀ {rs : List Ty}, Expr Val Cont rs → Expr Val Cont rs → Prop
  | ret {rs} (a : Tup (Arg Val) rs) : DropUnbumpRel (.ret a) (.ret a)
  | hlt {rs} : DropUnbumpRel (.hlt (rs := rs)) .hlt
  | let_ {bs rs} (op : Op Val bs) {k₁ k₂ : Tup Val bs → Expr Val Cont rs}
      (hk : ∀ v, DropUnbumpRel (k₁ v) (k₂ v)) : DropUnbumpRel (.let_ op k₁) (.let_ op k₂)
  | load {t rs} (a : Arg Val i64) {k₁ k₂ : Val t → Expr Val Cont rs}
      (hk : ∀ v, DropUnbumpRel (k₁ v) (k₂ v)) : DropUnbumpRel (.load t a k₁) (.load t a k₂)
  | store {t rs} (v : Arg Val t) (a : Arg Val i64) {k₁ k₂ : Expr Val Cont rs}
      (hk : DropUnbumpRel k₁ k₂) : DropUnbumpRel (.store v a k₁) (.store v a k₂)
  | jnz {rs} (c : Arg Val .bool) {t₁ t₂ e₁ e₂ : Expr Val Cont rs} (ht : DropUnbumpRel t₁ t₂)
      (he : DropUnbumpRel e₁ e₂) : DropUnbumpRel (.jnz c t₁ e₁) (.jnz c t₂ e₂)
  | jump {ts rs} (j : Cont ts) (as : Tup (Arg Val) ts) :
      DropUnbumpRel (.jump (rs := rs) j as) (.jump j as)
  | group {rs bss} {bs₁ bs₂ : Tup Cont bss → Blocks Val Cont rs bss}
      {e₁ e₂ : Tup Cont bss → Expr Val Cont rs} (hbs : ∀ js, DropUnbumpBlocksRel (bs₁ js) (bs₂ js))
      (he : ∀ js, DropUnbumpRel (e₁ js) (e₂ js)) : DropUnbumpRel (.group bs₁ e₁) (.group bs₂ e₂)
  | call {as bs rs} (f : Sym) (args : Tup (Arg Val) as) {k₁ k₂ : Tup Val bs → Expr Val Cont rs}
      (hne1 : f ≠ "kissat_bubble_down") (hne2 : f ≠ "kissat_factor_try_literal")
      (hk : ∀ v, DropUnbumpRel (k₁ v) (k₂ v)) :
      DropUnbumpRel (.call f args k₁) (.call f args k₂)
  | rename_try_lit {rs} (args : Tup (Arg Val) [i64, i32, i64])
      {k₁ k₂ : Tup Val [.bool] → Expr Val Cont rs} (hk : ∀ v, DropUnbumpRel (k₁ v) (k₂ v)) :
      DropUnbumpRel (.call (as := [i64, i32, i64]) (bs := [.bool]) "kissat_factor_try_literal"
        args k₁)
        (.call (as := [i64, i32, i64]) (bs := [.bool]) "vibesat_sbva_try_literal" args k₂)
  | drop_bubble_down {rs} (hp fi : Val i64) {k₁ k₂ : Expr Val Cont rs}
      (hk : DropUnbumpRel k₁ k₂) :
      DropUnbumpRel
        (.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var fi, PUnit.unit) }
          fun p3 => .call (as := [i64, i32]) (bs := []) "kissat_bubble_down"
            (Arg.var hp, Arg.var p3.fst, PUnit.unit) fun _ => k₁)
        k₂

private inductive DropUnbumpBlocksRel :
    ∀ {rs : List Ty} {bss : List (List Ty)}, Blocks Val Cont rs bss → Blocks Val Cont rs bss → Prop
  | nil {rs} : DropUnbumpBlocksRel (rs := rs) .nil .nil
  | cons {rs ts bss} {b₁ b₂ : Tup Val ts → Expr Val Cont rs} {bs₁ bs₂ : Blocks Val Cont rs bss}
      (hb : ∀ xs, DropUnbumpRel (b₁ xs) (b₂ xs)) (hbs : DropUnbumpBlocksRel bs₁ bs₂) :
      DropUnbumpBlocksRel (.cons b₁ bs₁) (.cons b₂ bs₂)
end

mutual
private theorem closed_dropUnbump {Γ : Env} {X : XPost} :
    ∀ {rs bss} {bs₁ bs₂ : Blocks Val Cont rs bss} {Q : Post rs} {Js : Tup Cont bss},
      DropUnbumpBlocksRel bs₁ bs₂ → Closed Γ Q X bs₂ Js → Closed (simEnv Γ) Q X bs₁ Js
  | _, [], .nil, .nil, _, (), .nil, _ => trivial
  | _, _ :: _, .cons _ _, .cons _ _, _, (_, _), .cons hb hbs, hcl =>
    ⟨fun xs m hm => hcl.1 xs m (wp_dropUnbump (hb xs) hm), closed_dropUnbump hbs hcl.2⟩

private theorem wp_dropUnbump {Γ : Env} {X : XPost} :
    ∀ {rs} {e₁ e₂ : Expr Val Cont rs}, DropUnbumpRel e₁ e₂ →
      ∀ {Q : Post rs} {m : Mem 64}, wp (simEnv Γ) Q X e₁ m → wp Γ Q X e₂ m
  | _, _, _, .ret _, _, _, h | _, _, _, .hlt, _, _, h | _, _, _, .jump _ _, _, _, h => h
  | _, _, _, .let_ _ hk, _, _, h => Op.wp_mono (fun r hr => wp_dropUnbump (hk r) hr) h
  | _, _, _, .load _ hk, _, _, ⟨v, hv, h⟩ => ⟨v, hv, wp_dropUnbump (hk v) h⟩
  | _, _, _, .store _ _ hk, _, _, ⟨hs, h⟩ => ⟨hs, wp_dropUnbump hk h⟩
  | _, _, _, .jnz _ ht he, _, _, ⟨h1, h2⟩ =>
    ⟨fun hc => wp_dropUnbump ht (h1 hc), fun hc => wp_dropUnbump he (h2 hc)⟩
  | _, _, _, .group hbs he, _, _, h =>
    fun Js hcl => wp_dropUnbump (he Js) (h Js (closed_dropUnbump (hbs Js) hcl))
  | _, _, _, .call f _ hne1 hne2 hk, _, _, ⟨P, E, hcall, hP, hE⟩ =>
    ⟨P, E, by simpa [simEnv, hne1, hne2] using hcall,
      fun r m' hp => wp_dropUnbump (hk r) (hP r m' hp), hE⟩
  | _, _, _, .rename_try_lit _ hk, _, _, ⟨P, E, hcall, hP, hE⟩ =>
    ⟨P, E, by simpa [simEnv] using hcall,
      fun r m' hp => wp_dropUnbump (hk r) (hP r m' hp), hE⟩
  | _, _, _, .drop_bubble_down _ _ hk, _, _, h => by
    dsimp only [wp, Op.wp, OpCode.wp, lift1, vals, Arg.val] at h
    rcases h with ⟨P, E, hcall, hP, _⟩
    simp only [simEnv] at hcall
    rcases hcall with ⟨_, hp, ps, _, _, _, hm, hpost⟩
    exact wp_dropUnbump hk (hP () _ (hpost hp ps _ rfl rfl hm))
end

private theorem sbva_factor_rel (hp budget : BitVec 64) :
    DropUnbumpRel (Kissat.Src.Factor.kissat_factor_body Val Cont (hp, budget, ()))
      (vibesat_sbva_factor_body Val Cont (hp, budget, ())) := by
  dsimp only [Kissat.Src.Factor.kissat_factor_body, vibesat_sbva_factor_body]
  repeat (first
    | exact DropUnbumpRel.ret _ | exact DropUnbumpRel.hlt | exact DropUnbumpRel.jump _ _
    | refine DropUnbumpRel.drop_bubble_down _ _ ?_
    | refine DropUnbumpRel.let_ _ (fun _ => ?_)
    | refine DropUnbumpRel.load _ (fun _ => ?_)
    | refine DropUnbumpRel.store _ _ ?_
    | refine DropUnbumpRel.jnz _ ?_ ?_
    | refine DropUnbumpRel.group (fun _ => ?_) (fun _ => ?_)
    | refine DropUnbumpRel.rename_try_lit _ (fun _ => ?_)
    | refine DropUnbumpRel.call _ _ (by decide) (by decide) (fun _ => ?_)
    | exact DropUnbumpBlocksRel.nil | refine DropUnbumpBlocksRel.cons (fun _ => ?_) ?_)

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
  rintro ⟨hp, budget, ⟨⟩⟩ m Q X hs
  exact wp_dropUnbump (sbva_factor_rel hp budget) <|
    kissat_factor_wp (simEnv Γ)
      (has_sim_ne (by decide) (by decide) hCap)
      (has_sim_ne (by decide) (by decide) hConn)
      (has_sim_ne (by decide) (by decide) hFlush)
      (has_bd_self Γ)
      (has_sim_ne (by decide) (by decide) hUp)
      (has_sim_ne (by decide) (by decide) hDown)
      (has_try_rename hTry)
      (has_sim_ne (by decide) (by decide) hUpd)
      (has_sim_ne (by decide) (by decide) hExtGet)
      (has_sim_ne (by decide) (by decide) hExtSet)
      (hp, budget, ()) m Q X hs

end

/-! ## 2. `vibesat_sbva_preprocess` WP Proof -/

set_option framecalc.fcall.v2 true
open scoped LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

fc_unfold ProbeMem

private abbrev FlagMem (hp : BitVec 64) (h1 : FullHdr) (ext1 : List (BitVec 64))
    (vs1 : ArrVals) (R : Mem 64 → Prop) (fl : List (BitVec 32)) : Mem 64 → Prop :=
  Eq (h1.At hp) ⋆ array (t := i8) h1.values vs1.values ⋆ array (t := i32) h1.flags fl ⋆
    (array64 (hp - 2304#64) ext1 ⋆
      ArrSet h1 (probeArrs.filter (· ∉ [.values, .flags])) vs1 ⋆ swpSchedRegion h1 ⋆ R)
fc_unfold FlagMem

private theorem probeDenseInv_set_flags {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {fl' : List (BitVec 32)} (hdn : ProbeDenseInv F0 h vs) :
    ProbeDenseInv F0 h (vs.set .flags fl') :=
  let ⟨F_cur, hdW⟩ := hdn; ⟨F_cur, { hdW with witness := { hdW.witness with } }⟩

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
    ∀ a m Q X, sbvaPreprocessSpec a m Q X → Func.wp Γ vibesat_sbva_preprocess_body a m Q X := by
  rintro ⟨hp, budget, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hlen, hsp, hm, hQ⟩
  have hret1 : Q (1#64, ()) m :=
    hQ 1#64 h ext vs m hm6 (FullHdr.CfgEq.refl h) hb hlen (Nat.le_refl _)
      (Or.inl rfl) (fun h20 => by simp at h20) (fun _ => hsp) hm
  have hret20 : h.inconsistent ≠ 0#64 → Q (20#64, ()) m := fun hinc =>
    hQ 20#64 h ext vs m hm6 (FullHdr.CfgEq.refl h) hb hlen (Nat.le_refl _)
      (Or.inr rfl) (fun _ => probeSparseInv_inconsistent_unsat hsp hinc)
      (fun h1 => by simp at h1) hm
  unfold Func.wp vibesat_sbva_preprocess_body; sym =>
    fsteps_nogrp
    · ftactic => exact hret20 hc
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic => exact hret1
    · fjoin0! (fun m_fin => ∃ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals),
        M6Geom hp ext' ∧ h.CfgEq h' ∧ ProbeHdrBounds h' ∧ ArrLensOk h' probeArrs vs' ∧
        h'.fuel.toNat ≤ h.fuel.toNat ∧ ProbeSparseInv F0 h' vs' ∧
          (ProbeMem hp h' ext' vs' ⋆ R) m_fin)
      · fsteps_nogrp; · ftactic =>
          exact hQ 1#64 _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_› (Or.inl rfl) (fun h20 => by simp at h20)
            (fun _ => ‹_›) ‹_›
      · ftactic =>
          have ⟨F_cur, hspW⟩ := hsp; have _ := hb.dense; have _ := hb.caps
          have _ : ∃ F_cur, CoreWitnessInv F0 F_cur h vs := ⟨F_cur, hspW.witness⟩
          have _ := hspW.watch_ok; have _ := hspW.arena_nodup; have _ := hspW.last_learned
          have _ := hspW.first_red_ok
          have _ : h.dense_mode ≠ 0#64 → h.oom = 0#64 := fun hdnz => absurd hspW.dense_zero hdnz
        fcall! hEnter using hm; ftactic =>
          have hfr1 := ‹DenseHdrFrame h _›
          let h1 := frameHdr hfr1; let ext1 := relExt ‹M6ExtW2aRel ext _›
          let vs1_e := lensVals ‹ArrLensOk h1 enterDenseArrs _›
          let vs1 := mergeArrVals enterDenseArrs vs1_e vs
          replace hm := norm_post_hm hfr1.cfg (vs1 := vs1) rfl hm
          have hb1 := probeHdrBounds_of_denseFrame hfr1 ‹_› hb
          have hlen1 := arrLensOk_merge_sub hfr1.cfg ‹_› hlen
        fsteps_nogrp
        · ftactic =>
            have hdn1 : ProbeDenseInv F0 h1 vs1 :=
              probeDenseInv_of_enterDense hfr1 hsp ⟨_, ‹CoreWitnessInv F0 _ h1 vs1_e›⟩
                ‹_› ‹_› ‹_› ‹_› (‹_ = true → _› ‹_›) ‹_› ‹_›
            have hvals1_len : vs1.values.length = 2 * h1.max_vars.toNat := hlen1 .values (by decide)
            have hfl1_len : vs1.flags.length = h1.max_vars.toNat := hlen1 .flags (by decide)
            have hcv1_le := hb1.dense.cur_vars_le; have hmx1_lt := hb1.dense.max_vars_lt
            unfold dimacsBound at hmx1_lt; fbox_ctx hctx := [hdn1, hb1, hlen1]
          floop_inv
            (inv := fun (v, ()) m2 => v.toNat ≤ h1.cur_vars.toNat ∧
              ∃ fl2, fl2.length = vs1.flags.length ∧ FlagMem hp h1 ext1 vs1 R fl2 m2)
            (μ := fun (v, ()) => h1.cur_vars.toNat - v.toNat)
          · fsteps_nogrp; · ftactic =>
              refine ⟨Nat.zero_le _, vs1.flags, rfl, ?_⟩
              unfold ProbeMem at hm; fcarve [.values, .flags] at hm
              simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm; framecalc using hm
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
            · funbox_ctx hctx => [hdn1, hb1, hlen1]; ftactic =>
                refine bind_wp_mem fun m2 hm2_eq => ?_; subst hm2_eq
                have hfl2_len := ‹List.length _ = vs1.flags.length›; let fl2 := lenList hfl2_len
                have hm2_p : (ProbeMem hp h1 ext1 (vs1.set .flags fl2) ⋆ R) m2 := by
                  unfold ProbeMem; fcarve [.values, .flags]
                  rw [show ArrSet h1 (probeArrs.filter (· ∉ [.values,
                    .flags])) (vs1.set .flags fl2) =
                    ArrSet h1 (probeArrs.filter (· ∉ [.values, .flags])) vs1 by arr_congr]
                  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]; framecalc
                refine wp_call_of_spec _ _ (hFactor (hp, budget, ()) m2 _ X
                  (Kissat.Proofs.Full.probe_factor_le (hp, budget, ()) m2 _ X
                    ⟨F0, h1, ext1, _, R, ‹M6Geom hp ext1›, hb1,
                     arrLensOk_set hlen1 .flags fl2 (hfl2_len.trans (hlen1 .flags (by decide))),
                     probeDenseInv_set_flags hdn1, by simpa [probeEmpFrame, sep_emp] using hm2_p,
                       ?_⟩))
                intro _rf h2 vs3 m3 hcfg2 hb2 hlen3 hdn3 _hcv2 hfl2 _hrf _hm20 hm3_raw
                have hm3 : (ProbeMem hp h2 ext1 vs3 ⋆ R) m3 := by
                  simpa [probeEmpFrame, sep_emp] using hm3_raw
                clear hm2_p hm3_raw; have ⟨F_cur3, hdW3⟩ := hdn3
                have _ := hb2.dense; have _ := hb2.caps
                have _ : Level0WitnessInv F0 F_cur3 h2 vs3 :=
                  hdW3.witness.toLevel0 hdW3.cur_level_zero
                have _ := hdW3.arena_nodup; have _ := hdW3.last_learned
                have _ := hdW3.first_red_ok; have _ := hdW3.dense_nz
                sym =>
                  fcall! hResume using hm3; ftactic =>
                    have hfr4 := ‹DenseHdrFrame h2 _›
                    let h4 := frameHdr hfr4; let ext4 := relExt ‹M6ExtW2aRel ext1 _›
                    let vs4_r := lensVals ‹ArrLensOk h4 resumeSparseArrs _›
                    let vs4 := mergeArrVals resumeSparseArrs vs4_r vs3
                    replace hm := norm_post_hm hfr4.cfg (vs1 := vs4) rfl hm
                    have hb4 := probeHdrBounds_of_denseFrame hfr4 ‹_› hb2
                    have hlen4 := arrLensOk_merge_sub hfr4.cfg ‹_› hlen3
                    have hcfg_all := (hfr1.cfg.trans hcfg2).trans hfr4.cfg
                    have hfl_all := Nat.le_trans ‹h4.fuel.toNat ≤ h2.fuel.toNat›
                      (Nat.le_trans hfl2 ‹h1.fuel.toNat ≤ h.fuel.toNat›)
                  fsteps_nogrp
                  · ftactic =>
                      exact hQ 20#64 h4 ext4 vs4 _ ‹_› hcfg_all hb4 hlen4 hfl_all (Or.inr rfl)
                        (fun _ => ‹_ = 20#64 → F0.Unsat› (by dsimp [h4] at *; c0_grind))
                        (fun h1 => by simp at h1) hm
                  · ftactic => exact ⟨h4, ext4, vs4, ‹_›, hcfg_all, hb4, hlen4, hfl_all,
                      probeSparseInv_of_resume hfr4 hdn3 ⟨_, ‹Level0WitnessInv F0 _ h4 vs4_r›⟩
                        (‹_ ≠ 20#64 → _› (by dsimp [h4] at *; c0_grind)) ‹_› ‹_› ‹_› ‹_› ‹_›, hm⟩
        · ftactic =>
            have hsp1 :=
              probeSparseInv_of_enterDense_fail hfr1 hsp ⟨_, ‹CoreWitnessInv F0 _ h1 vs1_e›⟩
              (‹_ = false → _› ‹_›) ‹_› ‹_› ‹_› ‹_› (‹_ = false → _› ‹_›) ‹_› ‹_›
            exact hQ 20#64 h1 ext1 vs1 _ ‹_› hfr1.cfg hb1 hlen1 ‹h1.fuel.toNat ≤ h.fuel.toNat›
              (Or.inr rfl) (fun _ => probeSparseInv_inconsistent_unsat hsp1 hc) (fun h1 =>
                by simp at h1) hm
        · ftactic =>
            have hsp1 :=
              probeSparseInv_of_enterDense_fail hfr1 hsp ⟨_, ‹CoreWitnessInv F0 _ h1 vs1_e›⟩
              (‹_ = false → _› ‹_›) ‹_› ‹_› ‹_› ‹_› (‹_ = false → _› ‹_›) ‹_› ‹_›
            exact ⟨h1, ext1, vs1, ‹_›, hfr1.cfg, hb1, hlen1, ‹h1.fuel.toNat ≤ h.fuel.toNat›, hsp1,
              hm⟩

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
