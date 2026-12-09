/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Full
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubBvp3
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import Init.Omega

/-!
# Sundance Top-Level Driver WP Proof (`HelpersDriver`)

FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` bumps) for `sundance_check_bytes`, linking all 9 verified checker
components (`sc_validate_prob`, `sc_validate_cert`, `sc_check_tseitin`, `sc_check_dt_quant`,
`sc_check_sub_cc`, `sc_check_sub_lfk`, `sc_check_sub_bvp`, `sc_check_sub_lia_bb`,
`sc_check_sub_lrat`) and proving `rc = 1#64 → ∃ prob, decodeProbBytes? probBytes = some prob ∧
SundanceUnsat prob`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Proofs.Lib

public section

/-! ## 1. Pure Soundness & State-Update Helpers -/

private theorem factsSound_zero {prob : SundanceProb} {cert : SundanceCert}
    (hlift : ∀ M₀ : Model (probToSig prob), evalProb prob M₀ →
      EvalProbInExt prob cert (liftCertModel prob cert M₀))
    (ft : List (BitVec 32)) :
    FactsSound prob cert ft 0 :=
  fun M₀ hM₀ =>
    ⟨liftCertModel prob cert M₀, hlift M₀ hM₀, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

private theorem factsSound_step {prob : SundanceProb} {cert : SundanceCert}
    {ft : List (BitVec 32)} {s : Nat} {step : DecodedStep}
    (hs : s < ft.length) (hrep : replayScopesTo? cert s = some ([], []))
    (hprev : FactsSound prob cert ft s)
    (hstep : cert.steps[s]? = some step)
    (hsound : StepConclSound prob cert ft s) :
    FactsSound prob cert (ft.set s step.hdr.concl.toBitVec) (s + 1) := by
  intro M₀ hM₀
  obtain ⟨M, hext, hlive⟩ := hprev M₀ hM₀
  have hsc : activeScopesAt cert s = [] := activeScopesAt_of_empty hrep
  refine ⟨M, hext, fun k hk => ?_⟩
  by_cases hlt : k < s
  · have hget : (ft.set s step.hdr.concl.toBitVec).getD k 0xFFFFFFFF#32 =
        ft.getD k 0xFFFFFFFF#32 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : s ≠ k)]
    dsimp only; rw [hget]; intro hne _
    exact hlive k hlt hne (by rw [hsc]; exact activeScopesHold_nil _ _ _)
  · have hkEq : k = s := by omega
    subst hkEq
    have hget : (ft.set k step.hdr.concl.toBitVec).getD k 0xFFFFFFFF#32 =
        step.hdr.concl.toBitVec := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self hs, Option.getD_some]
    dsimp only
    rw [hget]
    intro _ _
    obtain ⟨step', hstep', hconcl⟩ := hsound
    rw [hstep, Option.some.injEq] at hstep'; subst hstep'
    exact hconcl M hext (by rw [hsc]; intro _ hmem; cases hmem)
      (fun j hj hne _ => hlive j hj hne (by rw [hsc]; exact activeScopesHold_nil _ _ _))

private theorem arity_eq_inline0 {a : ArityCode} (h : a.toUInt16.toNat = 0) : a = .inline0 := by
  cases a <;> simp [ArityCode.toUInt16] at h; rfl

private theorem wp_let_cmp_uge_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a c : BitVec 64} {et ef : Expr Val Cont [i64]}
    (ht : c.toNat ≤ a.toNat → wp Γ Q X et m)
    (hf : a.toNat < c.toNat → wp Γ Q X ef m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var a, Arg.imm c, ()))
      fun ⟨r, ⟨⟩⟩ => .jnz (Arg.var r) et ef) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact ht (by assumption)
    · tactic => exact hf (by omega)

private theorem wp_let_cmp_ule_imm_split {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a c : BitVec 64} {et ef : Expr Val Cont [i64]}
    (ht : a.toNat ≤ c.toNat → wp Γ Q X et m)
    (hf : c.toNat < a.toNat → wp Γ Q X ef m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (Arg.var a, Arg.imm c, ()))
      fun ⟨r, ⟨⟩⟩ => .jnz (Arg.var r) et ef) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact ht (by assumption)
    · tactic => exact hf (by omega)

private theorem sundanceStateAt_eq_cells16 (wp0 : BitVec 64) (st : SundanceStateView) :
    SundanceStateAt wp0 st =
      (cell64 wp0 st.probPtr ⋆ cell64 (wp0 + 8#64) st.probLen ⋆
       cell64 (wp0 + 16#64) st.certPtr ⋆ cell64 (wp0 + 24#64) st.certLen ⋆
       cell64 (wp0 + 32#64) st.workPtr ⋆ cell64 (wp0 + 40#64) st.workLen ⋆
       cell64 (wp0 + 48#64) st.nProbNodes ⋆ cell64 (wp0 + 56#64) st.nCertNodes ⋆
       cell64 (wp0 + 64#64) st.nSteps ⋆ cell64 (wp0 + 72#64) st.maxDepth ⋆
       cell64 (wp0 + 80#64) st.factOff ⋆ cell64 (wp0 + 88#64) st.scopeOff ⋆
       cell64 (wp0 + 96#64) st.litMapOff ⋆ cell64 (wp0 + 104#64) st.subWorkOff ⋆
       cell64 (wp0 + 112#64) st.subWorkLen ⋆ cell64 (wp0 + 120#64) st.curStep) := by
  unfold SundanceStateAt SundanceStateView.toWords64
  rw [array_cons, array_cons, array_cons, array_cons, array_cons, array_cons, array_cons,
      array_cons, array_cons, array_cons, array_cons, array_cons, array_cons, array_cons,
      array_cons, array_cons, array_nil, sep_emp]
  have h1 : BitVec.ofNat 64 i64.bytes = 8#64 := rfl
  rw [h1]
  have h2 : wp0 + 8#64 + 8#64 = wp0 + 16#64 := by bv_omega
  have h3 : wp0 + 16#64 + 8#64 = wp0 + 24#64 := by bv_omega
  have h4 : wp0 + 24#64 + 8#64 = wp0 + 32#64 := by bv_omega
  have h5 : wp0 + 32#64 + 8#64 = wp0 + 40#64 := by bv_omega
  have h6 : wp0 + 40#64 + 8#64 = wp0 + 48#64 := by bv_omega
  have h7 : wp0 + 48#64 + 8#64 = wp0 + 56#64 := by bv_omega
  have h8 : wp0 + 56#64 + 8#64 = wp0 + 64#64 := by bv_omega
  have h9 : wp0 + 64#64 + 8#64 = wp0 + 72#64 := by bv_omega
  have h10 : wp0 + 72#64 + 8#64 = wp0 + 80#64 := by bv_omega
  have h11 : wp0 + 80#64 + 8#64 = wp0 + 88#64 := by bv_omega
  have h12 : wp0 + 88#64 + 8#64 = wp0 + 96#64 := by bv_omega
  have h13 : wp0 + 96#64 + 8#64 = wp0 + 104#64 := by bv_omega
  have h14 : wp0 + 104#64 + 8#64 = wp0 + 112#64 := by bv_omega
  have h15 : wp0 + 112#64 + 8#64 = wp0 + 120#64 := by bv_omega
  rw [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  funext m; apply propext
  exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

private theorem wp_store_state16 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {wp0 : BitVec 64} {st0 st1 : SundanceStateView} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hcur : st1.curStep = 0#64)
    (hm : (SundanceStateAt wp0 st0 ⋆ R) m)
    (hk : ∀ m', (SundanceStateAt wp0 st1 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) (Arg.var st1.probPtr) (Arg.var wp0)
      (.let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 8, ())) fun p1 =>
       .store (t := i64) (Arg.var st1.probLen) (Arg.var p1.fst)
      (.let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 16, ())) fun p2 =>
       .store (t := i64) (Arg.var st1.certPtr) (Arg.var p2.fst)
      (.let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 24, ())) fun p3 =>
       .store (t := i64) (Arg.var st1.certLen) (Arg.var p3.fst)
      (.let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 32, ())) fun p4 =>
       .store (t := i64) (Arg.var st1.workPtr) (Arg.var p4.fst)
      (.let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 40, ())) fun p5 =>
       .store (t := i64) (Arg.var st1.workLen) (Arg.var p5.fst)
      (.let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 48, ())) fun p6 =>
       .store (t := i64) (Arg.var st1.nProbNodes) (Arg.var p6.fst)
      (.let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 56, ())) fun p7 =>
       .store (t := i64) (Arg.var st1.nCertNodes) (Arg.var p7.fst)
      (.let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 64, ())) fun p8 =>
       .store (t := i64) (Arg.var st1.nSteps) (Arg.var p8.fst)
      (.let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 72, ())) fun p9 =>
       .store (t := i64) (Arg.var st1.maxDepth) (Arg.var p9.fst)
      (.let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 80, ())) fun p10 =>
       .store (t := i64) (Arg.var st1.factOff) (Arg.var p10.fst)
      (.let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 88, ())) fun p11 =>
       .store (t := i64) (Arg.var st1.scopeOff) (Arg.var p11.fst)
      (.let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 96, ())) fun p12 =>
       .store (t := i64) (Arg.var st1.litMapOff) (Arg.var p12.fst)
      (.let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 104, ())) fun p13 =>
       .store (t := i64) (Arg.var st1.subWorkOff) (Arg.var p13.fst)
      (.let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 112, ())) fun p14 =>
       .store (t := i64) (Arg.var st1.subWorkLen) (Arg.var p14.fst)
      (.let_ (Op.mk (.add i64) (Arg.var wp0, Arg.imm 120, ())) fun p15 =>
       .store (t := i64) (Arg.imm 0) (Arg.var p15.fst) k)))))))))))))))) m := by
  rw [sundanceStateAt_eq_cells16] at hm
  sym =>
    fsteps_nogrp
    tactic =>
      refine hk _ ?_
      rw [sundanceStateAt_eq_cells16, hcur]
      framecalc

private theorem wp_store_curStep {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {st : SundanceStateView} {s : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hm : (SundanceStateAt st.workPtr st ⋆ R) m)
    (hk : ∀ m', (SundanceStateAt st.workPtr { st with curStep := s } ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 120, ())) fun p =>
      .store (t := i64) (Arg.var s) (Arg.var p.fst) k) m := by
  have h15 : (cell64 (st.workPtr + 120#64) st.curStep ⋆
      (array (t := i64) st.workPtr (st.toWords64.take 15) ⋆ R)) m := by
    have hsplit : st.toWords64 = st.toWords64.take 15 ++ [st.curStep] := rfl
    have h0 : (array (t := i64) st.workPtr st.toWords64 ⋆ R) m := hm
    rw [hsplit, array_append, array_cons, array_nil] at h0
    have hl : (Ty.bytes i64) * (st.toWords64.take 15).length = 120 := rfl
    rw [hl] at h0; framecalc using h0
  sym =>
    fsteps_nogrp
    tactic =>
      refine hk _ ?_
      have hsplit' : ({ st with curStep := s }).toWords64 = st.toWords64.take 15 ++ [s] := rfl
      unfold SundanceStateAt
      rw [hsplit', array_append, array_cons, array_nil]
      have hl : (Ty.bytes i64) * (st.toWords64.take 15).length = 120 := rfl
      rw [hl]; framecalc

private theorem wp_store_fact_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {factPtr iBv : BitVec 64} {v32 : BitVec 32} {ft : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hi : iBv.toNat < ft.length) (h30 : ft.length < 2 ^ 30)
    (hm : (array (t := i32) factPtr ft ⋆ R) m)
    (hk : ∀ m', (array (t := i32) factPtr (ft.set iBv.toNat v32) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var iBv, Arg.imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var factPtr, Arg.var o.fst, ())) fun p =>
      .store (t := i32) (Arg.imm v32) (Arg.var p.fst) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      have hdiv : (iBv * 4#64).toNat / 4 = iBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      refine hk _ ?_; rw [hdiv] at *; framecalc

private theorem wp_store_fact_trunc {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {factPtr sBv conclBv : BitVec 64} {ft : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hs : sBv.toNat < ft.length) (h30 : ft.length < 2 ^ 30)
    (hm : (array (t := i32) factPtr ft ⋆ R) m)
    (hk : ∀ m', (array (t := i32) factPtr (ft.set sBv.toNat (conclBv.truncate 32)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var sBv, Arg.imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var factPtr, Arg.var o.fst, ())) fun p =>
      .let_ (Op.mk (.trunc 64 32) (Arg.var conclBv, ())) fun c32 =>
      .store (t := i32) (Arg.var c32.fst) (Arg.var p.fst) k) m := by
  sym =>
    fsteps_nogrp
    tactic =>
      have hdiv : (sBv * 4#64).toNat / 4 = sBv.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
      refine hk _ ?_; rw [hdiv] at *; framecalc

/-! ## 2. Call Wrappers for the 9 Verified Checker Components -/

private theorem wp_validate_prob_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hVP : Γ.Has "sc_validate_prob" scValidateProbSpec)
    {workPtr probPtr probLen : BitVec 64} {st0 : SundanceStateView}
    {probBytes : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hpl : probLen.toNat = probBytes.length) (hfit : probPtr.toNat + probBytes.length < 2 ^ 64)
    (hm : (SundanceStateAt workPtr st0 ⋆ bytes probPtr probBytes ⋆ R) m)
    (hk : ∀ rc st' m', (rc = 0#64 ∨ rc = 1#64) →
      (SundanceStateAt workPtr st' ⋆ bytes probPtr probBytes ⋆ R) m' →
      (rc = 1#64 → ∃ prob, decodeProbBytes? probBytes = some prob ∧ ProbDagWf prob ∧
        st'.probPtr = probPtr ∧ st'.probLen = probLen ∧ st'.nProbNodes.toNat = prob.nodes.size) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "sc_validate_prob"
      (Arg.var workPtr, Arg.var probPtr, Arg.var probLen, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hVP (workPtr, probPtr, probLen, ()) m _ X ⟨st0, probBytes, R, hpl, hfit, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_validate_cert_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hVC : Γ.Has "sc_validate_cert" scValidateCertSpec)
    {workPtr certPtr certLen : BitVec 64} {st1 : SundanceStateView} {prob : SundanceProb}
    {probBytes certBytes : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hcl : certLen.toNat = certBytes.length) (hfit : certPtr.toNat + certBytes.length < 2 ^ 64)
    (hm : (SundanceStateAt workPtr st1 ⋆ bytes st1.probPtr probBytes ⋆
      bytes certPtr certBytes ⋆ R) m)
    (hk : ∀ rc st' m', (rc = 0#64 ∨ rc = 1#64) →
      (SundanceStateAt workPtr st' ⋆ bytes st1.probPtr probBytes ⋆ bytes certPtr certBytes ⋆ R) m' →
      (rc = 1#64 → ∃ cert, decodeCertBytes? certBytes = some cert ∧ CertDagWf prob cert ∧
        (∀ M₀ : Model (probToSig prob),
          evalProb prob M₀ → EvalProbInExt prob cert (liftCertModel prob cert M₀)) ∧
        st'.certPtr = certPtr ∧ st'.certLen = certLen ∧ st'.nSteps.toNat = cert.steps.size) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "sc_validate_cert"
      (Arg.var workPtr, Arg.var certPtr, Arg.var certLen, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hVC (workPtr, certPtr, certLen, ()) m _ X
      ⟨st1, prob, probBytes, certBytes, R, hprob, hwf, hcl, hfit, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_sub_step_concl_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {name : Sym} {spec : Spec [i64, i64] [i64]}
    {st : SundanceStateView} {sBv : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hHas : Γ.Has name spec)
    (hspec : spec (st.workPtr, sBv, ()) m
      (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) name
      (Arg.var st.workPtr, Arg.var sBv, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X, hHas _ m _ X hspec,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_drv_next_pos {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {stepPos np na : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (stepPos + 4#64 + np + na, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var stepPos, Arg.imm 4, ())) fun s1 =>
      .let_ (Op.mk (.add i64) (Arg.var s1.fst, Arg.var np, ())) fun s2 =>
      .let_ (Op.mk (.add i64) (Arg.var s2.fst, Arg.var na, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_drv_soff {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {stepOff stepPos : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (stepOff + stepPos * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var stepPos, Arg.imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var stepOff, Arg.var o.fst, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_drv_align_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAlign8 : Γ.Has "sc_align8" scAlign8Spec)
    {base cnt stride : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (scAlign8Bv (base + cnt * stride), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var cnt, Arg.imm stride, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var base, Arg.var o.fst, ())) fun s =>
      .call (as := [i64]) (bs := [i64]) "sc_align8" (Arg.var s.fst, ()) k) m := by
  sym => fsteps_nogrp; tactic => exact wp_align8_at hAlign8 hk

private theorem wp_drv_subwork_len {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {workLen subOff : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (((workLen - subOff) >>> (3 : Nat)) <<< (3 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (Arg.var workLen, Arg.var subOff, ())) fun d =>
      .let_ (Op.mk (.lshr i64) (Arg.var d.fst, Arg.imm 3, ())) fun s =>
      .let_ (Op.mk (.shl i64) (Arg.var s.fst, Arg.imm 3, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem drv_subwork_len_toNat {workLen subOff : BitVec 64}
    (hle : subOff.toNat ≤ workLen.toNat) :
    (((workLen - subOff) >>> (3 : Nat)) <<< (3 : Nat)).toNat =
      8 * ((workLen.toNat - subOff.toNat) / 8) := by
  have hd : (workLen - subOff).toNat = workLen.toNat - subOff.toNat := bv64_sub_toNat_eq hle
  have hr : ((workLen - subOff) >>> (3 : Nat)).toNat = (workLen.toNat - subOff.toNat) / 8 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hd]
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hr,
    Nat.mod_eq_of_lt (by have := workLen.isLt; omega)]
  omega

private theorem wp_drv_check_boolFalse {Γ : Env} {Q : Post [i64]} {X : XPost} {mF : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {prob : SundanceProb} {cert : SundanceCert} {probBytes : List UInt8}
    {ftS : List (BitVec 32)} {step : DecodedStep} {sIdx : Nat}
    {probPtr sortOff nodeOff nPnodesBv conclBv : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hnpnE : nPnodesBv.toNat = prob.nodes.size)
    (hsoEq : sortOff.toNat = prob.hdr.layout.sortOff)
    (hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hstepAt : cert.steps[sIdx]? = some step)
    (hconclE : conclBv.toNat = step.hdr.concl.toNat)
    (hrep : replayScopesTo? cert sIdx = some ([], []))
    (hfactsS : FactsSound prob cert ftS sIdx) (hsound : StepConclSound prob cert ftS sIdx)
    (hpbF : (bytes probPtr probBytes ⋆ R) mF)
    (hret1 : SundanceUnsat prob → Q (1#64, ()) mF)
    (hk : wp Γ Q X k mF) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Jcont =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var conclBv, Arg.var nPnodesBv, ()))
        fun c1 =>
      .jnz (Arg.var c1.fst)
        (.let_ (Op.mk (.mul i64) (Arg.var conclBv, Arg.imm 16, ())) fun o16 =>
         .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var o16.fst, ())) fun crec =>
         .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var crec.fst, ())
           fun ca0 =>
         .let_ (Op.mk (.add i64) (Arg.var crec.fst, Arg.imm 4, ())) fun p4 =>
         .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p4.fst, ())
           fun ca1 =>
         .let_ (Op.mk (.add i64) (Arg.var crec.fst, Arg.imm 8, ())) fun p8 =>
         .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p8.fst, ())
           fun cw2 =>
         .let_ (Op.mk (.add i64) (Arg.var crec.fst, Arg.imm 12, ())) fun p12 =>
         .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var probPtr, Arg.var p12.fst, ())
           fun csid =>
         .let_ (Op.mk (.and i64) (Arg.var cw2.fst, Arg.imm 0xFFFF, ())) fun opV =>
         .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var opV.fst, Arg.imm 3, ()))
           fun cOp =>
         .jnz (Arg.var cOp.fst)
           (.let_ (Op.mk (.lshr i64) (Arg.var cw2.fst, Arg.imm 16, ())) fun arV =>
            .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var arV.fst, Arg.imm 0, ()))
              fun cAr =>
            .jnz (Arg.var cAr.fst)
              (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ca0.fst, Arg.imm 0, ()))
                 fun cA0 =>
               .jnz (Arg.var cA0.fst)
                 (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var ca1.fst, Arg.imm 0, ()))
                    fun cA1 =>
                  .jnz (Arg.var cA1.fst)
                    (.let_ (Op.mk (.mul i64) (Arg.var csid.fst, Arg.imm 16, ())) fun so16 =>
                     .let_ (Op.mk (.add i64) (Arg.var sortOff, Arg.var so16.fst, ())) fun srec =>
                     .let_ (Op.mk (.add i64) (Arg.var srec.fst, Arg.imm 4, ())) fun sp4 =>
                     .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                       (Arg.var probPtr, Arg.var sp4.fst, ()) fun skV =>
                     .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var skV.fst, Arg.imm 0, ()))
                       fun cSk =>
                     .jnz (Arg.var cSk.fst) (.ret (Arg.imm 1, ())) (.jump Jcont.fst ()))
                    (.jump Jcont.fst ()))
                 (.jump Jcont.fst ()))
              (.jump Jcont.fst ()))
           (.jump Jcont.fst ()))
        (.jump Jcont.fst ())) mF := by
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hsoB := hpv.sort_bound; have hnoB := hpv.node_bound
  refine wp_join_grp0_bv (P := fun m' => m' = mF) (fun m' hm' => by subst m'; exact hk) ?_
  rintro Jcont hJcont
  refine wp_let_cmp_ult_split (fun hcLt => ?_) (fun _ => by simp only [wp]; exact hJcont mF rfl)
  rw [hnpnE] at hcLt
  obtain ⟨nd, hndAt, ha0W, ha1W, hopW, harW, hsidW⟩ := hpv.node_get conclBv.toNat hcLt
  have hrec : (nodeOff + conclBv * 16#64).toNat = prob.hdr.layout.nodeOff + 16 * conclBv.toNat := by
    rw [bv64_add_mul16_toNat_fast (by rw [hnoEq]; omega), hnoEq]
  have hr4 : (nodeOff + conclBv * 16#64 + 4#64).toNat =
      prob.hdr.layout.nodeOff + 16 * conclBv.toNat + 4 := by
    rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 4 < _; omega), hrec]; rfl
  have hr8 : (nodeOff + conclBv * 16#64 + 8#64).toNat =
      prob.hdr.layout.nodeOff + 16 * conclBv.toNat + 8 := by
    rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 8 < _; omega), hrec]; rfl
  have hr12 : (nodeOff + conclBv * 16#64 + 12#64).toNat =
      prob.hdr.layout.nodeOff + 16 * conclBv.toNat + 12 := by
    rw [bv64_add_toNat_eq (by rw [hrec]; change _ + 12 < _; omega), hrec]; rfl
  refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
  refine wp_rd32_at hRd32 hpbF hplen60
    (by change (nodeOff + conclBv * 16#64).toNat + 4 ≤ _; rw [hrec]; omega) ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hpbF hplen60
    (by change (nodeOff + conclBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hr4]; omega) ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hpbF hplen60
    (by change (nodeOff + conclBv * 16#64 + 8#64).toNat + 4 ≤ _; rw [hr8]; omega) ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hpbF hplen60
    (by change (nodeOff + conclBv * 16#64 + 12#64).toNat + 4 ≤ _; rw [hr12]; omega) ?_; dsimp only
  let ca0Bv := rd32Bv64 probBytes (nodeOff + conclBv * 16#64).toNat
  let ca1Bv := rd32Bv64 probBytes (nodeOff + conclBv * 16#64 + 4#64).toNat
  let cw2Bv := rd32Bv64 probBytes (nodeOff + conclBv * 16#64 + 8#64).toNat
  let csidBv := rd32Bv64 probBytes (nodeOff + conclBv * 16#64 + 12#64).toNat
  have hca0E : ca0Bv.toNat = nd.a0.toNat := by
    dsimp only [ca0Bv]; rw [rd32Bv64_toNat, hrec, ← ha0W]
  have hca1E : ca1Bv.toNat = nd.a1.toNat := by
    dsimp only [ca1Bv]; rw [rd32Bv64_toNat, hr4, ← ha1W]
  have hcopE : (cw2Bv &&& 65535#64).toNat = nd.op.toNat :=
    rd32Bv64_u16_of_off (nodeOff + conclBv * 16#64 + 8#64) hr8 hopW
  have hcarE : (cw2Bv >>> (16 : Nat)).toNat = nd.ar.toUInt16.toNat :=
    rd32Bv64_hi16_u16_of_off (nodeOff + conclBv * 16#64 + 8#64) hr8 harW
  have hcsidE : csidBv.toNat = nd.sortId.toNat := by
    dsimp only [csidBv]; rw [rd32Bv64_toNat, hr12, ← hsidW]
  have hcsidLt : csidBv.toNat < prob.sorts.size := by
    rw [hcsidE]; exact (hwf.1.2 conclBv.toNat hcLt nd hndAt).2.1
  obtain ⟨csr, hcsrAt, hcsrK, _⟩ := hpv.sort_get csidBv.toNat hcsidLt
  have hsk4 : (sortOff + csidBv * 16#64 + 4#64).toNat =
      prob.hdr.layout.sortOff + 16 * csidBv.toNat + 4 := by
    rw [bv64_add_mul16_add_toNat_fast (by rw [hsoEq]; change _ + _ + 4 < _; omega), hsoEq]; rfl
  refine wp_let_and_imm ?_
  refine wp_let_cmp_eq_imm_split (fun hopF => ?_) (fun _ => by
    simp only [wp]; exact hJcont mF rfl)
  refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_
  refine wp_let_cmp_eq_imm_split (fun har0 => ?_) (fun _ => by
    simp only [wp]; exact hJcont mF rfl)
  refine wp_let_cmp_eq_imm_split (fun hca0z => ?_) (fun _ => by
    simp only [wp]; exact hJcont mF rfl)
  refine wp_let_cmp_eq_imm_split (fun hca1z => ?_) (fun _ => by
    simp only [wp]; exact hJcont mF rfl)
  refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hpbF hplen60
    (by change (sortOff + csidBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hsk4]; omega) ?_; dsimp only
  refine wp_let_cmp_eq_imm_split (fun hsk0 => ?_) (fun _ => by
    simp only [wp]; exact hJcont mF rfl)
  simp only [wp]
  refine hret1 fun M₀ hM₀ => ?_
  have hopEq : nd.op = NodeOp.boolFalse.toUInt16 := by
    have h := congrArg BitVec.toNat hopF; change (cw2Bv &&& 65535#64).toNat = 3 at h
    rw [hcopE] at h; exact u16_eq_of_toNat (by simpa [NodeOp.toUInt16] using h)
  have harEq : nd.ar = .inline0 := arity_eq_inline0 (by
    have h := congrArg BitVec.toNat har0; change (cw2Bv >>> (16 : Nat)).toNat = 0 at h; omega)
  have ha0Eq : nd.a0 = 0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have h := congrArg BitVec.toNat hca0z; change ca0Bv.toNat = 0 at h
    rw [hca0E] at h; exact h
  have ha1Eq : nd.a1 = 0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have h := congrArg BitVec.toNat hca1z; change ca1Bv.toNat = 0 at h
    rw [hca1E] at h; exact h
  have hbool : csr.kind = .bool := sortKind_eq_bool (by
    have h := congrArg BitVec.toNat hsk0
    change (rd32Bv64 probBytes (sortOff + csidBv * 16#64 + 4#64).toNat).toNat = 0 at h
    rw [rd32Bv64_toNat, hsk4, ← hcsrK] at h; exact h)
  obtain ⟨M, hext, hlive⟩ := hfactsS M₀ hM₀
  have hsc : activeScopesAt cert sIdx = [] := activeScopesAt_of_empty hrep
  obtain ⟨step', hstep', hconclM⟩ := hsound
  rw [hstepAt, Option.some.injEq] at hstep'; subst hstep'
  have hhold := hconclM M hext (by rw [hsc]; intro _ hmem; cases hmem)
    (fun j hj hne _ => hlive j hj hne (by rw [hsc]; exact activeScopesHold_nil _ _ _))
  exact (evalBoolNode_boolFalse_extendDag_iff M (defaultVarEnv M) (tid := step.hdr.concl)
    (by rw [← hconclE]; exact hndAt) hopEq harEq ha0Eq ha1Eq
    (by rw [← hcsidE]; exact hcsrAt) hbool).mp hhold

private theorem wp_drv_check_assume {Γ : Env} {Q : Post [i64]} {X : XPost} {mS1 : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {prob : SundanceProb} {cert : SundanceCert} {probBytes certBytes : List UInt8}
    {ftS : List (BitVec 32)} {step : DecodedStep} {sIdx : Nat}
    {probPtr certPtr assertOff soff conclBv npBv naBv nAssertsBv : BitVec 64}
    {Rp Rc : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob)
    (hcert : decodeCertBytes? certBytes = some cert)
    (haoEq : assertOff.toNat = prob.hdr.layout.assertOff)
    (hnAssertsE : nAssertsBv.toNat = prob.asserts.size)
    (hstepAt : cert.steps[sIdx]? = some step)
    (hsoffEq : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff sIdx)
    (hswEnd : stepWordOff certBytes cert.hdr.layout.stepOff sIdx + 4 +
      step.hdr.nPrem.toNat + step.hdr.nArg.toNat ≤ cert.hdr.stepWords.toNat)
    (hconclE : conclBv.toNat = step.hdr.concl.toNat)
    (hnpE : npBv.toNat = step.hdr.nPrem.toNat) (hnaE : naBv.toNat = step.hdr.nArg.toNat)
    (hpbS1 : (bytes probPtr probBytes ⋆ Rp) mS1) (hcbS1 : (bytes certPtr certBytes ⋆ Rc) mS1)
    (hk : ∀ okBv : BitVec 64, (okBv = 0#64 ∨ okBv = 1#64) →
      (okBv = 1#64 → StepConclSound prob cert ftS sIdx) → wp Γ Q X (k (okBv, ())) mS1) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons k .nil) fun Ja =>
      .let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var naBv, Arg.imm 1, ())) fun c1 =>
      .jnz (Arg.var c1.fst)
        (.let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var npBv, ())) fun s1 =>
         .let_ (Op.mk (.mul i64) (Arg.var s1.fst, Arg.imm 4, ())) fun o4 =>
         .let_ (Op.mk (.add i64) (Arg.var soff, Arg.var o4.fst, ())) fun aoff =>
         .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
           (Arg.var certPtr, Arg.var aoff.fst, ()) fun aidx =>
         .group (sig := [[i64]])
           (fun _ => .cons (fun x => .jump Ja.fst (Arg.var x.fst, ())) .nil) fun Ja2 =>
           .let_ (Op.mk (.cmp .ult i64 .bool (by decide))
             (Arg.var aidx.fst, Arg.var nAssertsBv, ())) fun c2 =>
           .jnz (Arg.var c2.fst)
             (.let_ (Op.mk (.mul i64) (Arg.var aidx.fst, Arg.imm 4, ())) fun ao4 =>
              .let_ (Op.mk (.add i64) (Arg.var assertOff, Arg.var ao4.fst, ())) fun aptr =>
              .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
                (Arg.var probPtr, Arg.var aptr.fst, ()) fun av =>
              .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                (Arg.var av.fst, Arg.var conclBv, ())) fun c3 =>
              .jnz (Arg.var c3.fst) (.jump Ja2.fst (Arg.imm 1, ()))
                (.jump Ja2.fst (Arg.imm 0, ())))
             (.jump Ja2.fst (Arg.imm 0, ())))
        (.jump Ja.fst (Arg.imm 0, ()))) mS1 := by
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have haoB := hpv.assert_bound
  have hclen60 := hcv.len_lt; have hstepB := hcv.step_bound
  refine wp_join_grp1_bv
    (P := fun okBv mOk => mOk = mS1 ∧ (okBv = 0#64 ∨ okBv = 1#64) ∧
      (okBv = 1#64 → StepConclSound prob cert ftS sIdx))
    (fun okBv mOk ⟨hmOk, h01, hok⟩ => by subst mOk; exact hk okBv h01 hok) ?_
  rintro Ja hJa
  refine wp_let_cmp_uge_imm_split (fun hna1 => ?_) (fun _ => by
    simp only [wp]; exact hJa 0#64 mS1 ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩)
  change 1 ≤ naBv.toNat at hna1
  have haoffEq : (soff + (4#64 + npBv) * 4#64).toNat =
      cert.hdr.layout.stepOff + 4 * (stepWordOff certBytes cert.hdr.layout.stepOff sIdx +
        4 + step.hdr.nPrem.toNat) := by
    have h4p : (4#64 + npBv).toNat = 4 + step.hdr.nPrem.toNat := by
      rw [bv64_add_toNat_eq (by change 4 + npBv.toNat < _; omega)]; change 4 + npBv.toNat = _; omega
    have hm4 : ((4#64 + npBv) * 4#64).toNat = 4 * (4 + step.hdr.nPrem.toNat) := by
      rw [bv64_mul_toNat_eq (by rw [h4p]; change _ * 4 < _; omega), h4p]; change _ * 4 = _; omega
    rw [bv64_add_toNat_eq (by rw [hm4]; omega), hm4, hsoffEq]; omega
  refine wp_let_aoff ?_; dsimp only
  refine wp_rd32_at hRd32 hcbS1 hclen60
    (by change (soff + (4#64 + npBv) * 4#64).toNat + 4 ≤ _; rw [haoffEq]; omega) ?_; dsimp only
  let aidxBv := rd32Bv64 certBytes (soff + (4#64 + npBv) * 4#64).toNat
  refine wp_join_grp1_bv
    (P := fun okBv mOk => mOk = mS1 ∧ (okBv = 0#64 ∨ okBv = 1#64) ∧
      (okBv = 1#64 → StepConclSound prob cert ftS sIdx))
    (fun okBv mOk h => by simp only [wp]; exact hJa okBv mOk h) ?_
  rintro Ja2 hJa2
  refine wp_let_cmp_ult_split (fun haiLt => ?_) (fun _ => by
    simp only [wp]; exact hJa2 0#64 mS1 ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩)
  change aidxBv.toNat < nAssertsBv.toNat at haiLt
  rw [hnAssertsE] at haiLt
  have hasserts32 : prob.asserts.size < 2 ^ 32 := by
    have h1 := hpv.nAsserts_eq
    have h2 : (rd32Bs probBytes 28).toNat < 2 ^ 32 := UInt32.toNat_lt_size _
    omega
  have haOff4 : (assertOff + aidxBv * 4#64).toNat =
      prob.hdr.layout.assertOff + 4 * aidxBv.toNat := by
    have hm4 : (aidxBv * 4#64).toNat = 4 * aidxBv.toNat := by
      rw [bv64_mul_toNat_eq (by change aidxBv.toNat * 4 < _; omega)]
      change aidxBv.toNat * 4 = _; omega
    rw [bv64_add_toNat_eq (by rw [hm4, haoEq]; omega), hm4, haoEq]
  refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
  refine wp_rd32_at hRd32 hpbS1 hplen60
    (by change (assertOff + aidxBv * 4#64).toNat + 4 ≤ _; rw [haOff4]; omega) ?_; dsimp only
  refine wp_let_cmp_eq_split (fun haEqC => ?_) (fun _ => by
    simp only [wp]; exact hJa2 0#64 mS1 ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩)
  simp only [wp]
  refine hJa2 1#64 mS1 ⟨rfl, Or.inr rfl, fun _ => ⟨step, hstepAt, fun M hM _ _ => ?_⟩⟩
  have haAt := hpv.assert_get aidxBv.toNat haiLt
  have hmem : rd32Bs probBytes (prob.hdr.layout.assertOff + 4 * aidxBv.toNat) ∈
      prob.asserts.toList :=
    Array.mem_toList_iff.mpr (Array.mem_of_getElem? haAt)
  have htidEq : rd32Bs probBytes (prob.hdr.layout.assertOff + 4 * aidxBv.toNat) =
      step.hdr.concl := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have h := congrArg BitVec.toNat haEqC
    change (rd32Bv64 probBytes (assertOff + aidxBv * 4#64).toNat).toNat = conclBv.toNat at h
    rw [rd32Bv64_toNat, haOff4, hconclE] at h; exact h
  rw [← htidEq]; exact hM.2 _ hmem

private theorem wp_drv_dispatch_rest {Γ : Env} {Q : Post [i64]} {X : XPost} {mS1 : Mem 64}
    (hTsn : Γ.Has "sc_check_tseitin" scCheckTseitinSpec)
    (hDtQ : Γ.Has "sc_check_dt_quant" scCheckDtQuantSpec)
    (hCc : Γ.Has "sc_check_sub_cc" scCheckSubCcSpec)
    (hLfk : Γ.Has "sc_check_sub_lfk" scCheckSubLfkSpec)
    (hBvp : Γ.Has "sc_check_sub_bvp" scCheckSubBvpSpec)
    (hLia : Γ.Has "sc_check_sub_lia_bb" scCheckSubLiaBbSpec)
    {stS : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8} {ftS sc0 : List (BitVec 32)}
    {opcBv sBv : BitVec 64} {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hsiEq : sBv.toNat = stS.curStep.toNat) (hsLt : sBv.toNat < cert.steps.size)
    (hinvS : CheckStateInv stS prob cert probBytes certBytes ftS sc0 [])
    (hmS1C : (CheckMem stS probBytes certBytes ftS sc0 [] ⋆ R) mS1)
    (hk : ∀ okBv mOk, (okBv = 0#64 ∨ okBv = 1#64) →
      (CheckMem stS probBytes certBytes ftS sc0 [] ⋆ R) mOk →
      (okBv = 1#64 → StepConclSound prob cert ftS sBv.toNat ∧
        opcBv.toNat ≠ 3 ∧ opcBv.toNat ≠ 4) → wp Γ Q X (k (okBv, ())) mOk) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons k .nil) fun Jt =>
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
        .group (sig := [[i64]])
          (fun _ => .cons (fun x => .jump Jt.fst (Arg.var x.fst, ())) .nil) fun Jcc =>
          .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var opcBv, Arg.imm 0x82, ())) fun c1 =>
          .jnz (Arg.var c1.fst)
            (.call (as := [i64, i64]) (bs := [i64]) "sc_check_sub_cc"
              (Arg.var stS.workPtr, Arg.var sBv, ()) fun r => .jump Jcc.fst (Arg.var r.fst, ()))
            (.group (sig := [[i64]])
              (fun _ => .cons (fun x => .jump Jcc.fst (Arg.var x.fst, ())) .nil) fun Jlfk =>
              .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                (Arg.var opcBv, Arg.imm 0x84, ())) fun c2 =>
              .jnz (Arg.var c2.fst)
                (.call (as := [i64, i64]) (bs := [i64]) "sc_check_sub_lfk"
                  (Arg.var stS.workPtr, Arg.var sBv, ()) fun r =>
                  .jump Jlfk.fst (Arg.var r.fst, ()))
                (.group (sig := [[i64]])
                  (fun _ => .cons (fun x => .jump Jlfk.fst (Arg.var x.fst, ())) .nil) fun Jbvp =>
                  .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                    (Arg.var opcBv, Arg.imm 0x85, ())) fun c3 =>
                  .jnz (Arg.var c3.fst)
                    (.call (as := [i64, i64]) (bs := [i64]) "sc_check_sub_bvp"
                      (Arg.var stS.workPtr, Arg.var sBv, ()) fun r =>
                      .jump Jbvp.fst (Arg.var r.fst, ()))
                    (.group (sig := [[i64]])
                      (fun _ => .cons (fun x => .jump Jbvp.fst (Arg.var x.fst, ())) .nil)
                      fun Jlia =>
                      .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
                        (Arg.var opcBv, Arg.imm 0x87, ())) fun c4 =>
                      .jnz (Arg.var c4.fst)
                        (.call (as := [i64, i64]) (bs := [i64]) "sc_check_sub_lia_bb"
                          (Arg.var stS.workPtr, Arg.var sBv, ()) fun r =>
                          .jump Jlia.fst (Arg.var r.fst, ()))
                        (.group (sig := [[i64]])
                          (fun _ => .cons (fun x => .jump Jlia.fst (Arg.var x.fst, ())) .nil)
                          fun JdqOut =>
                          .group (sig := [[]]) (fun _ => .cons (fun _ =>
                            .call (as := [i64, i64]) (bs := [i64]) "sc_check_dt_quant"
                              (Arg.var stS.workPtr, Arg.var sBv, ()) fun r =>
                              .jump JdqOut.fst (Arg.var r.fst, ())) .nil) fun Jdq =>
                          .group (sig := [[]]) (fun _ => .cons (fun _ =>
                            .let_ (Op.mk (.cmp .uge i64 .bool (by decide))
                              (Arg.var opcBv, Arg.imm 0xD0, ())) fun c5 =>
                            .jnz (Arg.var c5.fst)
                              (.let_ (Op.mk (.cmp .ule i64 .bool (by decide))
                                (Arg.var opcBv, Arg.imm 0xD8, ())) fun c6 =>
                               .jnz (Arg.var c6.fst) (.jump Jdq.fst ())
                                 (.jump JdqOut.fst (Arg.imm 0, ())))
                              (.jump JdqOut.fst (Arg.imm 0, ()))) .nil) fun Jdt =>
                          .let_ (Op.mk (.cmp .uge i64 .bool (by decide))
                            (Arg.var opcBv, Arg.imm 0xC0, ())) fun c7 =>
                          .jnz (Arg.var c7.fst)
                            (.let_ (Op.mk (.cmp .ule i64 .bool (by decide))
                              (Arg.var opcBv, Arg.imm 0xC2, ())) fun c8 =>
                             .jnz (Arg.var c8.fst) (.jump Jdq.fst ()) (.jump Jdt.fst ()))
                            (.jump Jdt.fst ())))))) .nil) fun JnotTsn =>
      .let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var opcBv, Arg.imm 0x40, ())) fun ct1 =>
      .jnz (Arg.var ct1.fst)
        (.let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (Arg.var opcBv, Arg.imm 0x54, ()))
          fun ct2 =>
         .jnz (Arg.var ct2.fst)
           (.call (as := [i64, i64]) (bs := [i64]) "sc_check_tseitin"
             (Arg.var stS.workPtr, Arg.var sBv, ()) fun r => .jump Jt.fst (Arg.var r.fst, ()))
           (.jump JnotTsn.fst ()))
        (.jump JnotTsn.fst ())) mS1 := by
  let Pok : BitVec 64 → Mem 64 → Prop := fun okBv mOk =>
    (okBv = 0#64 ∨ okBv = 1#64) ∧
    (CheckMem stS probBytes certBytes ftS sc0 [] ⋆ R) mOk ∧
    (okBv = 1#64 → StepConclSound prob cert ftS sBv.toNat ∧ opcBv.toNat ≠ 3 ∧ opcBv.toNat ≠ 4)
  refine wp_join_grp1_bv (P := Pok) (fun okBv mOk ⟨h01, hm', hok⟩ => hk okBv mOk h01 hm' hok) ?_
  rintro Jt hJt
  refine wp_join_grp0_bv (P := fun m' => m' = mS1) (fun m' hm' => by
    subst m'
    refine wp_join_grp1_bv (P := Pok)
      (fun okBv mOk h => by simp only [wp]; exact hJt okBv mOk h) ?_
    rintro Jcc hJcc
    refine wp_let_cmp_eq_imm_split (fun hopEq => ?_) (fun _ => ?_)
    · refine wp_sub_step_concl_at hCc
        ⟨stS, prob, cert, probBytes, certBytes, ftS, sc0, [], R,
         rfl, hsiEq, hsLt, hinvS, hmS1C,
         fun rc m' h01 hm' hok => by
           simp only [wp]
           exact hJcc rc m' ⟨h01, hm', fun h1 => ⟨(hok h1).2, by bv_omega, by bv_omega⟩⟩⟩
    · refine wp_join_grp1_bv (P := Pok)
        (fun okBv mOk h => by simp only [wp]; exact hJcc okBv mOk h) ?_
      rintro Jlfk hJlfk
      refine wp_let_cmp_eq_imm_split (fun hopEq => ?_) (fun _ => ?_)
      · refine wp_sub_step_concl_at hLfk
          ⟨stS, prob, cert, probBytes, certBytes, ftS, sc0, [], R,
           rfl, hsiEq, hsLt, hinvS, hmS1C,
           fun rc m' h01 hm' hok => by
             simp only [wp]
             exact hJlfk rc m' ⟨h01, hm', fun h1 => ⟨(hok h1).2, by bv_omega, by bv_omega⟩⟩⟩
      · refine wp_join_grp1_bv (P := Pok)
          (fun okBv mOk h => by simp only [wp]; exact hJlfk okBv mOk h) ?_
        rintro Jbvp hJbvp
        refine wp_let_cmp_eq_imm_split (fun hopEq => ?_) (fun _ => ?_)
        · refine wp_sub_step_concl_at hBvp
            ⟨stS, prob, cert, probBytes, certBytes, ftS, sc0, [], R,
             rfl, hsiEq, hsLt, hinvS, hmS1C,
             fun rc m' h01 hm' hok => by
               simp only [wp]
               exact hJbvp rc m' ⟨h01, hm', fun h1 => ⟨(hok h1).2, by bv_omega, by bv_omega⟩⟩⟩
        · refine wp_join_grp1_bv (P := Pok)
            (fun okBv mOk h => by simp only [wp]; exact hJbvp okBv mOk h) ?_
          rintro Jlia hJlia
          refine wp_let_cmp_eq_imm_split (fun hopEq => ?_) (fun _ => ?_)
          · refine wp_sub_step_concl_at hLia
              ⟨stS, prob, cert, probBytes, certBytes, ftS, sc0, [], R,
               rfl, hsiEq, hsLt, hinvS, hmS1C,
               fun rc m' h01 hm' hok => by
                 simp only [wp]
                 exact hJlia rc m' ⟨h01, hm', fun h1 => ⟨(hok h1).2, by bv_omega, by bv_omega⟩⟩⟩
          · refine wp_join_grp1_bv (P := Pok)
              (fun okBv mOk h => by simp only [wp]; exact hJlia okBv mOk h) ?_
            rintro JdqOut hJdqOut
            refine wp_join_grp0_bv (P := fun m'' => m'' = mS1 ∧ opcBv.toNat ≠ 3 ∧ opcBv.toNat ≠ 4)
              (fun m'' ⟨hm'', hne3, hne4⟩ => by
                subst m''
                refine wp_sub_step_concl_at hDtQ
                  ⟨stS, prob, cert, probBytes, certBytes, ftS, sc0, [], R,
                   rfl, hsiEq, hsLt, hinvS, hmS1C,
                   fun rc m' h01 hm' hok => by
                     simp only [wp]
                     exact hJdqOut rc m' ⟨h01, hm', fun h1 => ⟨(hok h1).2, hne3, hne4⟩⟩⟩) ?_
            rintro Jdq hJdq
            refine wp_join_grp0_bv (P := fun m'' => m'' = mS1) (fun m'' hm'' => by
              subst m''
              refine wp_let_cmp_uge_imm_split (fun hge => ?_) (fun _ => by
                simp only [wp]
                exact hJdqOut 0#64 mS1 ⟨Or.inl rfl, hmS1C, fun h => absurd h (by decide)⟩)
              refine wp_let_cmp_ule_imm_split (fun _ => by
                simp only [wp]; exact hJdq mS1 ⟨rfl, by bv_omega, by bv_omega⟩) (fun _ => by
                simp only [wp]
                exact hJdqOut 0#64 mS1 ⟨Or.inl rfl, hmS1C, fun h => absurd h (by decide)⟩)) ?_
            rintro Jdt hJdt
            refine wp_let_cmp_uge_imm_split (fun hge => ?_) (fun _ => by
              simp only [wp]; exact hJdt mS1 rfl)
            refine wp_let_cmp_ule_imm_split (fun _ => by
              simp only [wp]; exact hJdq mS1 ⟨rfl, by bv_omega, by bv_omega⟩) (fun _ => by
              simp only [wp]; exact hJdt mS1 rfl)) ?_
  rintro JnotTsn hJnotTsn
  refine wp_let_cmp_uge_imm_split (fun hge => ?_) (fun _ => by
    simp only [wp]; exact hJnotTsn mS1 rfl)
  refine wp_let_cmp_ule_imm_split (fun _ => ?_) (fun _ => by
    simp only [wp]; exact hJnotTsn mS1 rfl)
  refine wp_sub_step_concl_at hTsn
    ⟨stS, prob, cert, probBytes, certBytes, ftS, sc0, [], R,
     rfl, hsiEq, hsLt, hinvS, hmS1C,
     fun rc m' h01 hm' hok => by
       simp only [wp]
       exact hJt rc m' ⟨h01, hm', fun h1 => ⟨(hok h1).2, by bv_omega, by bv_omega⟩⟩⟩

/-! ## 3. Main Theorem: `sundance_check_bytes_wp` -/

private theorem drv_hdr_layout_offs {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes : List UInt8}
    (hprob : decodeProbBytes? probBytes = some prob)
    (hcert : decodeCertBytes? certBytes = some cert) :
    (rd32Bv64 probBytes (16 : BitVec 64).toNat).toNat = prob.nodes.size ∧
    (rd32Bv64 probBytes (28 : BitVec 64).toNat).toNat = prob.asserts.size ∧
    (rd32Bv64 certBytes (16 : BitVec 64).toNat).toNat = cert.nodesX.size ∧
    (rd32Bv64 certBytes (28 : BitVec 64).toNat).toNat = cert.steps.size ∧
    (rd32Bv64 certBytes (36 : BitVec 64).toNat).toNat = cert.hdr.maxDepth.toNat ∧
    (∀ (nStepsBv maxDepthBv : BitVec 64),
      nStepsBv.toNat = cert.steps.size →
      maxDepthBv.toNat = cert.hdr.maxDepth.toNat →
      let scopeOffBv := scAlign8Bv (128#64 + nStepsBv * 4#64)
      scopeOffBv.toNat = align8 (128 + cert.steps.size * 4) ∧
      (scAlign8Bv (scopeOffBv + maxDepthBv * 8#64)).toNat =
        align8 (scopeOffBv.toNat + cert.hdr.maxDepth.toNat * 8)) := by
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hch := hcv.hdr_eq; have hsteps30 := hcv.steps_size_lt
  have hnxW : (rd32Bs certBytes 16).toNat = cert.nodesX.size := by
    have h1 : rd32Bs certBytes 16 = (certHdrFromBs certBytes).nNodesX := rfl
    have h2 : cert.nodesX.size = cert.hdr.nNodesX.toNat :=
      (decodeCertBytes?_elim hcert).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [h1, hch, h2]
  have hmdW : (rd32Bs certBytes 36).toNat = cert.hdr.maxDepth.toNat := by
    have h1 : rd32Bs certBytes 36 = (certHdrFromBs certBytes).maxDepth := rfl
    rw [h1, hch]
  refine ⟨rd32Bv64_eq_of_off (16 : BitVec 64) rfl hpv.nNodes_eq,
    rd32Bv64_eq_of_off (28 : BitVec 64) rfl hpv.nAsserts_eq,
    rd32Bv64_eq_of_off (16 : BitVec 64) rfl hnxW,
    rd32Bv64_eq_of_off (28 : BitVec 64) rfl hcv.nSteps_eq,
    rd32Bv64_eq_of_off (36 : BitVec 64) rfl hmdW, ?_⟩
  intro nStepsBv maxDepthBv hnsE hmdE scopeOffBv
  have hnsLt32 : cert.steps.size < 2 ^ 32 := by omega
  have hmdLt32 : cert.hdr.maxDepth.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hscOffEq : scopeOffBv.toNat = align8 (128 + cert.steps.size * 4) := by
    dsimp only [scopeOffBv]
    have hm4 : (nStepsBv * 4#64).toNat = cert.steps.size * 4 := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have ha : (128#64 + nStepsBv * 4#64).toNat = 128 + cert.steps.size * 4 := by
      rw [bv64_add_toNat_eq (by rw [hm4]; change 128 + _ < _; omega), hm4]; rfl
    rw [scAlign8Bv_toNat (by rw [ha]; omega), ha]; rfl
  refine ⟨hscOffEq, ?_⟩
  have hm8 : (maxDepthBv * 8#64).toNat = cert.hdr.maxDepth.toNat * 8 := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have ha : (scopeOffBv + maxDepthBv * 8#64).toNat =
      scopeOffBv.toNat + cert.hdr.maxDepth.toNat * 8 := by
    rw [bv64_add_toNat_eq (by rw [hm8]; unfold align8 at hscOffEq; omega), hm8]
  rw [scAlign8Bv_toNat (by rw [ha]; unfold align8 at hscOffEq; omega), ha]; rfl

private theorem drv_carve_check_mem {cert : SundanceCert}
    {probBytes certBytes : List UInt8}
    {probPtr probLen certPtr certLen workPtr workLen : BitVec 64}
    {nPnodesBv nNxBv nStepsBv maxDepthBv scopeOffBv litMapOffBv subWorkLenBv : BitVec 64}
    {st2 : SundanceStateView} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hwl128 : 128 ≤ workLen.toNat) (_hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64)
    (_hsteps30 : cert.steps.size < 2 ^ 30)
    (hscOffEq : scopeOffBv.toNat = align8 (128 + cert.steps.size * 4))
    (hlmOffEq : litMapOffBv.toNat = align8 (scopeOffBv.toNat + cert.hdr.maxDepth.toNat * 8))
    (hsubOffLe : litMapOffBv.toNat ≤ workLen.toNat)
    (hswlEq : subWorkLenBv.toNat = 8 * ((workLen.toNat - litMapOffBv.toNat) / 8))
    (hcoll : ∀ (stX : SundanceStateView) m',
      (SundanceStateAt workPtr stX ⋆ region (workPtr + 128#64) (workLen.toNat - 128) ⋆
        bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆ R) m' →
      (bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆
        region workPtr workLen.toNat ⋆ R) m')
    (hm2' : (SundanceStateAt workPtr st2 ⋆ region (workPtr + 128#64) (workLen.toNat - 128) ⋆
      bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆ R) m2) :
    let lay :=
      computeSundanceWorkLayout cert.steps.size cert.hdr.maxDepth.toNat 0 subWorkLenBv.toNat
    let stInit : SundanceStateView :=
      ⟨probPtr, probLen, certPtr, certLen, workPtr, workLen, nPnodesBv, nNxBv,
       nStepsBv, maxDepthBv, 128#64, scopeOffBv, litMapOffBv, litMapOffBv, subWorkLenBv, 0#64⟩
    scopeOffBv.toNat = lay.scopeOff ∧
    litMapOffBv.toNat = lay.litMapOff ∧
    litMapOffBv.toNat = lay.subWorkOff ∧
    lay.totalBytes ≤ workLen.toNat ∧
    ∃ (ft0 sc0 : List (BitVec 32)) (Pad : Mem 64 → Prop),
      ft0.length = cert.steps.size ∧
      sc0.length = 2 * cert.hdr.maxDepth.toNat ∧
      (SundanceStateAt workPtr st2 ⋆
        (array (t := i32) (workPtr + BitVec.ofNat 64 lay.factOff) ft0 ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 lay.scopeOff) sc0 ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 lay.litMapOff) ([] : List (BitVec 32)) ⋆
         region (workPtr + BitVec.ofNat 64 lay.subWorkOff) subWorkLenBv.toNat ⋆ Pad ⋆
         bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆ R)) m2 ∧
      (∀ m3, (SundanceStateAt workPtr stInit ⋆
        (array (t := i32) (workPtr + BitVec.ofNat 64 lay.factOff) ft0 ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 lay.scopeOff) sc0 ⋆
         array (t := i32) (workPtr + BitVec.ofNat 64 lay.litMapOff) ([] : List (BitVec 32)) ⋆
         region (workPtr + BitVec.ofNat 64 lay.subWorkOff) subWorkLenBv.toNat ⋆ Pad ⋆
         bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆ R)) m3 →
        (CheckMem stInit probBytes certBytes ft0 sc0 [] ⋆ Pad ⋆ R) m3) ∧
      (∀ (stX : SundanceStateView) (ftX scX lmX : List (BitVec 32)) m',
        ftX.length = cert.steps.size → scX.length = 2 * cert.hdr.maxDepth.toNat →
        lmX.length = 0 → stX.workPtr = workPtr → stX.probPtr = probPtr → stX.certPtr = certPtr →
        stX.factOff = 128#64 → stX.scopeOff = scopeOffBv → stX.litMapOff = litMapOffBv →
        stX.subWorkOff = litMapOffBv → stX.subWorkLen = subWorkLenBv →
        (CheckMem stX probBytes certBytes ftX scX lmX ⋆ Pad ⋆ R) m' →
        (bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆
          region workPtr workLen.toNat ⋆ R) m') := by
  intro lay stInit
  have hmdLt32 : cert.hdr.maxDepth.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hlaySc : scopeOffBv.toNat = lay.scopeOff := by rw [hscOffEq]; rfl
  have hlayLm : litMapOffBv.toNat = lay.litMapOff := by rw [hlmOffEq, hlaySc]; rfl
  have hlaySub : litMapOffBv.toNat = lay.subWorkOff := by
    have h1 : lay.subWorkOff = align8 (lay.litMapOff + 0 * litMapEntryBytes) := rfl
    rw [h1, Nat.zero_mul, Nat.add_zero, ← hlayLm, hlmOffEq]; unfold align8; omega
  have hlayTot : lay.totalBytes ≤ workLen.toNat := by
    have h1 : lay.totalBytes = align8 (lay.subWorkOff + subWorkLenBv.toNat) := rfl
    rw [h1, ← hlaySub, hswlEq]; unfold align8 at hlmOffEq ⊢; omega
  rcases sep_iff.mp (by framecalc using hm2' :
      (region (workPtr + 128#64) (workLen.toNat - 128) ⋆
        (SundanceStateAt workPtr st2 ⋆ bytes probPtr probBytes ⋆
         bytes certPtr certBytes ⋆ R)) m2) with ⟨mW, mRest, hunW, hdW, hmW, hmRest⟩
  obtain ⟨ft0, sc0, Pad, hft0L, hsc0L, hUnWork, hmCarvW⟩ := region_carve_work_slices
    (workPtr := workPtr) (workLen := workLen.toNat)
    (nSteps := cert.steps.size) (maxDepth := cert.hdr.maxDepth.toNat)
    (subWorkLen := subWorkLenBv.toNat) hlayTot (by rw [hswlEq]; omega) (by omega)
    (R := emp) (m := mW) (by rw [sep_emp]; exact hmW)
  have hfo' : BitVec.ofNat 64 lay.factOff = 128#64 := rfl
  have hso' : BitVec.ofNat 64 lay.scopeOff = scopeOffBv := by
    rw [← hlaySc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlo' : BitVec.ofNat 64 lay.litMapOff = litMapOffBv := by
    rw [← hlayLm, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hswo' : BitVec.ofNat 64 lay.subWorkOff = litMapOffBv := by
    rw [← hlaySub, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨hlaySc, hlayLm, hlaySub, hlayTot, ft0, sc0, Pad, hft0L, hsc0L, ?_, ?_, ?_⟩
  · have hmCarvW' : (array (t := i32) (workPtr + BitVec.ofNat 64 lay.factOff) ft0 ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 lay.scopeOff) sc0 ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 lay.litMapOff) ([] : List (BitVec 32)) ⋆
        region (workPtr + BitVec.ofNat 64 lay.subWorkOff) subWorkLenBv.toNat ⋆ Pad) mW := by
      framecalc using hmCarvW
    have hJ := sep_iff.mpr ⟨mW, mRest, hunW, hdW, hmCarvW', hmRest⟩
    framecalc using hJ
  · intro m3 hm3
    unfold CheckMem
    rw [hfo', hso', hlo', hswo'] at hm3
    dsimp only [stInit]; framecalc using hm3
  · intro stX ftX scX lmX m' hftL hscL hlmL hwp hp hc hfo hso hlo hswo hswl hm'
    have hlmNil : lmX = [] := List.eq_nil_of_length_eq_zero hlmL
    subst hlmNil; unfold CheckMem at hm'
    rw [hwp, hp, hc, hfo, hso, hlo, hswo, hswl] at hm'
    have hm1 : (region (workPtr + 128#64) (workLen.toNat - 128) ⋆
        (SundanceStateAt workPtr stX ⋆ bytes probPtr probBytes ⋆
         bytes certPtr certBytes ⋆ R)) m' :=
      sep_mono
        (P := array (t := i32) (workPtr + 128#64) ftX ⋆
          array (t := i32) (workPtr + scopeOffBv) scX ⋆
          array (t := i32) (workPtr + litMapOffBv) ([] : List (BitVec 32)) ⋆
          region (workPtr + litMapOffBv) subWorkLenBv.toNat ⋆ Pad)
        (fun m1 h1 => by
          have h2 := hUnWork ftX scX m1 hftL hscL (by
            rw [hfo', hso', hlo', hswo']; framecalc using h1)
          rw [sep_emp] at h2; exact h2)
        (by framecalc using hm')
    exact hcoll stX m' (by framecalc using hm1)

private theorem drv_step_hdr_wire {cert : SundanceCert} {certBytes : List UInt8}
    {stepOff spBv sBv : BitVec 64}
    (hcert : decodeCertBytes? certBytes = some cert) (hsLt : sBv.toNat < cert.steps.size)
    (hstoEq : stepOff.toNat = cert.hdr.layout.stepOff)
    (hspEq : spBv.toNat = stepWordOff certBytes cert.hdr.layout.stepOff sBv.toNat) :
    let soff := stepOff + spBv * 4#64
    let w0Bv := rd32Bv64 certBytes soff.toNat
    let conclBv := rd32Bv64 certBytes (soff + 4#64).toNat
    let npBv := rd32Bv64 certBytes (soff + 8#64).toNat
    let naBv := rd32Bv64 certBytes (soff + 12#64).toNat
    ∃ step : DecodedStep,
      cert.steps[sBv.toNat]? = some step ∧
      stepWordOff certBytes cert.hdr.layout.stepOff sBv.toNat + 4 +
        step.hdr.nPrem.toNat + step.hdr.nArg.toNat ≤ cert.hdr.stepWords.toNat ∧
      soff.toNat = cert.hdr.layout.stepOff +
        4 * stepWordOff certBytes cert.hdr.layout.stepOff sBv.toNat ∧
      soff.toNat + 4 ≤ certBytes.length ∧
      (soff + 4#64).toNat + 4 ≤ certBytes.length ∧
      (soff + 8#64).toNat + 4 ≤ certBytes.length ∧
      (soff + 12#64).toNat + 4 ≤ certBytes.length ∧
      (w0Bv &&& 65535#64).toNat = step.hdr.opc.toNat ∧
      conclBv.toNat = step.hdr.concl.toNat ∧
      npBv.toNat = step.hdr.nPrem.toNat ∧
      naBv.toNat = step.hdr.nArg.toNat ∧
      (spBv + 4#64 + npBv + naBv).toNat =
        stepWordOff certBytes cert.hdr.layout.stepOff (sBv.toNat + 1) := by
  intro soff w0Bv conclBv npBv naBv
  have hcv := CertWireView.of_decode hcert
  have hclen60 := hcv.len_lt; have hstepB := hcv.step_bound
  have hswLt32 : cert.hdr.stepWords.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  obtain ⟨step, hstepAt, hswEnd, hopcW, _, hconclW, hnpW, hnaW, _, _, _, _, hnextW⟩ :=
    decodeCertBytes?_stepWordOff hcert hsLt
  have hsoffEq : soff.toNat =
      cert.hdr.layout.stepOff + 4 * stepWordOff certBytes cert.hdr.layout.stepOff sBv.toNat := by
    dsimp only [soff]
    have hm4 : (spBv * 4#64).toNat =
        4 * stepWordOff certBytes cert.hdr.layout.stepOff sBv.toNat := by
      rw [bv64_mul_toNat_eq (by change spBv.toNat * 4 < _; omega)]
      change spBv.toNat * 4 = _; omega
    rw [bv64_add_toNat_eq (by rw [hm4, hstoEq]; omega), hm4, hstoEq]
  have hs4 : (soff + 4#64).toNat = soff.toNat + 4 := bv64_add_toNat_eq (by change _ + 4 < _; omega)
  have hs8 : (soff + 8#64).toNat = soff.toNat + 8 := bv64_add_toNat_eq (by change _ + 8 < _; omega)
  have hs12 : (soff + 12#64).toNat = soff.toNat + 12 :=
    bv64_add_toNat_eq (by change _ + 12 < _; omega)
  have hopcE := rd32Bv64_u16_of_off soff (by rw [hsoffEq]; omega) hopcW
  have hconclE := rd32Bv64_u32_of_off (soff + 4#64) (by rw [hs4, hsoffEq]; omega) hconclW
  have hnpE : npBv.toNat = step.hdr.nPrem.toNat :=
    rd32Bv64_u32_of_off (soff + 8#64) (by rw [hs8, hsoffEq]; omega) hnpW
  have hnaE : naBv.toNat = step.hdr.nArg.toNat :=
    rd32Bv64_u32_of_off (soff + 12#64) (by rw [hs12, hsoffEq]; omega) hnaW
  have hnextPosE : (spBv + 4#64 + npBv + naBv).toNat =
      stepWordOff certBytes cert.hdr.layout.stepOff (sBv.toNat + 1) := by
    have h1 : (spBv + 4#64 + npBv + naBv).toNat = spBv.toNat + 4 + npBv.toNat + naBv.toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [h1, hspEq, hnpE, hnaE, ← hnextW]
  exact ⟨step, hstepAt, hswEnd, hsoffEq, by omega, by rw [hs4]; omega, by rw [hs8]; omega,
    by rw [hs12]; omega, hopcE, hconclE, hnpE, hnaE, hnextPosE⟩

private theorem drv_after_step_ok {prob : SundanceProb} {cert : SundanceCert}
    {ftS : List (BitVec 32)} {step : DecodedStep} {sBv w0Bv conclBv okBv : BitVec 64}
    (hsLt : sBv.toNat < cert.steps.size) (hftSL : ftS.length = cert.steps.size)
    (hrep : replayScopesTo? cert sBv.toNat = some ([], []))
    (hstepAt : cert.steps[sBv.toNat]? = some step)
    (hopcE : (w0Bv &&& 65535#64).toNat = step.hdr.opc.toNat)
    (hconclE : conclBv.toNat = step.hdr.concl.toNat)
    (hfactsS : FactsSound prob cert ftS sBv.toNat)
    (hok01 : okBv = 0#64 ∨ okBv = 1#64) (hokNe0 : okBv ≠ 0#64)
    (hokSound : okBv = 1#64 → StepConclSound prob cert ftS sBv.toNat ∧
      (w0Bv &&& 65535#64).toNat ≠ 3 ∧ (w0Bv &&& 65535#64).toNat ≠ 4) :
    StepConclSound prob cert ftS sBv.toNat ∧
    replayScopesTo? cert (sBv.toNat + 1) = some ([], []) ∧
    conclBv.truncate 32 = step.hdr.concl.toBitVec ∧
    (ftS.set sBv.toNat step.hdr.concl.toBitVec).length = cert.steps.size ∧
    FactsSound prob cert (ftS.set sBv.toNat step.hdr.concl.toBitVec) (sBv.toNat + 1) := by
  obtain ⟨hsound, hne3, hne4⟩ := hokSound (hok01.resolve_left hokNe0)
  have hrepNext : replayScopesTo? cert (sBv.toNat + 1) = some ([], []) := by
    refine replayScopesTo?_step_nonScope hrep hstepAt ?_ ?_
    · intro h; have := congrArg UInt16.toNat h; simp [StepOp.toUInt16] at this; omega
    · intro h; have := congrArg UInt16.toNat h; simp [StepOp.toUInt16] at this; omega
  have htruncEq : conclBv.truncate 32 = step.hdr.concl.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, hconclE]
    exact Nat.mod_eq_of_lt (UInt32.toNat_lt_size _)
  exact ⟨hsound, hrepNext, htruncEq, by simp [hftSL],
    factsSound_step (by omega) hrep hfactsS hstepAt hsound⟩

theorem sundance_check_bytes_wp (Γ : Env)
    (hAlign8 : Γ.Has "sc_align8" scAlign8Spec)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hVP : Γ.Has "sc_validate_prob" scValidateProbSpec)
    (hVC : Γ.Has "sc_validate_cert" scValidateCertSpec)
    (hTsn : Γ.Has "sc_check_tseitin" scCheckTseitinSpec)
    (hDtQ : Γ.Has "sc_check_dt_quant" scCheckDtQuantSpec)
    (hCc : Γ.Has "sc_check_sub_cc" scCheckSubCcSpec)
    (hLfk : Γ.Has "sc_check_sub_lfk" scCheckSubLfkSpec)
    (hBvp : Γ.Has "sc_check_sub_bvp" scCheckSubBvpSpec)
    (hLia : Γ.Has "sc_check_sub_lia_bb" scCheckSubLiaBbSpec)
    (hLrat : Γ.Has "sc_check_sub_lrat" scCheckSubLratSpec) :
    ∀ xs m Q X, sundanceCheckBytesSpec xs m Q X →
      Func.wp Γ sundance_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, probLen, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ mem Q X
    ⟨probBytes, certBytes, R, hpl, hcl, hprobFit, hcertFit, hworkFit, hm, hQ⟩
  unfold Func.wp sundance_check_bytes_body
  have hret0 : ∀ m', (bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆
      region workPtr workLen.toNat ⋆ R) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  dsimp only
  refine wp_let_cmp_ult_imm_ret0 (hret0 mem hm) fun hwl128 => ?_
  change 128 ≤ workLen.toNat at hwl128
  obtain ⟨st0, hmHdr0⟩ := region_carve_state_hdr hwl128 (by omega)
    (m := mem) (R := bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆ R) (by framecalc using hm)
  have hcoll : ∀ (stX : SundanceStateView) m',
      (SundanceStateAt workPtr stX ⋆ region (workPtr + 128#64) (workLen.toNat - 128) ⋆
        bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆ R) m' →
      (bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆
        region workPtr workLen.toNat ⋆ R) m' := by
    intro stX m' hm'
    have h1 := state_hdr_collapse_region hwl128 (by omega) (m := m')
      (R := bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆ R) (by framecalc using hm')
    framecalc using h1
  refine wp_validate_prob_at hVP hpl hprobFit
    (R := region (workPtr + 128#64) (workLen.toNat - 128) ⋆ bytes certPtr certBytes ⋆ R)
    (by framecalc using hmHdr0) fun rcP st1 m1 h01P hm1 hvpOk => ?_
  refine wp_let_cmp_eq_imm_ret0 (hret0 m1 (hcoll st1 m1 (by framecalc using hm1))) fun hrcPNe => ?_
  obtain ⟨prob, hprob, hwf, hst1P, _, _⟩ := hvpOk (h01P.resolve_left hrcPNe)
  have hmVC : (SundanceStateAt workPtr st1 ⋆ bytes st1.probPtr probBytes ⋆
      bytes certPtr certBytes ⋆ (region (workPtr + 128#64) (workLen.toNat - 128) ⋆ R)) m1 := by
    rw [hst1P]; framecalc using hm1
  refine wp_validate_cert_at hVC hprob hwf hcl hcertFit hmVC fun rcC st2 m2 h01C hm2 hvcOk => ?_
  have hm2' : (SundanceStateAt workPtr st2 ⋆ region (workPtr + 128#64) (workLen.toNat - 128) ⋆
      bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆ R) m2 := by
    rw [hst1P] at hm2; framecalc using hm2
  refine wp_let_cmp_eq_imm_ret0 (hret0 m2 (hcoll st2 m2 hm2')) fun hrcCNe => ?_
  obtain ⟨cert, hcert, hcdag, hlift, _, _, _⟩ := hvcOk (h01C.resolve_left hrcCNe)
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hsoB := hpv.sort_bound; have hnoB := hpv.node_bound; have haoB := hpv.assert_bound
  have hclen60 := hcv.len_lt; have hclen64 := hcv.len_64; have hch := hcv.hdr_eq
  have hstepB := hcv.step_bound; have hsteps30 := hcv.steps_size_lt
  have hpbM2 : (bytes probPtr probBytes ⋆ (SundanceStateAt workPtr st2 ⋆
      region (workPtr + 128#64) (workLen.toNat - 128) ⋆ bytes certPtr certBytes ⋆ R)) m2 := by
    framecalc using hm2'
  have hcbM2 : (bytes certPtr certBytes ⋆ (SundanceStateAt workPtr st2 ⋆
      region (workPtr + 128#64) (workLen.toNat - 128) ⋆ bytes probPtr probBytes ⋆ R)) m2 := by
    framecalc using hm2'
  refine wp_rd32_imm hRd32 hpbM2 hplen60 (by change 16 + 4 ≤ _; omega) ?_
  refine wp_rd32_imm hRd32 hpbM2 hplen60 (by change 28 + 4 ≤ _; omega) ?_
  refine wp_rd32_imm hRd32 hcbM2 hclen60 (by change 16 + 4 ≤ _; omega) ?_
  refine wp_rd32_imm hRd32 hcbM2 hclen60 (by change 28 + 4 ≤ _; omega) ?_
  refine wp_rd32_imm hRd32 hcbM2 hclen60 (by change 36 + 4 ≤ _; omega) ?_; dsimp only
  obtain ⟨hnpnE, hnAssertsE, hnxE, hnsE, hmdE, hAlignFn⟩ := drv_hdr_layout_offs hprob hcert
  generalize hgnpn : rd32Bv64 probBytes (16 : BitVec 64).toNat = nPnodesBv
  generalize hgna : rd32Bv64 probBytes (28 : BitVec 64).toNat = nAssertsBv
  generalize hgnx : rd32Bv64 certBytes (16 : BitVec 64).toNat = nNxBv
  generalize hgns : rd32Bv64 certBytes (28 : BitVec 64).toNat = nStepsBv
  generalize hgmd : rd32Bv64 certBytes (36 : BitVec 64).toNat = maxDepthBv
  rw [hgnpn] at hnpnE; rw [hgna] at hnAssertsE; rw [hgnx] at hnxE; rw [hgns] at hnsE
  rw [hgmd] at hmdE
  clear hgnpn hgna hgnx hgns hgmd
  obtain ⟨hscOffEq, hlmOffEq⟩ := hAlignFn nStepsBv maxDepthBv hnsE hmdE
  refine wp_drv_align_off hAlign8 ?_; dsimp only
  generalize hgsc : scAlign8Bv (128#64 + nStepsBv * 4#64) = scopeOffBv
  rw [hgsc] at hscOffEq hlmOffEq; clear hgsc
  refine wp_drv_align_off hAlign8 ?_; dsimp only
  generalize hglm : scAlign8Bv (scopeOffBv + maxDepthBv * 8#64) = litMapOffBv
  rw [hglm] at hlmOffEq; clear hglm
  refine wp_let_cmp_ugt_ret0 (hret0 m2 (hcoll st2 m2 hm2')) fun hsubOffLe => ?_
  refine wp_drv_subwork_len ?_; dsimp only
  have hswlEq := drv_subwork_len_toNat hsubOffLe
  generalize hgswl : ((workLen - litMapOffBv) >>> (3 : Nat)) <<< (3 : Nat) = subWorkLenBv
  rw [hgswl] at hswlEq; clear hgswl
  let stInit : SundanceStateView :=
    ⟨probPtr, probLen, certPtr, certLen, workPtr, workLen, nPnodesBv, nNxBv,
     nStepsBv, maxDepthBv, 128#64, scopeOffBv, litMapOffBv, litMapOffBv, subWorkLenBv, 0#64⟩
  obtain ⟨hlaySc, hlayLm, hlaySub, hlayTot, ft0, sc0, Pad, hft0L, hsc0L,
      hmCarv, hm3ToCheck, hUnAll⟩ :=
    drv_carve_check_mem (nPnodesBv := nPnodesBv) (nNxBv := nNxBv) (nStepsBv := nStepsBv)
      (maxDepthBv := maxDepthBv) (probLen := probLen) (certLen := certLen)
      hwl128 hworkFit hsteps30 hscOffEq hlmOffEq hsubOffLe hswlEq hcoll hm2'
  refine wp_store_state16 (st1 := stInit) rfl (m := m2) hmCarv fun m3 hm3 => ?_
  have hm3Mem := hm3ToCheck m3 hm3
  refine wp_let_add_imm_bv ?_; dsimp only
  refine wp_loop_inv (ts := [i64])
    (fun (iBv, ()) ml => iBv.toNat ≤ cert.steps.size ∧
      ∃ ftI : List (BitVec 32), ftI.length = cert.steps.size ∧
        (CheckMem stInit probBytes certBytes ftI sc0 [] ⋆ Pad ⋆ R) ml)
    (fun (iBv, ()) _ => cert.steps.size - iBv.toNat)
    (by rintro Ji hJi; simp only [wp]; exact hJi (0#64, ()) m3 ⟨Nat.zero_le _, ft0, hft0L, hm3Mem⟩)
    ?_
  rintro Ji ⟨iBv, ⟨⟩⟩ ml ⟨hiLe, ftI, hftIL, hmI⟩ ihI
  try dsimp only [Blocks.get]
  refine wp_let_cmp_ult_split (fun hiLt => ?_) (fun _ => ?_)
  · change iBv.toNat < nStepsBv.toNat at hiLt
    rw [hnsE] at hiLt
    have hftIM : (array (t := i32) (workPtr + 128#64) ftI ⋆
        (SundanceStateAt workPtr stInit ⋆ bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆
         array (t := i32) (workPtr + scopeOffBv) sc0 ⋆
         array (t := i32) (workPtr + litMapOffBv) ([] : List (BitVec 32)) ⋆
         region (workPtr + litMapOffBv) subWorkLenBv.toNat ⋆ Pad ⋆ R)) ml := by
      unfold CheckMem at hmI; dsimp only [stInit] at hmI; framecalc using hmI
    refine wp_store_fact_imm (by rw [hftIL]; exact hiLt) (by rw [hftIL]; exact hsteps30)
      hftIM fun mI' hmI' => ?_
    refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
    have hi1 : (iBv + 1#64).toNat = iBv.toNat + 1 := bv64_toNat_add_one (by omega)
    exact ihI (iBv + 1#64, ()) mI'
      (by change cert.steps.size - (iBv + 1#64).toNat < cert.steps.size - iBv.toNat
          rw [hi1]; omega)
      ⟨by rw [hi1]; omega, ftI.set iBv.toNat 0xFFFFFFFF#32, by simp [hftIL],
       by unfold CheckMem; dsimp only [stInit]; framecalc using hmI'⟩
  · have hpbL : (bytes probPtr probBytes ⋆ (SundanceStateAt workPtr stInit ⋆
        bytes certPtr certBytes ⋆ array (t := i32) (workPtr + 128#64) ftI ⋆
        array (t := i32) (workPtr + scopeOffBv) sc0 ⋆
        array (t := i32) (workPtr + litMapOffBv) ([] : List (BitVec 32)) ⋆
        region (workPtr + litMapOffBv) subWorkLenBv.toNat ⋆ Pad ⋆ R)) ml := by
      unfold CheckMem at hmI; dsimp only [stInit] at hmI; framecalc using hmI
    have hcbL : (bytes certPtr certBytes ⋆ (SundanceStateAt workPtr stInit ⋆
        bytes probPtr probBytes ⋆ array (t := i32) (workPtr + 128#64) ftI ⋆
        array (t := i32) (workPtr + scopeOffBv) sc0 ⋆
        array (t := i32) (workPtr + litMapOffBv) ([] : List (BitVec 32)) ⋆
        region (workPtr + litMapOffBv) subWorkLenBv.toNat ⋆ Pad ⋆ R)) ml := by
      unfold CheckMem at hmI; dsimp only [stInit] at hmI; framecalc using hmI
    refine wp_probSec_imm hProbSec hpbL hplen64 hplen60 ?_
    refine wp_probSec_imm hProbSec hpbL hplen64 hplen60 ?_
    refine wp_probSec_imm hProbSec hpbL hplen64 hplen60 ?_
    refine wp_certSec_imm hCertSec hcbL hclen64 hclen60 ?_
    have hsoEq := probSecOff_bv64_toNat hph 0#64 (by change prob.hdr.layout.sortOff < _; omega)
    have hnoEq := probSecOff_bv64_toNat hph 2#64 (by change prob.hdr.layout.nodeOff < _; omega)
    have haoEq := probSecOff_bv64_toNat hph 5#64 (by change prob.hdr.layout.assertOff < _; omega)
    have hstoEq := certSecOff_bv64_toNat hch 5#64 (by change cert.hdr.layout.stepOff < _; omega)
    generalize hgso :
      BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (0#64).toNat) = sortOff
    generalize hgno :
      BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (2#64).toNat) = nodeOff
    generalize hgao :
      BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (5#64).toNat) = assertOff
    generalize hgsto :
      BitVec.ofNat 64 (certSecOff (certHdrFromBs certBytes).layout (5#64).toNat) = stepOff
    rw [hgso] at hsoEq; rw [hgno] at hnoEq; rw [hgao] at haoEq; rw [hgsto] at hstoEq
    clear hgso hgno hgao hgsto
    change sortOff.toNat = prob.hdr.layout.sortOff at hsoEq
    change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
    change assertOff.toNat = prob.hdr.layout.assertOff at haoEq
    change stepOff.toNat = cert.hdr.layout.stepOff at hstoEq
    refine wp_loop_inv (ts := [i64, i64])
      (fun (spBv, sBv, ()) mS =>
        sBv.toNat ≤ cert.steps.size ∧
        spBv.toNat = stepWordOff certBytes cert.hdr.layout.stepOff sBv.toNat ∧
        replayScopesTo? cert sBv.toNat = some ([], []) ∧
        ∃ (ftS : List (BitVec 32)) (curPrev : BitVec 64),
          ftS.length = cert.steps.size ∧ FactsSound prob cert ftS sBv.toNat ∧
          (CheckMem { stInit with curStep := curPrev } probBytes certBytes ftS sc0 [] ⋆ Pad ⋆ R) mS)
      (fun (_, sBv, ()) _ => cert.steps.size - sBv.toNat)
      (by rintro Js hJs; simp only [wp]
          exact hJs (0#64, 0#64, ()) ml
            ⟨Nat.zero_le _, rfl, replayScopesTo?_zero cert, ftI, 0#64, hftIL,
             factsSound_zero hlift ftI, hmI⟩) ?_
    rintro Js ⟨spBv, sBv, ⟨⟩⟩ mS ⟨hsLe, hspEq, hrep, ftS, curPrev, hftSL, hfactsS, hmS⟩ ihS
    try dsimp only [Blocks.get]
    have hret0S : Q (0#64, ()) mS := hret0 mS (hUnAll _ ftS sc0 [] mS hftSL hsc0L rfl
      rfl rfl rfl rfl rfl rfl rfl rfl hmS)
    refine wp_let_cmp_ult_split (fun hsLt => ?_) (fun _ => by simp only [wp]; exact hret0S)
    change sBv.toNat < nStepsBv.toNat at hsLt
    rw [hnsE] at hsLt
    let stS : SundanceStateView := { stInit with curStep := sBv }
    have hmStS : (SundanceStateAt ({ stInit with curStep := curPrev }).workPtr
        { stInit with curStep := curPrev } ⋆
        (bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆
         array (t := i32) (workPtr + 128#64) ftS ⋆
         array (t := i32) (workPtr + scopeOffBv) sc0 ⋆
         array (t := i32) (workPtr + litMapOffBv) ([] : List (BitVec 32)) ⋆
         region (workPtr + litMapOffBv) subWorkLenBv.toNat ⋆ Pad ⋆ R)) mS := by
      unfold CheckMem at hmS; dsimp only [stInit] at hmS ⊢; framecalc using hmS
    refine wp_store_curStep hmStS fun mS1 hmS1 => ?_
    have hmS1C : (CheckMem stS probBytes certBytes ftS sc0 [] ⋆ Pad ⋆ R) mS1 := by
      unfold CheckMem; dsimp only [stS, stInit] at hmS1 ⊢; framecalc using hmS1
    have hinvS : CheckStateInv stS prob cert probBytes certBytes ftS sc0 [] :=
      ⟨hprob, hcert, hcdag, hpl, hcl, hprobFit, hcertFit, hworkFit, hnpnE, hnxE, hnsE, hmdE,
       by omega, hftSL, hsc0L, rfl, rfl, hlaySc, hlayLm, hlaySub, hlayTot,
       scopeStateInv_of_empty hrep, hfactsS⟩
    have hret0S1 : Q (0#64, ()) mS1 := hret0 mS1 (hUnAll stS ftS sc0 [] mS1 hftSL hsc0L rfl
      rfl rfl rfl rfl rfl rfl rfl rfl hmS1C)
    obtain ⟨step, hstepAt, hswEnd, hsoffEq, hb0, hb4, hb8, hb12,
        hopcE, hconclE, hnpE, hnaE, hnextPosE⟩ :=
      drv_step_hdr_wire hcert hsLt hstoEq hspEq
    refine wp_drv_soff ?_; dsimp only
    generalize hgsoff : stepOff + spBv * 4#64 = soff
    rw [hgsoff] at hsoffEq hb0 hb4 hb8 hb12 hopcE hconclE hnpE hnaE hnextPosE; clear hgsoff
    have hcbS1 : (bytes certPtr certBytes ⋆ (SundanceStateAt workPtr stS ⋆
        bytes probPtr probBytes ⋆ array (t := i32) (workPtr + 128#64) ftS ⋆
        array (t := i32) (workPtr + scopeOffBv) sc0 ⋆
        array (t := i32) (workPtr + litMapOffBv) ([] : List (BitVec 32)) ⋆
        region (workPtr + litMapOffBv) subWorkLenBv.toNat ⋆ Pad ⋆ R)) mS1 := by
      unfold CheckMem at hmS1C; dsimp only [stS, stInit] at hmS1C; framecalc using hmS1C
    refine wp_rd32_at hRd32 hcbS1 hclen60 hb0 ?_; dsimp only
    refine wp_let_and_imm ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hcbS1 hclen60 hb4 ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hcbS1 hclen60 hb8 ?_; dsimp only
    refine wp_let_add_imm_rd32 hRd32 hcbS1 hclen60 hb12 ?_; dsimp only
    generalize hgw0 : rd32Bv64 certBytes soff.toNat = w0Bv
    generalize hgc : rd32Bv64 certBytes (soff + 4#64).toNat = conclBv
    generalize hgnp : rd32Bv64 certBytes (soff + 8#64).toNat = npBv
    generalize hgna : rd32Bv64 certBytes (soff + 12#64).toNat = naBv
    rw [hgw0] at hopcE; rw [hgc] at hconclE; rw [hgnp] at hnpE hnextPosE
    rw [hgna] at hnaE hnextPosE; clear hgw0 hgc hgnp hgna
    refine wp_drv_next_pos ?_; dsimp only
    refine wp_let_cmp_eq_imm_split (fun _ => ?_) (fun _ => ?_)
    · refine wp_sub_step_concl_at hLrat
        ⟨stS, prob, cert, probBytes, certBytes, ftS, sc0, [], Pad ⋆ R,
         rfl, rfl, hsLt, activeScopesAt_of_empty hrep, hinvS, by framecalc using hmS1C,
         fun rc lm' mF h01 hlm' hmF hok => by
           simp only [wp]
           refine hQ rc mF h01 (hUnAll stS ftS sc0 lm' mF hftSL hsc0L (by simpa using hlm')
             rfl rfl rfl rfl rfl rfl rfl rfl (by framecalc using hmF)) fun hrc1 => ?_
           exact ⟨prob, hprob, sundanceUnsat_of_stepRefutes hfactsS (hok hrc1).2⟩⟩
    · refine wp_let_cmp_eq_imm_ret0 hret0S1 fun _ => ?_
      refine wp_join_grp1_bv
        (P := fun okBv mOk => (okBv = 0#64 ∨ okBv = 1#64) ∧
          (CheckMem stS probBytes certBytes ftS sc0 [] ⋆ Pad ⋆ R) mOk ∧
          (okBv = 1#64 → StepConclSound prob cert ftS sBv.toNat ∧
            (w0Bv &&& 65535#64).toNat ≠ 3 ∧ (w0Bv &&& 65535#64).toNat ≠ 4))
        (fun okBv mOk ⟨hok01, hmOk, hokSound⟩ => by
          have hret0Ok : Q (0#64, ()) mOk := hret0 mOk (hUnAll stS ftS sc0 [] mOk hftSL hsc0L
            rfl rfl rfl rfl rfl rfl rfl rfl rfl hmOk)
          refine wp_let_cmp_eq_imm_ret0 hret0Ok fun hokNe0 => ?_
          obtain ⟨hsound, hrepNext, htruncEq, hftNL, hfactsN⟩ :=
            drv_after_step_ok hsLt hftSL hrep hstepAt hopcE hconclE hfactsS hok01 hokNe0 hokSound
          have hftMOk : (array (t := i32) (workPtr + 128#64) ftS ⋆
              (SundanceStateAt workPtr stS ⋆ bytes probPtr probBytes ⋆ bytes certPtr certBytes ⋆
               array (t := i32) (workPtr + scopeOffBv) sc0 ⋆
               array (t := i32) (workPtr + litMapOffBv) ([] : List (BitVec 32)) ⋆
               region (workPtr + litMapOffBv) subWorkLenBv.toNat ⋆ Pad ⋆ R)) mOk := by
            unfold CheckMem at hmOk; dsimp only [stS, stInit] at hmOk; framecalc using hmOk
          refine wp_store_fact_trunc (by rw [hftSL]; exact hsLt) (by rw [hftSL]; exact hsteps30)
            hftMOk fun mF hmF => ?_
          let ftN := ftS.set sBv.toNat step.hdr.concl.toBitVec
          have hmFC : (CheckMem stS probBytes certBytes ftN sc0 [] ⋆ Pad ⋆ R) mF := by
            rw [htruncEq] at hmF; unfold CheckMem; dsimp only [stS, stInit]; framecalc using hmF
          have hpbF : (bytes probPtr probBytes ⋆ (SundanceStateAt workPtr stS ⋆
              bytes certPtr certBytes ⋆ array (t := i32) (workPtr + 128#64) ftN ⋆
              array (t := i32) (workPtr + scopeOffBv) sc0 ⋆
              array (t := i32) (workPtr + litMapOffBv) ([] : List (BitVec 32)) ⋆
              region (workPtr + litMapOffBv) subWorkLenBv.toNat ⋆ Pad ⋆ R)) mF := by
            unfold CheckMem at hmFC; dsimp only [stS, stInit] at hmFC; framecalc using hmFC
          refine wp_drv_check_boolFalse hRd32 hprob hwf hnpnE hsoEq hnoEq hstepAt hconclE
            hrep hfactsS hsound hpbF
            (fun hunsat => hQ 1#64 mF (Or.inr rfl) (hUnAll stS ftN sc0 [] mF hftNL hsc0L rfl
              rfl rfl rfl rfl rfl rfl rfl rfl hmFC) fun _ => ⟨prob, hprob, hunsat⟩) ?_
          refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
          have hs1 : (sBv + 1#64).toNat = sBv.toNat + 1 := bv64_toNat_add_one (by omega)
          exact ihS (spBv + 4#64 + npBv + naBv, sBv + 1#64, ()) mF
            (by dsimp only; rw [hs1]; omega)
            ⟨by omega, by rw [hs1]; exact hnextPosE, by rw [hs1]; exact hrepNext, ftN, sBv, hftNL,
             by rw [hs1]; exact hfactsN, hmFC⟩) ?_
      rintro Jok hJok
      refine wp_let_cmp_eq_imm_split (fun _ => ?_) (fun _ => ?_)
      · have hpbS1 : (bytes probPtr probBytes ⋆ (SundanceStateAt workPtr stS ⋆
            bytes certPtr certBytes ⋆ array (t := i32) (workPtr + 128#64) ftS ⋆
            array (t := i32) (workPtr + scopeOffBv) sc0 ⋆
            array (t := i32) (workPtr + litMapOffBv) ([] : List (BitVec 32)) ⋆
            region (workPtr + litMapOffBv) subWorkLenBv.toNat ⋆ Pad ⋆ R)) mS1 := by
          unfold CheckMem at hmS1C; dsimp only [stS, stInit] at hmS1C; framecalc using hmS1C
        exact wp_drv_check_assume hRd32 hprob hcert haoEq hnAssertsE hstepAt hsoffEq hswEnd
          hconclE hnpE hnaE hpbS1 hcbS1 fun okBv h01 hok => by
            simp only [wp]
            exact hJok okBv mS1 ⟨h01, hmS1C, fun h1 => ⟨hok h1, by bv_omega, by bv_omega⟩⟩
      · exact wp_drv_dispatch_rest (R := Pad ⋆ R) hTsn hDtQ hCc hLfk hBvp hLia rfl hsLt hinvS
          (by framecalc using hmS1C) fun okBv mOk h01 hmOk hok => by
            simp only [wp]; exact hJok okBv mOk ⟨h01, by framecalc using hmOk, hok⟩

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
