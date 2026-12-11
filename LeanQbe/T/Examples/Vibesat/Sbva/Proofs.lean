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
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Factor.TryLitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.TryLitWp
import LeanQbe.T.Examples.Kissat.Proofs.Factor.FactorTopHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.FactorTopWp
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Probe.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters2
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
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

open Std.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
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

private c0_subexpr! sbvaMainLoopSub from vibesat_sbva_factor_body at
  [to_jnz 3, jnzF, to_call "kissat_factor_connect_clauses", callSkip, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group]
private c0_subexpr! sbvaEndExitSub from sbvaMainLoopSub at [body 0, body 0]
private c0_subexpr! sbvaPopStepSub from sbvaMainLoopSub at
  [body 0, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT, to_group]
private c0_subexpr! sbvaTryScanSub from sbvaPopStepSub at [body 0]

private noncomputable def sbvaEndExitExpr := @sbvaEndExitSub
private noncomputable def sbvaPopStepExpr := @sbvaPopStepSub
private noncomputable def sbvaTryScanExpr := @sbvaTryScanSub

private def withBubbleDown (Γ : Env) : Env := fun f as rs xs m Q X =>
  if h : f = "kissat_bubble_down" ∧ as = [i64, i32] ∧ rs = [] then
    Heap.bubbleDownSpec (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X
  else Γ f as rs xs m Q X

private theorem has_bd_self (Γ : Env) :
    (withBubbleDown Γ).Has "kissat_bubble_down" Heap.bubbleDownSpec :=
  fun _ _ _ _ hs => by simp [withBubbleDown]; exact hs

private theorem has_bd_ne {Γ : Env} {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (hne : f ≠ "kissat_bubble_down") (h : Γ.Has f S) : (withBubbleDown Γ).Has f S :=
  fun xs m Q X hs => by simp [withBubbleDown, hne]; exact h xs m Q X hs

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
      (hne : f ≠ "kissat_bubble_down") (hk : ∀ v, DropUnbumpRel (k₁ v) (k₂ v)) :
      DropUnbumpRel (.call f args k₁) (.call f args k₂)
  | drop_unbump {rs} (hp : BitVec 64) {k₁ k₂ : Expr Val Cont rs} (hk : DropUnbumpRel k₁ k₂) :
      DropUnbumpRel (facUnbumpFreshExpr hp (BitVec.allOnes 64) k₁) k₂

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
      DropUnbumpBlocksRel bs₁ bs₂ → Closed Γ Q X bs₂ Js → Closed (withBubbleDown Γ) Q X bs₁ Js
  | _, [], .nil, .nil, _, (), .nil, _ => trivial
  | _, _ :: _, .cons _ _, .cons _ _, _, (_, _), .cons hb hbs, hcl =>
    ⟨fun xs m hm => hcl.1 xs m (wp_dropUnbump (hb xs) hm), closed_dropUnbump hbs hcl.2⟩

private theorem wp_dropUnbump {Γ : Env} {X : XPost} :
    ∀ {rs} {e₁ e₂ : Expr Val Cont rs}, DropUnbumpRel e₁ e₂ →
      ∀ {Q : Post rs} {m : Mem 64}, wp (withBubbleDown Γ) Q X e₁ m → wp Γ Q X e₂ m
  | _, _, _, .ret _, _, _, h | _, _, _, .hlt, _, _, h | _, _, _, .jump _ _, _, _, h => h
  | _, _, _, .let_ _ hk, _, _, h => Op.wp_mono (fun r hr => wp_dropUnbump (hk r) hr) h
  | _, _, _, .load _ hk, _, _, ⟨v, hv, h⟩ => ⟨v, hv, wp_dropUnbump (hk v) h⟩
  | _, _, _, .store _ _ hk, _, _, ⟨hs, h⟩ => ⟨hs, wp_dropUnbump hk h⟩
  | _, _, _, .jnz _ ht he, _, _, ⟨h1, h2⟩ =>
    ⟨fun hc => wp_dropUnbump ht (h1 hc), fun hc => wp_dropUnbump he (h2 hc)⟩
  | _, _, _, .group hbs he, _, _, h =>
    fun Js hcl => wp_dropUnbump (he Js) (h Js (closed_dropUnbump (hbs Js) hcl))
  | _, _, _, .call f _ hne hk, _, _, ⟨P, E, hcall, hP, hE⟩ =>
    ⟨P, E, by simpa [withBubbleDown, hne] using hcall,
      fun r m' hp => wp_dropUnbump (hk r) (hP r m' hp), hE⟩
  | _, _, _, .drop_unbump _ hk, Q, _, h => by
    dsimp only [facUnbumpFreshExpr, facUnbumpFreshLoopExpr, cLet, cLd, wp, Op.wp, lift2, vals,
      Arg.val] at h
    rcases h with ⟨_, _, _, _, hgrp⟩
    refine wp_dropUnbump hk <| hgrp (fun _ m' => wp (withBubbleDown Γ) Q X _ m', ())
      ⟨fun (p1, ()) _ hb => ?_, trivial⟩
    dsimp only [wp, Op.wp, lift2, vals, Arg.val] at hb
    exact hb.2 (by simp [liftCmp, CmpOp.evalBits, BitVec.ult]; have := p1.isLt; omega)
end

private theorem sbva_end_exit_rel (hp tmPtr trPtr : BitVec 64) (hsz : BitVec 32) :
    DropUnbumpRel (facEndExitExpr hp (BitVec.allOnes 64) tmPtr trPtr hsz)
      (sbvaEndExitExpr hp tmPtr trPtr hsz) := by
  unfold sbvaEndExitExpr
  dsimp only [facEndExitExpr, sbvaEndExitSub, facStampAndFlushExpr, cLet, cLd, cSt]
  repeat (first
    | exact DropUnbumpRel.ret _ | exact DropUnbumpRel.hlt | exact DropUnbumpRel.jump _ _
    | refine DropUnbumpRel.drop_unbump _ ?_ | refine DropUnbumpRel.let_ _ (fun _ => ?_)
    | refine DropUnbumpRel.load _ (fun _ => ?_) | refine DropUnbumpRel.store _ _ ?_
    | refine DropUnbumpRel.jnz _ ?_ ?_ | refine DropUnbumpRel.group (fun _ => ?_) (fun _ => ?_)
    | refine DropUnbumpRel.call _ _ (by decide) (fun _ => ?_)
    | exact DropUnbumpBlocksRel.nil | refine DropUnbumpBlocksRel.cons (fun _ => ?_) ?_)

private abbrev ZeroMem (hp : BitVec 64) (h : FullHdr) (ws tm tr : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.wsort ws ⋆ array (t := i32) h.tarjan_mark tm ⋆
    array (t := i32) h.tarjan_reach tr ⋆ R
fc_unfold ZeroMem

private abbrev MainMem (hp : BitVec 64) (h : FullHdr) (v8 : List (BitVec 8))
    (fl rp tm tr : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values v8 ⋆ array (t := i32) h.flags fl ⋆
    array (t := i32) h.repr rp ⋆ array (t := i32) h.tarjan_mark tm ⋆
    array (t := i32) h.tarjan_reach tr ⋆ R
fc_unfold MainMem

private def sbvaPushLitExpr (flPtr rpPtr tmPtr trPtr vb : BitVec 64)
    (lit hsz mask : BitVec 32) {rs : List Ty} (J : Cont [i32]) : Expr Val Cont rs :=
  cLet (OpCode.mul i64) (Arg.var vb, Arg.imm 4, ()) fun p1 =>
  cLet (OpCode.add i64) (Arg.var flPtr, Arg.var p1.fst, ()) fun p2 =>
  cLd i32 (Arg.var p2.fst) fun ld1 =>
  cLet (OpCode.and i32) (Arg.var ld1, Arg.imm mask, ()) fun p3 =>
  cLet (OpCode.cmp CmpOp.ne i32) (Arg.var p3.fst, Arg.imm 0, ()) fun p4 =>
  Expr.jnz (Arg.var p4.fst)
    (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun r =>
        Expr.jump J (Arg.var r.fst, ())) Blocks.nil) fun J2 =>
      cLet (OpCode.zext 32 64) (Arg.var lit, ()) fun p5 =>
      cLet (OpCode.mul i64) (Arg.var p5.fst, Arg.imm 4, ()) fun p6 =>
      cLet (OpCode.add i64) (Arg.var rpPtr, Arg.var p6.fst, ()) fun p7 =>
      cLd i32 (Arg.var p7.fst) fun ld2 =>
      cLet (OpCode.cmp CmpOp.ugt i32) (Arg.var ld2, Arg.imm 1, ()) fun p8 =>
      Expr.jnz (Arg.var p8.fst)
        (cLet (OpCode.zext 32 64) (Arg.var hsz, ()) fun p9 =>
         cLet (OpCode.mul i64) (Arg.var p9.fst, Arg.imm 4, ()) fun p10 =>
         cLet (OpCode.add i64) (Arg.var tmPtr, Arg.var p10.fst, ()) fun p11 =>
         cSt i32 (Arg.var lit) (Arg.var p11.fst)
         (cLet (OpCode.zext 32 64) (Arg.var lit, ()) fun p12 =>
          cLet (OpCode.mul i64) (Arg.var p12.fst, Arg.imm 4, ()) fun p13 =>
          cLet (OpCode.add i64) (Arg.var trPtr, Arg.var p13.fst, ()) fun p14 =>
          cSt i32 (Arg.var hsz) (Arg.var p14.fst)
          (Expr.call (as := [i64, i64, i64, i32]) (bs := []) "kissat_factor_heap_up"
            (Arg.var tmPtr, Arg.var trPtr, Arg.var rpPtr, Arg.var hsz, ()) fun _ =>
           cLet (OpCode.add i32) (Arg.var hsz, Arg.imm 1, ()) fun p15 =>
           Expr.jump J2.fst (Arg.var p15.fst, ()))))
        (Expr.jump J2.fst (Arg.var hsz, ())))
    (Expr.jump J (Arg.var hsz, ()))

private theorem sbva_build_push_lit_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hUp : Γ.Has "kissat_factor_heap_up" factorHeapUpSpec)
    {hp flPtr rpPtr tmPtr trPtr : BitVec 64} {h_mem : FullHdr}
    (hfl_p : flPtr = h_mem.flags) (hrp_p : rpPtr = h_mem.repr)
    (htm_p : tmPtr = h_mem.tarjan_mark) (htr_p : trPtr = h_mem.tarjan_reach)
    {v8 : List (BitVec 8)} {fl rp tm tr : List (BitVec 32)} {Rb : Mem 64 → Prop} {m : Mem 64}
    {vb : BitVec 64} {lit hsz mask : BitVec 32} {J : Cont [i32]} {mv cv : Nat}
    (hmv_lt : h_mem.max_vars.toNat < 2 * dimacsBound)
    (hcv_eq : cv = h_mem.cur_vars.toNat) (hmv_eq : mv = h_mem.max_vars.toNat)
    (hcv_le : cv ≤ mv) (hvb_lt : vb.toNat < cv)
    (hfl_l : fl.length = mv) (hrp_l : rp.length = 2 * mv)
    (htm_l : tm.length = 2 * mv) (htr_l : tr.length = 2 * mv)
    (hlt : lit.toNat < 2 * cv) (hhsz_lt : hsz.toNat < 2 * cv)
    (htm_lt : ∀ i < hsz.toNat, (tm[i]?.getD 0#32).toNat < 2 * cv)
    (hm : MainMem hp h_mem v8 fl rp tm tr Rb m)
    (hJ : ∀ hsz' m', (hsz'.toNat ≤ hsz.toNat + 1 ∧ ∃ tm' tr',
        tm'.length = 2 * mv ∧ tr'.length = 2 * mv ∧
        (∀ i < hsz'.toNat, (tm'[i]?.getD 0#32).toNat < 2 * cv) ∧
        MainMem hp h_mem v8 fl rp tm' tr' Rb m') → J (hsz', ()) m') :
    wp Γ Q X (sbvaPushLitExpr flPtr rpPtr tmPtr trPtr vb lit hsz mask J) m := by
  unfold sbvaPushLitExpr; rw [hfl_p, hrp_p, htm_p, htr_p]
  dsimp only [cLet, cLd, cSt]; subst hcv_eq hmv_eq
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_join_state1 (fun x : BitVec 32 => x)
          (fun hsz' mx => hsz'.toNat ≤ hsz.toNat + 1 ∧ ∃ tm' tr',
            tm'.length = 2 * h_mem.max_vars.toNat ∧ tr'.length = 2 * h_mem.max_vars.toNat ∧
            (∀ i < hsz'.toNat, (tm'[i]?.getD 0#32).toNat < 2 * h_mem.cur_vars.toNat) ∧
            MainMem hp h_mem v8 fl rp tm' tr' Rb mx)
        · rintro J2 hsz' m' hpkg; rw [Blocks.get_here, wp_jump]; exact hJ hsz' m' hpkg
        · intro J2 _; dsimp only; sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i pk_tm hpk_tm _ _ _ pk_tr hpk_tr _ hm_tr
                obtain ⟨htm', htr', htm_le⟩ :=
                  fac_heap_push_lists hcv_le rfl htm_l htr_l hlt hhsz_lt htm_lt hpk_tm hpk_tr
                refine fac_heapUp_arr hUp (h := h_mem) hmv_lt hcv_le hrp_l htm' htr'
                  (Nat.le_refl _) hhsz_lt htm_le (by simpa only [MainMem, sep_assoc] using hm_tr) ?_
                intro tm' tr' m' htm'' htr'' htm'_le hm'
                have hhsz_n : (hsz + (1 : BitVec 32)).toNat = hsz.toNat + 1 := by
                  have hmv_un := hmv_lt; unfold dimacsBound at hmv_un
                  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                sym => fsteps_nogrp; · ftactic =>
                  exact ⟨by rw [hhsz_n]; exact Nat.le_refl _, tm', tr', htm'', htr'',
                    fun i hi => htm'_le i (by rw [hhsz_n] at hi; omega),
                    by simpa only [MainMem, sep_assoc] using hm'⟩
            · ftactic => exact ⟨Nat.le_succ _, tm, tr, htm_l, htr_l, htm_lt, hm⟩
    · ftactic => exact ⟨Nat.le_succ _, tm, tr, htm_l, htr_l, htm_lt, hm⟩

private structure FacStepSt (F0 : CNF Nat) (h : FullHdr) (vs : ArrVals) (hp : BitVec 64)
    (R : Mem 64 → Prop) (F_m : List (List Nat)) (h_m : FullHdr) (vs_m : ArrVals)
    (m : Mem 64) : Prop where
  hb : FactorHdrBounds h_m
  hlen : ArrLensOk h_m factorAllArrs vs_m
  hw : FactorWitnessInv F0 F_m h_m vs_m
  hnod : ArenaVarsNodup h_m.arena_len.toNat vs_m.arena
  hmrk : MrkZero h_m vs_m
  hlm : LmZero h_m vs_m
  hdm : h_m.dense_mode ≠ 0#64
  h_cv_le : h.cur_vars.toNat ≤ h_m.cur_vars.toNat
  h_al_le : h.arena_len.toNat ≤ h_m.arena_len.toNat
  h_refs : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
    r ∈ arenaClauseRefs vs_m.arena h_m.arena_len.toNat
  h_te_le : h.trail_end.toNat ≤ h_m.trail_end.toNat
  h_gu23 : vs_m.glue_used[23]? = vs.glue_used[23]?
  hlw0 : h_m.cur_level = 0#64
  h_is_all : h_m = factorAllHdr h h_m.cur_vars h_m.arena_len h_m.arena_garbage h_m.wlen
    h_m.wusable h_m.trail_end h_m.unassigned h_m.unflushed h_m.num_irred h_m.num_binary
    h_m.heap_len h_m.q_first h_m.q_last h_m.inconsistent h_m.oom h_m.bva_cnt h_m.q_cur_stamp
    h_m.q_search_idx h_m.q_search_stamp h_m.ant_sz h_m.res_sz
  hm : (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_m ⋆ R) m

private theorem sbva_try_scan_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hTry : Γ.Has "vibesat_sbva_try_literal" factorTryLiteralSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    {F0 : CNF Nat} {F_m : List (List Nat)} {h h_m : FullHdr} {vs vs_m : ArrVals}
    {R : Mem 64 → Prop} {hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64}
    {lit hsz' : BitVec 32} {J_loop : Cont [i32]} {m : Mem 64}
    (htm_p : tmPtr = h_m.tarjan_mark) (htr_p : trPtr = h_m.tarjan_reach)
    (hrp_p : rpPtr = h_m.repr) (hfl_p : flPtr = h_m.flags) (hval_p : valPtr = h_m.values)
    (hst : FacStepSt F0 h vs hp R F_m h_m vs_m m)
    (hlit_lt : lit.toNat < 2 * h_m.cur_vars.toNat) (hhsz_le : hsz'.toNat ≤ 2 * h_m.cur_vars.toNat)
    (htm_lt : ∀ i < hsz'.toNat, (vs_m.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_m.cur_vars.toNat)
    (hJ : ∀ (st' : Nat × BitVec 32) (m' : Mem 64),
      factorMainMeasure h.max_vars.toNat st'.1 st'.2.toNat <
        factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) →
      MainLoopInv F0 h vs hp R st' m' → J_loop (st'.2, PUnit.unit) m') :
    wp Γ Q X
      (sbvaTryScanExpr hp initCv tmPtr trPtr flPtr rpPtr valPtr (J_loop, ()) lit hsz') m := by
  rcases hst with ⟨hb_m, hlen_m, hw_m, hnod_m, hmrk_m, hlm_m, hdm_m, h_cv_le, h_al_le, h_refs,
    h_te_le, h_gu23, hlw0_m, h_is_all, hm⟩
  unfold sbvaTryScanExpr; dsimp only [sbvaTryScanSub, cLet, cLd, cSt]
  have hmv_lt := hb_m.max_vars_lt; unfold dimacsBound at hmv_lt; have hcv_mv := hb_m.cur_vars_le
  have hu_div : (lit >>> 1#32).toNat = lit.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hfl_l : vs_m.flags.length = h_m.max_vars.toNat := hlen_m .flags (by decide)
  have hval_l : vs_m.values.length = 2 * h_m.max_vars.toNat := hlen_m .values (by decide)
  have hrp_l : vs_m.repr.length = 2 * h_m.max_vars.toNat := hlen_m .repr (by decide)
  have hu_fl : (BitVec.setWidth 64 (lit >>> 1#32)).toNat < vs_m.flags.length := by
    rw [BitVec.toNat_setWidth, hu_div, Nat.mod_eq_of_lt (by omega)]; omega
  have hlit_val : (BitVec.setWidth 64 lit).toNat < vs_m.values.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
  have hlit_rp : (BitVec.setWidth 64 lit).toNat < vs_m.repr.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
  have hlt_step : factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat hsz'.toNat <
      factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) :=
    factorMainMeasure_lt_of_hsz (Nat.lt_succ_self _)
  have hml_m : MainLoopInv F0 h vs hp R (h_m.cur_vars.toNat, hsz') m :=
    ⟨F_m, h_m, vs_m, rfl, hb_m, hlen_m, hw_m, hnod_m, hmrk_m, hlm_m, hdm_m, h_cv_le,
      h_al_le, h_refs, h_te_le, h_gu23, hlw0_m, h_is_all, hhsz_le, htm_lt, hm⟩
  rw [hfl_p, hrp_p, hval_p]; sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_join_state1 (fun mask : BitVec 32 => mask) (fun _ mx => mx = m)
        · rintro Js_2 mask mx hmx_eq; rw [hmx_eq, Blocks.get_here]; dsimp only
          have hmf := arrSet_carve_sep facFilterArrs_sub factorAllArrs_nodup facFilterArrs_nodup hm
          generalize hRf : ArrSet h_m (factorAllArrs.filter fun x =>
            decide ¬x ∈ facFilterArrs) vs_m ⋆ R = Rf
          have hmf' : (Eq (h_m.At hp) ⋆ array (t := Ty.bits 8) h_m.values vs_m.values ⋆
              array (t := i32) h_m.flags vs_m.flags ⋆ array (t := i32) h_m.repr vs_m.repr ⋆ Rf) m :=
            by rw [← hRf]; simpa only [facFilterArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
              sep_emp, sep_assoc] using hmf
          clear hmf; sym =>
            fsteps_nogrp
            · ftactic => exact hJ (h_m.cur_vars.toNat, hsz') m hlt_step hml_m
            · ftactic => exact hJ (h_m.cur_vars.toNat, hsz') m hlt_step hml_m
            · ftactic => exact hJ (h_m.cur_vars.toNat, hsz') m hlt_step hml_m
            all_goals
              (ftactic =>
                rename_i mf pk_fl hpk_fl hpk_len hmf_out; let vs_f := vs_m.set .flags pk_fl
                have hlen_f : ArrLensOk h_m factorAllArrs vs_f :=
                  fac_arrLensOk_congr (FullHdr.CfgEq.refl h_m) hlen_m fun a _ => by
                    cases a <;> first | rfl | exact hpk_len
                have hm_f : (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_f ⋆ R) mf := by
                  have h1 : (Eq (h_m.At hp) ⋆ ArrSet h_m facFilterArrs vs_f ⋆ Rf) mf := by
                    simpa only [facFilterArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
                      sep_assoc, vs_f, FullHdr.At] using hmf_out
                  rw [← hRf] at h1
                  simpa only [sep_assoc] using arrSet_uncarve_sep facFilterArrs_sub
                    factorAllArrs_nodup facFilterArrs_nodup (FullHdr.CfgEq.refl h_m)
                    (fun a ha hna => facSetFlags_out a ha hna) (by simpa only [sep_assoc] using h1)
                have hw_f : FactorWitnessInv F0 F_m h_m vs_f :=
                  fac_witnessInv_arrs hw_m rfl rfl rfl rfl rfl rfl rfl rfl
                first
                | exact hJ (h_m.cur_vars.toNat, hsz') mf hlt_step
                    ⟨F_m, h_m, vs_f, rfl, hb_m, hlen_f, hw_f, hnod_m, hmrk_m, hlm_m, hdm_m,
                      h_cv_le, h_al_le, h_refs, h_te_le, h_gu23, hlw0_m, h_is_all, hhsz_le, htm_lt,
                      hm_f⟩
                | (clear hmf' hmf_out hRf Rf
                   apply wp_join_state1 (fun x : BitVec 32 => x) (fun hsz3 mx => ∃ cv3 : Nat,
                     factorMainMeasure h.max_vars.toNat cv3 hsz3.toNat <
                       factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) ∧
                     MainLoopInv F0 h vs hp R (cv3, hsz3) mx)
                   · rintro Js_3 hsz3 m3 ⟨cv3, hlt3, hml3⟩
                     rw [Blocks.get_here, wp_jump]; exact hJ (cv3, hsz3) m3 hlt3 hml3
                   · intro Js_3 hJs_3; dsimp only
                     have hm_try := arrSet_carve_sep factorTryLitArrs_sub_all factorAllArrs_nodup
                       factorTryLitArrs_nodup hm_f
                     refine wp_call_of_spec _ _ (hTry (hp, lit, initCv, ()) mf _ _
                       ⟨F0, F_m, h_m, vs_f, _, hb_m, arrLensOk_mono factorTryLitArrs_sub_all hlen_f,
                         hw_f, hnod_m, hmrk_m, hlm_m, hdm_m, hlit_lt,
                         by simpa only [sep_assoc] using hm_try, ?_⟩)
                     intro ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
                       bva' asz' rsz' vs_sub m_t h_t hb_t hlen_sub hw_ex hnod_t hmrk_t hlm_t hdm_t
                       ht_cv_le ht_al_le ht_refs ht_te_le ht_gu23 hok_bva hm_t
                     obtain ⟨F_t, hw_t⟩ := hw_ex; let vs_t := facSetTryLit vs_sub vs_f
                     have hcfg_mt := factorTryLitHdr_cfgEq h_m cv' al' ag' wl' wu' te' unass' unfl'
                       ni' nb' hl' qf' ql' inc' oom' bva' asz' rsz'
                     have hlen_t := facSetTryLit_arrLensOk hcfg_mt hlen_sub hlen_f
                     have hm_t_rw : (Eq (h_t.At hp) ⋆ ArrSet h_t factorTryLitArrs vs_t ⋆
                         (ArrSet h_m (factorAllArrs.filter fun x =>
                           decide ¬x ∈ factorTryLitArrs) vs_f ⋆ R)) m_t := by
                       rw [ArrSet.congr_vals (h := h_t) (as := factorTryLitArrs)
                         (vs := vs_sub) (vs' := vs_t) (fun a ha => by
                           cases a <;> first | rfl | exact absurd ha (by decide))]
                       simpa only [sep_assoc, FullHdr.At] using hm_t
                     have hm_t_all' : (Eq (h_t.At hp) ⋆ ArrSet h_t factorAllArrs vs_t ⋆ R) m_t := by
                       simpa only [sep_assoc] using arrSet_uncarve_sep factorTryLitArrs_sub_all
                         factorAllArrs_nodup factorTryLitArrs_nodup hcfg_mt
                         (fun a ha hna => facSetTryLit_out a ha hna) hm_t_rw
                     have h_t_all := fac_tryLitHdr_of_allHdr h h_m h_is_all cv' al' ag' wl' wu' te'
                       unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz' rsz'
                     have hw_t' : FactorWitnessInv F0 F_t h_t vs_t :=
                       fac_witnessInv_arrs hw_t rfl rfl rfl rfl rfl rfl rfl rfl
                     have htm_lt_t : ∀ i < hsz'.toNat,
                         (vs_t.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat :=
                           fun i hi =>
                       by have := htm_lt i hi; change (vs_m.tarjan_mark[i]?.getD _).toNat < _; omega
                     have h_refs_t := fac_arenaClauseRefs_mono_trans h_refs ht_refs
                     have hmv_m : h_m.max_vars = h.max_vars := by rw [h_is_all]; rfl
                     have hmv_t : h_t.max_vars = h_m.max_vars := by
                       dsimp only [h_t, factorTryLitHdr]; rfl
                     have htm_mt : h_m.tarjan_mark = h_t.tarjan_mark := by
                       dsimp only [h_t, factorTryLitHdr]; rfl
                     have htr_mt : h_m.tarjan_reach = h_t.tarjan_reach := by
                       dsimp only [h_t, factorTryLitHdr]; rfl
                     have hrp_mt : h_m.repr = h_t.repr := by dsimp only [h_t, factorTryLitHdr]; rfl
                     have hgu23_t : vs_t.glue_used[23]? = vs.glue_used[23]? := ht_gu23.trans h_gu23
                     cases ok with
                     | false =>
                       apply wp_jnz_false rfl; rw [wp_jump]
                       have hlt_ok : factorMainMeasure h.max_vars.toNat h_t.cur_vars.toNat
                           hsz'.toNat < factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat
                             (hsz'.toNat + 1) := by
                         by_cases hlt : h_m.cur_vars.toNat < h_t.cur_vars.toNat
                         · have := hb_t.cur_vars_le
                           have := congrArg BitVec.toNat (hmv_t.trans hmv_m)
                           exact factorMainMeasure_lt_of_cv hlt (by omega) (by omega)
                         · rw [show h_t.cur_vars.toNat = h_m.cur_vars.toNat by omega]
                           exact factorMainMeasure_lt_of_hsz (Nat.lt_succ_self _)
                       exact hJs_3 hsz' m_t ⟨h_t.cur_vars.toNat, hlt_ok, F_t, h_t, vs_t, rfl, hb_t,
                         hlen_t, hw_t', hnod_t, hmrk_t, hlm_t, hdm_t, by omega, by omega, h_refs_t,
                         by omega, hgu23_t, hw_t'.cur_level_zero, h_t_all, by dsimp only; omega,
                         htm_lt_t, hm_t_all'⟩
                     | true =>
                       obtain ⟨hcv_strict, bk, hbva⟩ := hok_bva rfl; apply wp_jnz_true rfl
                       exact fac_touch_scan_wp hCap hUpd (htm_p.trans htm_mt) (htr_p.trans htr_mt)
                         hrp_mt.symm hb_t hlen_t hw_t' hlm_t (by omega) htm_lt_t hbva hm_t_all'
                         fun hsz'' vs'' m'' hhsz''_le hlen'' hlm'' hout'' hwv'' htm'' hm'' =>
                           have hlt_t : factorMainMeasure h.max_vars.toNat h_t.cur_vars.toNat
                               hsz''.toNat < factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat
                                 (hsz'.toNat + 1) := by
                             have := hb_t.cur_vars_le
                             have := congrArg BitVec.toNat (hmv_t.trans hmv_m)
                             exact factorMainMeasure_lt_of_cv hcv_strict (by omega) (by omega)
                           have h_out (a : ArrayFieldTag) (hna : a ∉ facUpdLoopArrs := by decide)
                               (hnl : a ≠ .lit_mark := by decide) (ha : a ∈ factorAllArrs := by
                                 decide) :
                               vs''.get a = vs_t.get a := hout'' a ha hna hnl
                           have hw'' : FactorWitnessInv F0 F_t h_t vs'' := fac_witnessInv_arrs hw_t'
                             (h_out .arena) (h_out .values) (h_out .trail) (h_out .level)
                             (h_out .trail_pos) (h_out .reason) hwv'' (h_out .watch_stk)
                           hJs_3 hsz'' m'' ⟨h_t.cur_vars.toNat, hlt_t, F_t, h_t, vs'', rfl, hb_t,
                             hlen'', hw'', by rw [show vs''.arena = vs''.get .arena from rfl,
                               h_out .arena]; exact hnod_t,
                             fun v hv => by rw [show vs''.mark = vs''.get .mark from rfl,
                               h_out .mark]; exact hmrk_t v hv,
                             hlm'', hdm_t, by omega, by omega,
                             by rw [show vs''.arena = vs''.get .arena from rfl,
                               h_out .arena]; exact h_refs_t,
                             by omega, by change (vs''.get .glue_used)[23]? = _
                                          rw [h_out .glue_used]; exact hgu23_t,
                             hw''.cur_level_zero, h_t_all, hhsz''_le, htm'', hm''⟩))
        · intro Js_2 _; dsimp only; sym => fsteps_nogrp <;> · ftactic => rfl

private theorem sbva_pop_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec)
    (hTry : Γ.Has "vibesat_sbva_try_literal" factorTryLiteralSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    {F0 : CNF Nat} {F_m : List (List Nat)} {h h_m : FullHdr} {vs vs_m : ArrVals}
    {R : Mem 64 → Prop} {hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64}
    {lit hsz' : BitVec 32} {J_loop : Cont [i32]} {m : Mem 64}
    (htm_p : tmPtr = h_m.tarjan_mark) (htr_p : trPtr = h_m.tarjan_reach)
    (hrp_p : rpPtr = h_m.repr) (hfl_p : flPtr = h_m.flags) (hval_p : valPtr = h_m.values)
    (hst : FacStepSt F0 h vs hp R F_m h_m vs_m m)
    (hlit_lt : lit.toNat < 2 * h_m.cur_vars.toNat) (hhsz_lt : hsz'.toNat < 2 * h_m.cur_vars.toNat)
    (htm_lt : ∀ i < hsz'.toNat + 1, (vs_m.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_m.cur_vars.toNat)
    (hJ : ∀ (st' : Nat × BitVec 32) (m' : Mem 64),
      factorMainMeasure h.max_vars.toNat st'.1 st'.2.toNat <
        factorMainMeasure h.max_vars.toNat h_m.cur_vars.toNat (hsz'.toNat + 1) →
      MainLoopInv F0 h vs hp R st' m' → J_loop (st'.2, PUnit.unit) m') :
    wp Γ Q X
      (sbvaPopStepExpr hp initCv tmPtr trPtr flPtr rpPtr valPtr (J_loop, ()) lit hsz') m := by
  unfold sbvaPopStepExpr; dsimp only [sbvaPopStepSub, cLet, cLd, cSt]
  have hmv_lt := hst.hb.max_vars_lt; unfold dimacsBound at hmv_lt; have hcv_mv := hst.hb.cur_vars_le
  have hfl_l : vs_m.flags.length = h_m.max_vars.toNat := hst.hlen .flags (by decide)
  have htm_l : vs_m.tarjan_mark.length = 2 * h_m.max_vars.toNat := hst.hlen .tarjan_mark (by decide)
  have htr_l : vs_m.tarjan_reach.length = 2 * h_m.max_vars.toNat :=
    hst.hlen .tarjan_reach (by decide)
  have hrp_l : vs_m.repr.length = 2 * h_m.max_vars.toNat := hst.hlen .repr (by decide)
  apply wp_join_state (α := PUnit) (fun x => x)
    (fun _ mx => ∃ vs_1 : ArrVals, FacStepSt F0 h vs hp R F_m h_m vs_1 mx ∧
      (∀ i < hsz'.toNat, (vs_1.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_m.cur_vars.toNat))
  · rintro Js_1 ⟨⟩ mx ⟨vs_1, hst1, htm1⟩; rw [Blocks.get_here]
    exact sbva_try_scan_wp hCap hTry hUpd htm_p htr_p hrp_p hfl_p hval_p hst1 hlit_lt (by omega)
      htm1 hJ
  · intro Js_1 _; dsimp only; rw [htm_p, htr_p, hrp_p]; sym =>
      fsteps_nogrp
      · ftactic =>
          have hhsz_pos : 0 < hsz'.toNat := ‹0 < hsz'.toNat›
          have hm_c := arrSet_carve_sep facMainArrs_sub factorAllArrs_nodup facMainArrs_nodup hst.hm
          generalize hRm : ArrSet h_m (factorAllArrs.filter fun x =>
            decide ¬x ∈ facMainArrs) vs_m ⋆ R = Rm
          have hm_c' : (Eq (h_m.At hp) ⋆ array (t := i8) h_m.values vs_m.values ⋆
              array (t := i32) h_m.flags vs_m.flags ⋆ array (t := i32) h_m.repr vs_m.repr ⋆
              array (t := i32) h_m.tarjan_mark vs_m.tarjan_mark ⋆
              array (t := i32) h_m.tarjan_reach vs_m.tarjan_reach ⋆ Rm) m := by
            rw [← hRm]; simpa only [facMainArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
              sep_emp, sep_assoc] using hm_c
          clear hm_c
          have h0_tm : (0 : BitVec 64).toNat < vs_m.tarjan_mark.length := by change 0 < _; omega
          have hsz_tm : (BitVec.setWidth 64 hsz').toNat < vs_m.tarjan_mark.length := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
          sym => fsteps_nogrp; · tactic =>
            rename_i pk_tm hpk_tm _ _
            have hpk_tm0 : pk_tm[0]?.getD 0#32 = vs_m.tarjan_mark[hsz'.toNat] := by
              rw [hpk_tm]; exact list_getElem_set_self' vs_m.tarjan_mark
                (by omega : 0 < vs_m.tarjan_mark.length) vs_m.tarjan_mark[hsz'.toNat] 0#32
            have hlast_lt : (vs_m.tarjan_mark[hsz'.toNat]).toNat < 2 * h_m.cur_vars.toNat := by
              simpa [List.getElem?_eq_getElem (by omega : hsz'.toNat < vs_m.tarjan_mark.length)]
                using htm_lt hsz'.toNat (by omega)
            have hpk_len : pk_tm.length = 2 * h_m.max_vars.toNat := by rw [hpk_tm]; simp [htm_l]
            have hpk0_tr : (BitVec.setWidth 64 pk_tm[0]).toNat < vs_m.tarjan_reach.length := by
              rw [BitVec.toNat_setWidth, show pk_tm[0] = pk_tm[0]?.getD 0#32 by
                simp [List.getElem?_eq_getElem (by omega : 0 < pk_tm.length)], hpk_tm0,
                Nat.mod_eq_of_lt (by omega)]; omega
            sym => fsteps_nogrp; · ftactic =>
              rename_i pk_tr _ hpk_tr hm2
              refine fac_heapDown_arr hDown (by unfold dimacsBound; exact hmv_lt) hcv_mv hrp_l
                hpk_len (by rw [hpk_tr]; simp [htr_l]) (by omega) hhsz_pos (fun i hi => by
                  rcases Nat.eq_or_lt_of_le (Nat.zero_le i) with rfl | _
                  · rw [hpk_tm0]; exact hlast_lt
                  · rw [hpk_tm, list_getElem_set_ne' _ (by omega)]; exact htm_lt i (by omega))
                (by simpa only [sep_assoc] using hm2) ?_
              intro tm' tr' m'' htm' htr' htm'' hm''
              sym => fsteps_nogrp; · ftactic =>
                let vs_1 := facSetMain vs_m vs_m.flags tm' tr'
                have h1 : (Eq (h_m.At hp) ⋆ ArrSet h_m facMainArrs vs_1 ⋆ Rm) m'' := by
                  simpa only [facMainArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
                    sep_assoc, vs_1, FullHdr.At, facSetMain] using hm''
                rw [← hRm] at h1
                exact ⟨vs_1, ⟨hst.hb, facSetMain_arrLensOk hst.hlen hfl_l htm' htr',
                  fac_witnessInv_arrs hst.hw rfl rfl rfl rfl rfl rfl rfl rfl,
                  hst.hnod, hst.hmrk, hst.hlm, hst.hdm, hst.h_cv_le, hst.h_al_le, hst.h_refs,
                  hst.h_te_le, hst.h_gu23, hst.hlw0, hst.h_is_all,
                  by simpa only [sep_assoc] using arrSet_uncarve_sep facMainArrs_sub
                      factorAllArrs_nodup facMainArrs_nodup (FullHdr.CfgEq.refl h_m)
                      (fun a ha hna =>
                        facSetMain_out a ha hna) (by simpa only [sep_assoc] using h1)⟩,
                  htm''⟩
      · ftactic => exact ⟨vs_m, hst, fun i hi => htm_lt i (by omega)⟩

private theorem sbva_main_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hExtGet : Γ.Has "kissat_ext_get64" Limits.extGet64Spec)
    (hExtSet : Γ.Has "kissat_ext_set64" Limits.extSet64Spec)
    (hFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec)
    (hDown : Γ.Has "kissat_factor_heap_down" factorHeapDownSpec)
    (hTry : Γ.Has "vibesat_sbva_try_literal" factorTryLiteralSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {hp initCv tmPtr trPtr rpPtr flPtr valPtr : BitVec 64} {initHsz : BitVec 32} {m : Mem 64}
    (htm_p : tmPtr = h.tarjan_mark) (htr_p : trPtr = h.tarjan_reach)
    (hrp_p : rpPtr = h.repr) (hfl_p : flPtr = h.flags) (hval_p : valPtr = h.values)
    (hmin : MainLoopInv F0 h vs hp R (h.cur_vars.toNat, initHsz) m)
    (hQ : ∀ (res cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' qcs'
        qsi' qss' asz' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorAllHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' qcs' qsi' qss' asz' rsz'
      FactorHdrBounds h' → ArrLensOk h' factorAllArrs vs' →
      (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → LmZero h' vs' →
      h'.dense_mode ≠ 0#64 → h.cur_vars.toNat ≤ h'.cur_vars.toNat →
      h.arena_len.toNat ≤ h'.arena_len.toNat →
      (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
        r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      h.trail_end.toNat ≤ h'.trail_end.toNat → vs'.glue_used[23]? = vs.glue_used[23]? →
      res = 1#64 → (Eq (h'.At hp) ⋆ ArrSet h' factorAllArrs vs' ⋆ R) m' →
      Q (res, PUnit.unit) m') :
    wp Γ Q X (sbvaMainLoopSub hp initCv tmPtr trPtr flPtr rpPtr valPtr initHsz) m := by
  dsimp only [sbvaMainLoopSub, cLet, cLd, cSt]
  apply wp_while_state (α := Nat × BitVec 32) (fun (_, s) => (s, PUnit.unit))
    (fun (cv, s) => factorMainMeasure h.max_vars.toNat cv s.toNat) (MainLoopInv F0 h vs hp R)
  · intro Js hJs; exact hJs (h.cur_vars.toNat, initHsz) m hmin
  · rintro Js ⟨cv, hsz⟩ mx ⟨F_m, h_m, vs_m, hcv_m, hb_m, hlen_m, hw_m, hnod_m, hmrk_m, hlm_m,
        hdm_m, h_cv_le, h_al_le, h_refs, h_te_le, h_gu23_m, hlw0_m, h_is_all, hhsz_le, htm_lt,
        hm_x⟩ hrec
    dsimp only at hcv_m hhsz_le htm_lt; rw [Blocks.get_here]; dsimp only
    have hcfg_tm : h_m.tarjan_mark = h.tarjan_mark := by rw [h_is_all]; rfl
    have hcfg_tr : h_m.tarjan_reach = h.tarjan_reach := by rw [h_is_all]; rfl
    have hcfg_rp : h_m.repr = h.repr := by rw [h_is_all]; rfl
    have hcfg_fl : h_m.flags = h.flags := by rw [h_is_all]; rfl
    have hcfg_vl : h_m.values = h.values := by rw [h_is_all]; rfl
    apply wp_join_state (α := PUnit) (fun x => x)
      (fun _ m_x => (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_m ⋆ R) m_x)
    · rintro J2 ⟨⟩ m_x hmx; rw [Blocks.get_here]
      change wp Γ Q X (sbvaEndExitExpr hp tmPtr trPtr hsz) m_x
      exact wp_dropUnbump (sbva_end_exit_rel hp tmPtr trPtr hsz) <|
        fac_end_exit_wp (has_bd_ne (by decide) hExtGet) (has_bd_ne (by decide) hExtSet)
          (has_bd_ne (by decide) hFlush) (has_bd_self Γ)
          (htm_p.trans hcfg_tm.symm) (htr_p.trans hcfg_tr.symm) hb_m hlen_m hw_m hnod_m hmrk_m
          hlm_m hdm_m h_cv_le h_al_le h_refs h_te_le h_gu23_m hlw0_m h_is_all hmx hQ
    · intro J2 _; dsimp only
      have hmv_lt := hb_m.max_vars_lt; unfold dimacsBound at hmv_lt; have hcv_mv := hb_m.cur_vars_le
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hhsz_pos : 0 < hsz.toNat := ‹0 < hsz.toNat›
            have htm_l : vs_m.tarjan_mark.length = 2 * h_m.max_vars.toNat :=
              hlen_m .tarjan_mark (by decide)
            have htr_l : vs_m.tarjan_reach.length = 2 * h_m.max_vars.toNat :=
              hlen_m .tarjan_reach (by decide)
            have h0_tm : (0 : BitVec 64).toNat < vs_m.tarjan_mark.length := by change 0 < _; omega
            have hm_ez :=
              arrSet_carve_sep facEndZeroArrs_sub factorAllArrs_nodup facEndZeroArrs_nodup hm_x
            generalize hRe : ArrSet h_m (factorAllArrs.filter fun x =>
              decide ¬x ∈ facEndZeroArrs) vs_m ⋆ R = Re
            have hm_ez' : (Eq (h_m.At hp) ⋆ array (t := i32) h_m.tarjan_mark vs_m.tarjan_mark ⋆
                array (t := i32) h_m.tarjan_reach vs_m.tarjan_reach ⋆ Re) mx := by
              rw [← hRe]; simpa only [facEndZeroArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
                sep_emp, sep_assoc] using hm_ez
            clear hm_ez
            have htm0_lt : (vs_m.tarjan_mark[0]).toNat < 2 * h_m.cur_vars.toNat := by
              simpa [List.getElem?_eq_getElem (by omega :
                0 < vs_m.tarjan_mark.length)] using htm_lt 0 hhsz_pos
            have htm0_tr :
              (BitVec.setWidth 64 vs_m.tarjan_mark[0]).toNat < vs_m.tarjan_reach.length := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
            rw [htm_p, htr_p, ← hcfg_tm, ← hcfg_tr]; sym =>
              fsteps_nogrp; · ftactic =>
                rename_i m1 pk_tr hpk_tr _ hm1
                have hpk_tr_len : pk_tr.length = 2 * h_m.max_vars.toNat := by
                  rw [hpk_tr]; simp [htr_l]
                let vs_1 := facSetTmTr vs_m vs_m.tarjan_mark pk_tr
                have hm_1 : (Eq (h_m.At hp) ⋆ ArrSet h_m factorAllArrs vs_1 ⋆ R) m1 := by
                  have h1 : (Eq (h_m.At hp) ⋆ ArrSet h_m facEndZeroArrs vs_1 ⋆ Re) m1 := by
                    simpa only [facEndZeroArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
                      sep_emp, sep_assoc, vs_1, FullHdr.At, facSetTmTr] using hm1
                  rw [← hRe] at h1
                  simpa only [sep_assoc] using arrSet_uncarve_sep facEndZeroArrs_sub
                    factorAllArrs_nodup facEndZeroArrs_nodup (FullHdr.CfgEq.refl h_m)
                    (fun a ha hna => facSetTmTr_out a ha hna) (by simpa only [sep_assoc] using h1)
                have hsz1_nat : (hsz - 1).toNat = hsz.toNat - 1 := by
                  rw [BitVec.toNat_sub, show (1 : BitVec 32).toNat = 1 from rfl]; omega
                rw [hcfg_tm, ← htm_p, hcfg_tr, ← htr_p]
                exact sbva_pop_step_wp hCap hDown hTry hUpd (htm_p.trans hcfg_tm.symm)
                  (htr_p.trans hcfg_tr.symm) (hrp_p.trans hcfg_rp.symm)
                  (hfl_p.trans hcfg_fl.symm) (hval_p.trans hcfg_vl.symm)
                  ⟨hb_m, facSetTmTr_arrLensOk hlen_m htm_l hpk_tr_len,
                    fac_witnessInv_arrs hw_m rfl rfl rfl rfl rfl rfl rfl rfl, hnod_m, hmrk_m,
                    hlm_m, hdm_m, h_cv_le, h_al_le, h_refs, h_te_le, h_gu23_m, hlw0_m, h_is_all,
                    hm_1⟩
                  htm0_lt (by rw [hsz1_nat]; omega)
                  (fun i hi => htm_lt i (by rw [hsz1_nat] at hi; omega))
                  (fun st' m'' hmeas hmin' => hrec st' m'' (by
                    rwa [hcv_m, hsz1_nat, Nat.sub_add_cancel hhsz_pos] at hmeas) hmin')
        all_goals (ftactic => exact hm_x)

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
  rintro ⟨hp, budget, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hlw, hnod, hmrk, hlm, hdm, hm, hQ⟩
  have hret1 : Q (1#64, ()) m := by
    have hself := factorAllHdr_self h
    exact hQ 1#64 h.cur_vars h.arena_len h.arena_garbage h.wlen h.wusable h.trail_end h.unassigned
      h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last h.inconsistent h.oom
      h.bva_cnt h.q_cur_stamp h.q_search_idx h.q_search_stamp h.ant_sz h.res_sz vs m hb hlen
      ⟨F_cur, hself ▸ hlw⟩ hnod hmrk hlm (hself ▸ hdm) (Nat.le_refl _) (Nat.le_refl _)
      (fun _ hr => hr) (Nat.le_refl _) rfl rfl (by simpa only [hself] using hm)
  dsimp only [Func.wp, vibesat_sbva_factor_body]
  sym =>
    fsteps_nogrp; fcall hCap; fsteps_nogrp
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic => exact hret1
    · ftactic =>
        have hm_conn := arrSet_carve_sep factorConnectArrs_sub_all factorAllArrs_nodup
          factorConnectArrs_nodup hm
        refine wp_call_of_spec _ _ (hConn (hp, ()) m _ _
          ⟨F_cur, h, vs, _, hb, arrLensOk_mono factorConnectArrs_sub_all hlen, hlw.cur_level_zero,
            hdm, hlw.arena, hlw.watches, level0WitnessInv_watchValsSound hlw, hm_conn, ?_⟩)
        intro wlen1 wu1 oom1 fl1 wvec1 rp1 wstk1 ws1 ws1_1 ws2_1 tm1 m1 h1 vs1_raw hb1 hlen1 hfw1
          hm1
        let vs1 := facSetConnect vs fl1 wvec1 rp1 wstk1 ws1 ws1_1 ws2_1 tm1
        have hh1_eq : h1 = (factorFlushHdr h wlen1 wu1).set_oom oom1 := rfl
        obtain ⟨hcfg1, hlen1_all, hw1, hnod1, hmrk1, hlm1, hdm1, hm1_all⟩ :=
          fac_conn_post hlen hlw hnod hmrk hlm hdm hh1_eq (by dsimp [vs1_raw]; cases vs; rfl) hlen1
            hfw1 hm1
        clear hm1 hm hm_conn
        generalize hR1 : ArrSet h1 factorAllArrs vs1 ⋆ R = R1
        have hm1_sep : (Eq (h1.At hp) ⋆ R1) m1 := by
          rw [← hR1]; simpa only [sep_assoc] using hm1_all
        clear hm1_all
        sym =>
          fsteps_nogrp
          · ftactic =>
              rw [← hR1] at hm1_sep
              refine wp_call_of_spec _ _ ((factorFlushLargeArr_of_spec factorAllArrs hFlush)
                (hp, ()) m1 _ _ ⟨h1, F_cur, vs1, R, watchPushArrs_sub_all, factorAllArrs_nodup,
                  factorHdrBounds_toWatch hb1, hlen1_all, factorWatchesInv_toBinFlush hw1.watches,
                  by simpa only [sep_assoc] using hm1_sep, ?_⟩)
              intro wvec2 wstk2 ws2 wlen2 wu2 m2 h2 vs2 hb2 hlen2 hinv2 hm2
              sym => fsteps_nogrp; ftactic =>
                exact fac_oom_flush_q hh1_eq rfl hlw.cur_level_zero hb1 hw1 hnod1 hmrk1 hlm1 hdm1
                  hb2
                  hlen2 (hinv2 h2.arena_len.toNat vs2.arena).1 rfl hm2 rfl rfl rfl rfl rfl rfl
                  (fun _ => rfl) (fun _ => rfl) rfl hQ
          · ftactic =>
              rename_i m1a hm1a; let h1a := h1.set_ant_sz budget
              have hcfg1a : h1.CfgEq h1a := by
                rw [show h1a = h1.set_ant_sz budget from rfl, hh1_eq,
                  factorFlushHdr_oom_to_tryLitHdr, factorTryLitHdr_set_ant_sz]
                exact FullHdr.CfgEq.trans (FullHdr.CfgEq.symm hcfg1)
                  (factorTryLitHdr_cfgEq h h.cur_vars h.arena_len h.arena_garbage wlen1 wu1
                    h.trail_end h.unassigned h.unflushed h.num_irred h.num_binary h.heap_len
                    h.q_first h.q_last h.inconsistent oom1 h.bva_cnt budget h.res_sz)
              rw [← hR1, ArrSet.congr_hdr hcfg1a] at hm1a
              have hm_z := arrSet_carve_sep facZeroArrs_sub factorAllArrs_nodup facZeroArrs_nodup
                (by simpa only [h1a, sep_assoc] using hm1a)
              clear hm1_sep hm1a hR1 R1
              generalize hRz : ArrSet h1a (factorAllArrs.filter fun x =>
                decide ¬x ∈ facZeroArrs) vs1 ⋆ R = Rz
              have hm_z' : ZeroMem hp h1a vs1.wsort vs1.tarjan_mark vs1.tarjan_reach Rz m1a := by
                rw [← hRz]; simpa only [ZeroMem, facZeroArrs, ArrSet, ArrSet.sepL, arrset_simp,
                  List.map, sep_emp, sep_assoc] using hm_z
              clear hm_z
              have hmx_eq : h1.max_vars = h.max_vars := by rw [hh1_eq]; rfl
              have hmv_lt : h.max_vars.toNat < 2 * dimacsBound := hmx_eq ▸ hb1.max_vars_lt
              unfold dimacsBound at hmv_lt
              have hmx2 := fac_bv64_shl1_toNat (x := h.max_vars) (by omega)
              apply wp_while_state1 (id : BitVec 64 → BitVec 64)
                (fun zi => 2 * h.max_vars.toNat - zi.toNat)
                (fun zi mx => zi.toNat ≤ 2 * h.max_vars.toNat ∧ ∃ ws tm tr,
                  ws.length = 2 * h.max_vars.toNat ∧ tm.length = 2 * h.max_vars.toNat ∧
                  tr.length = 2 * h.max_vars.toNat ∧ ZeroMem hp h1a ws tm tr Rz mx)
              · intro Jz hJz
                exact hJz 0#64 m1a ⟨Nat.zero_le _, vs1.wsort, vs1.tarjan_mark, vs1.tarjan_reach,
                  by rw [← hmx_eq]; exact hlen1_all .wsort (by decide),
                  by rw [← hmx_eq]; exact hlen1_all .tarjan_mark (by decide),
                  by rw [← hmx_eq]; exact hlen1_all .tarjan_reach (by decide), hm_z'⟩
              · rintro Jz zi mz ⟨hzi_le, ws_z, tm_z, tr_z, hwsz, htmz, htrz, hmz⟩ hrecz
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have : zi.toNat < 2 * h.max_vars.toNat := hc
                      change 2 * h.max_vars.toNat - (zi + 1#64).toNat < 2 * h.max_vars.toNat -
                        zi.toNat
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]; omega
                  · ftactic =>
                      have : zi.toNat < 2 * h.max_vars.toNat := hc
                      rename_i pk_ws _ hpk_ws _ _ pk_tm _ hpk_tm _ _ pk_tr _ hpk_tr hm_tr
                      change (zi + 1#64).toNat ≤ 2 * h.max_vars.toNat ∧ _
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                      exact ⟨by omega, pk_ws, pk_tm, pk_tr, by rw [hpk_ws]; simp [hwsz],
                        by rw [hpk_tm]; simp [htmz], by rw [hpk_tr]; simp [htrz],
                        by simpa only [ZeroMem, sep_assoc] using hm_tr⟩
                  · ftactic =>
                      clear hrecz; let vs_z := facSetZero vs1 ws_z tm_z tr_z
                      obtain ⟨_, hcfg_z, hh1a_mv, hh1a_cv, hh1a_lvl, hlen_z, hw_z, hmrk_z, hlm_z,
                          hm_b⟩ := fac_zero_exit_prep hh1_eq hcfg1 hlw.cur_level_zero hlen1_all hw1
                        hmrk1 hlm1 hwsz htmz htrz (by
                          rw [← hRz] at hmz; simpa only [ZeroMem, sep_assoc] using hmz)
                      clear hm_z' hmz hRz Rz
                      generalize hRb : ArrSet h1a (factorAllArrs.filter fun x =>
                        decide ¬x ∈ facMainArrs) vs_z ⋆ R = Rb
                      have hm_b' : MainMem hp h1a vs_z.values vs_z.flags vs_z.repr
                          vs_z.tarjan_mark vs_z.tarjan_reach Rb mz := by
                        rw [← hRb]; simpa only [MainMem, facMainArrs, ArrSet, ArrSet.sepL,
                          arrset_simp, List.map, sep_emp, sep_assoc] using hm_b
                      clear hm_b
                      have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hmx_eq ▸ hb1.cur_vars_le
                      have hv8_l : vs_z.values.length = 2 * h.max_vars.toNat :=
                        hh1a_mv ▸ hlen_z .values (by decide)
                      have hfl_l : vs_z.flags.length = h.max_vars.toNat :=
                        hh1a_mv ▸ hlen_z .flags (by decide)
                      have hrp_l : vs_z.repr.length = 2 * h.max_vars.toNat :=
                        hh1a_mv ▸ hlen_z .repr (by decide)
                      let BuildPost := fun (bnd : Nat) (hsz' : BitVec 32) (mx : Mem 64) =>
                        hsz'.toNat ≤ bnd ∧ ∃ tm tr, tm.length = 2 * h.max_vars.toNat ∧
                          tr.length = 2 * h.max_vars.toNat ∧
                          (∀ i < hsz'.toNat, (tm[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
                          MainMem hp h1a vs_z.values vs_z.flags vs_z.repr tm tr Rb mx
                      apply wp_while_state (α := BitVec 32 × BitVec 64)
                        (fun (hsz, v) => (hsz, v, ())) (fun (_, v) => h.cur_vars.toNat - v.toNat)
                        (fun (hsz, v) mx =>
                          v.toNat ≤ h.cur_vars.toNat ∧ BuildPost (2 * v.toNat) hsz mx)
                      · intro Jb hJb
                        exact hJb (0#32, 0#64) mz ⟨Nat.zero_le _, Nat.zero_le _, vs_z.tarjan_mark,
                          vs_z.tarjan_reach, hh1a_mv ▸ hlen_z .tarjan_mark (by decide),
                          hh1a_mv ▸ hlen_z .tarjan_reach (by decide),
                          fun _ hi => absurd hi (Nat.not_lt_zero _), hm_b'⟩
                      · rintro Jb ⟨hsz, vb⟩ mb ⟨hvb_le, hhsz_le, tm_b, tr_b, htmb, htrb, htm_lt,
                          hmb⟩ hrecb
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hvb_lt : vb.toNat < h.cur_vars.toNat := hc
                              have hvb1 : (vb + 1#64).toNat = vb.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              have push_step : ∀ {rs} {Q' : Post rs} {tm_c tr_c : List (BitVec 32)}
                                  {mc : Mem 64} (mask lit curHsz : BitVec 32) (J : Cont [i32]),
                                  tm_c.length = 2 * h.max_vars.toNat →
                                  tr_c.length = 2 * h.max_vars.toNat →
                                  lit.toNat < 2 * h.cur_vars.toNat →
                                  curHsz.toNat < 2 * h.cur_vars.toNat →
                                  (∀ i < curHsz.toNat,
                                    (tm_c[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) →
                                  MainMem hp h1a vs_z.values vs_z.flags vs_z.repr tm_c tr_c Rb mc →
                                  (∀ hsz' m', BuildPost (curHsz.toNat + 1) hsz' m' →
                                    J (hsz', ()) m') →
                                  wp Γ Q' X (sbvaPushLitExpr h.flags h.repr h.tarjan_mark
                                    h.tarjan_reach vb lit curHsz mask J) mc :=
                                fun mask lit curHsz J htm_c htr_c hlit hc_lt htm_c_lt hmc hJ =>
                                  sbva_build_push_lit_wp hUp (flPtr := h.flags) (rpPtr := h.repr)
                                    (tmPtr := h.tarjan_mark) (trPtr := h.tarjan_reach) (h_mem :=
                                      h1a)
                                    (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                    (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                    (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                    (by dsimp only [h1a]; rw [hh1_eq]; rfl)
                                    (hh1a_mv ▸ hmv_lt) (congrArg BitVec.toNat hh1a_cv.symm)
                                    (congrArg BitVec.toNat hh1a_mv.symm) hcv_le hvb_lt hfl_l hrp_l
                                    htm_c htr_c hlit hc_lt htm_c_lt hmc hJ
                              apply wp_join_state1 (fun x : BitVec 32 =>
                                x) (BuildPost (2 * vb.toNat + 2))
                              · rintro Js0 hsz' mb' ⟨hhsz', tm', tr', htm', htr', htm'_lt, hmb'⟩
                                rw [Blocks.get_here]; dsimp only
                                sym => fsteps_nogrp; · tactic =>
                                  exact hrecb (hsz', vb + 1#64) mb'
                                    (by change h.cur_vars.toNat - (vb + 1#64).toNat <
                                          h.cur_vars.toNat - vb.toNat; rw [hvb1]; omega)
                                    ⟨by rw [hvb1]; omega, by rw [hvb1]; omega,
                                      tm', tr', htm', htr', htm'_lt, hmb'⟩
                              · intro Js0 _; dsimp only; sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hpl_nat := fac_bv32_of_u64_shl1 (v := vb) (by omega)
                                      have hnl_nat := fac_bv32_shl1_or1 (v := vb) (by omega)
                                      apply wp_join_state1 (fun x : BitVec 32 =>
                                        x) (BuildPost (2 * vb.toNat + 1))
                                      · rintro Js1 hsz1 mb1 ⟨hhsz1_le, tm1, tr1, htm1, htr1,
                                          htm1_lt, hmb1⟩
                                        rw [Blocks.get_here]; dsimp only
                                        apply wp_join_state1 (fun x : BitVec 32 => x)
                                          (BuildPost (2 * vb.toNat + 2))
                                        · rintro Js2 hsz2 mb2 _; rw [Blocks.get_here]; dsimp only
                                          sym => fsteps_nogrp
                                        · intro Js2 hJs2; dsimp only
                                          exact push_step 64#32 _ hsz1 Js2 htm1 htr1
                                            (by change (BitVec.setWidth 32 (vb <<< 1#64) |||
                                              1#32).toNat < _
                                                rw [hnl_nat]; omega)
                                            (by omega) htm1_lt hmb1 (fun hsz2 m2 ⟨_, r2⟩ =>
                                              hJs2 hsz2 m2 ⟨by omega, r2⟩)
                                      · intro Js1 hJs1; dsimp only
                                        exact push_step 32#32 _ hsz Js1 htmb htrb
                                          (by change (BitVec.setWidth 32 (vb <<< 1#64)).toNat < _
                                              rw [hpl_nat]; omega)
                                          (by omega) htm_lt hmb (fun hsz1 m1 ⟨_, r1⟩ =>
                                            hJs1 hsz1 m1 ⟨by omega, r1⟩)
                                  · ftactic => exact ⟨by omega, tm_b, tr_b, htmb, htrb, htm_lt, hmb⟩
                                  · ftactic => exact ⟨by omega, tm_b, tr_b, htmb, htrb, htm_lt, hmb⟩
                          · tactic =>
                              clear hrecb; let vs_m := facSetMain vs_z vs_z.flags tm_b tr_b
                              have hm_b_all : (Eq (h1a.At hp) ⋆ ArrSet h1a factorAllArrs vs_m ⋆
                                R) mb := by
                                have h1 : (Eq (h1a.At hp) ⋆ ArrSet h1a facMainArrs vs_m ⋆
                                  Rb) mb := by
                                  simpa only [facMainArrs, MainMem, ArrSet, ArrSet.sepL,
                                    arrset_simp,
                                    List.map, sep_emp, sep_assoc, vs_m, FullHdr.At,
                                      facSetMain] using hmb
                                rw [← hRb] at h1
                                simpa only [sep_assoc] using arrSet_uncarve_sep facMainArrs_sub
                                  factorAllArrs_nodup facMainArrs_nodup (FullHdr.CfgEq.refl h1a)
                                  (fun a ha hna =>
                                    facSetMain_out a ha hna) (by simpa only [sep_assoc] using h1)
                              have h_is_all : h1a = factorAllHdr h h1a.cur_vars h1a.arena_len
                                  h1a.arena_garbage h1a.wlen h1a.wusable h1a.trail_end
                                    h1a.unassigned
                                  h1a.unflushed h1a.num_irred h1a.num_binary h1a.heap_len
                                    h1a.q_first
                                  h1a.q_last h1a.inconsistent h1a.oom h1a.bva_cnt h1a.q_cur_stamp
                                  h1a.q_search_idx h1a.q_search_stamp h1a.ant_sz h1a.res_sz := by
                                dsimp only [h1a]; rw [hh1_eq]
                                exact fac_h1a_allHdr h wlen1 wu1 oom1 budget
                              exact sbva_main_loop_wp hCap hExtGet hExtSet hFlush hDown hTry hUpd
                                rfl rfl rfl rfl rfl
                                ⟨F_cur, h1a, vs_m, hh1a_cv ▸ rfl,
                                  factorHdrBounds_set_ant_sz hb1 budget,
                                  facSetMain_arrLensOk hlen_z (by rw [hh1a_mv]; exact hfl_l)
                                    (by rw [hh1a_mv]; exact htmb) (by rw [hh1a_mv]; exact htrb),
                                  fac_witnessInv_arrs hw_z rfl rfl rfl rfl rfl rfl rfl rfl,
                                  hnod1, hmrk_z, hlm_z, hdm1, by rw [hh1a_cv]; exact Nat.le_refl _,
                                  by rw [h_is_all]; exact Nat.le_refl _, fun _ hr => hr,
                                  by rw [h_is_all]; exact Nat.le_refl _, rfl, hh1a_lvl, h_is_all,
                                  by dsimp only; rw [hh1a_cv]; omega, htm_lt, hm_b_all⟩
                                hQ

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
