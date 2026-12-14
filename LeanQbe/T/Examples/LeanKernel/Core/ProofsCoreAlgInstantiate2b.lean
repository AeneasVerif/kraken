/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate2
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Proofs: `Core/Instantiate.lean` Part 2b (`ProofsCoreAlgInstantiate2b.lean`)

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry` FrameCalc WP soundness proof for
`lk_expr_apply_beta` (`Core/Instantiate.lean:1252-1329`), with exact pure model
`lkExprApplyBetaPure` proven terminating unconditionally via denotational `let`-expansion weight
`lkExprBetaWeight`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate2b

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime LeanQbe.T.Examples.LeanKernel.Core
open LeanObj ProofsLeanObj ProofsLeanObjDecOom Expr Replace Instantiate Spec ProofsData ProofsExpr
open ProofsCoreAlgCommon ProofsCoreAlgInstantiate2
open scoped LeanQbe.T.FC

public section

/-! ## 1. Denotational `let`-Expansion Measure & Pure `lkExprApplyBetaPure` -/

/-- Prepend a single `bvar 0` valuation `k` onto an environment `ρ : Nat → Nat`. -/
@[expose] def lkEnvCons (k : Nat) (ρ : Nat → Nat) (i : Nat) : Nat :=
  if i = 0 then k else ρ (i - 1)

/-- Denotational weight of an `LkExpr` under `bvar` valuation `ρ`, strictly decreasing under
head `lam`-stripping, `mdata`-stripping, AND `let`-zeta expansion `body[0 := val]`. -/
@[expose] def lkExprEvalWeight (ρ : Nat → Nat) : LkExpr → Nat
  | .bvar i => ρ i
  | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => 1
  | .app f a => 1 + lkExprEvalWeight ρ f + lkExprEvalWeight ρ a
  | .lam _ t b _ => 1 + lkExprEvalWeight ρ t + lkExprEvalWeight (lkEnvCons 1 ρ) b
  | .forallE _ t b _ => 1 + lkExprEvalWeight ρ t + lkExprEvalWeight (lkEnvCons 1 ρ) b
  | .letE _ t v b _ =>
    let wv := lkExprEvalWeight ρ v
    1 + lkExprEvalWeight ρ t + wv + lkExprEvalWeight (lkEnvCons wv ρ) b
  | .mdata _ e => 1 + lkExprEvalWeight ρ e
  | .proj _ _ e => 1 + lkExprEvalWeight ρ e

/-- Unconditional termination measure for `lk_expr_apply_beta` (`lam`/`letE`/`mdata` head loop). -/
@[expose] def lkExprBetaWeight (e : LkExpr) : Nat := lkExprEvalWeight (fun _ => 1) e

end

private def envSplice (s d : Nat) (ρ : Nat → Nat) (i : Nat) : Nat :=
  if i < s then ρ i else ρ (i + d)

private def envIns (off k : Nat) (ρ : Nat → Nat) (i : Nat) : Nat :=
  if i < off then ρ i else if i = off then k else ρ (i - 1)

private theorem envSplice_zero (s : Nat) (ρ : Nat → Nat) : envSplice s 0 ρ = ρ := by
  funext i; unfold envSplice; split <;> simp

private theorem envCons_envSplice (k s d : Nat) (ρ : Nat → Nat) :
    lkEnvCons k (envSplice s d ρ) = envSplice (s + 1) d (lkEnvCons k ρ) := by
  funext i; cases i with
  | zero => simp [lkEnvCons, envSplice]
  | succ j =>
    simp only [lkEnvCons, envSplice, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h : j < s
    · simp [h, show j + 1 < s + 1 by omega]
    · simp [h, show ¬ (j + 1 < s + 1) by omega, show j + 1 + d - 1 = j + d by omega]

private theorem envSplice0_envCons (off k : Nat) (ρ : Nat → Nat) :
    envSplice 0 (off + 1) (lkEnvCons k ρ) = envSplice 0 off ρ := by
  funext i
  simp [envSplice, lkEnvCons, show i + (off + 1) - 1 = i + off by omega]

private theorem envCons_envIns (off w k : Nat) (ρ : Nat → Nat) :
    lkEnvCons w (envIns off k ρ) = envIns (off + 1) k (lkEnvCons w ρ) := by
  funext i; cases i with
  | zero => simp [lkEnvCons, envIns]
  | succ j =>
    simp only [lkEnvCons, envIns, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h1 : j < off
    · simp [h1, show j + 1 < off + 1 by omega]
    · by_cases h2 : j = off
      · subst h2; simp
      · simp [h1, h2, show ¬ (j + 1 < off + 1) by omega, show j ≠ 0 by omega]

private theorem lkExprEvalWeight_lift (e : LkExpr) (s d : Nat) (ρ : Nat → Nat) :
    lkExprEvalWeight ρ (e.liftLooseBVarsPure s d) = lkExprEvalWeight (envSplice s d ρ) e := by
  by_cases hd : d = 0
  · subst hd; rw [envSplice_zero]; unfold LkExpr.liftLooseBVarsPure; simp
  · induction e generalizing s ρ with
    | bvar i =>
      unfold LkExpr.liftLooseBVarsPure; simp only [hd, ↓reduceIte]
      by_cases hle : s ≤ i
      · simp [hle, lkExprEvalWeight, envSplice, show ¬ (i < s) by omega]
      · simp [hle, lkExprEvalWeight, envSplice, show i < s by omega]
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      unfold LkExpr.liftLooseBVarsPure; simp [hd, lkExprEvalWeight]
    | app f a ihf iha =>
      unfold LkExpr.liftLooseBVarsPure; simp only [hd, ↓reduceIte, lkExprEvalWeight]
      rw [ihf s ρ, iha s ρ]
    | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
      unfold LkExpr.liftLooseBVarsPure; simp only [hd, ↓reduceIte, lkExprEvalWeight]
      rw [iht s ρ, ihb (s + 1) (lkEnvCons 1 ρ), envCons_envSplice]
    | letE _ t v b _ iht ihv ihb =>
      unfold LkExpr.liftLooseBVarsPure; simp only [hd, ↓reduceIte, lkExprEvalWeight]
      rw [iht s ρ, ihv s ρ, ihb (s + 1) (lkEnvCons (lkExprEvalWeight (envSplice s d ρ) v) ρ),
        envCons_envSplice]
    | mdata _ e' ih | proj _ _ e' ih =>
      unfold LkExpr.liftLooseBVarsPure; simp only [hd, ↓reduceIte, lkExprEvalWeight, ih s ρ]

private theorem lkExprEvalWeight_inst1 (e v : LkExpr) (off : Nat) (ρ : Nat → Nat) :
    lkExprEvalWeight ρ (e.instantiatePure off [v] false) =
      lkExprEvalWeight (envIns off (lkExprEvalWeight (envSplice 0 off ρ) v) ρ) e := by
  induction e generalizing off ρ with
  | bvar i =>
    unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
    by_cases hlt : i < off
    · simp [hlt, lkExprEvalWeight, envIns]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : i = off
      · subst heq; simp only [Nat.sub_self, Nat.zero_lt_one, ↓reduceIte, List.getD_cons_zero]
        by_cases h0 : i = 0
        · subst h0; simp [lkExprEvalWeight, envIns, envSplice_zero]
        · simp [h0, lkExprEvalWeight, envIns, lkExprEvalWeight_lift]
      · have hgt : ¬ (i - off < 1) := by omega
        simp [hgt, lkExprEvalWeight, envIns, hlt, heq]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => rfl
  | app f a ihf iha =>
    unfold LkExpr.instantiatePure; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    simp only [lkExprEvalWeight, ihf off ρ, iha off ρ]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    unfold LkExpr.instantiatePure; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    simp only [lkExprEvalWeight, iht off ρ, ihb (off + 1) (lkEnvCons 1 ρ),
      envSplice0_envCons, envCons_envIns]
  | letE _ t u b _ iht ihu ihb =>
    unfold LkExpr.instantiatePure; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    simp only [lkExprEvalWeight, iht off ρ, ihu off ρ,
      ihb (off + 1) (lkEnvCons _ ρ), envSplice0_envCons, envCons_envIns]
  | mdata _ e' ih | proj _ _ e' ih =>
    unfold LkExpr.instantiatePure; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    simp only [lkExprEvalWeight, ih off ρ]

public section

theorem lkExprBetaWeight_lam_lt (nm : LkName) (ty b : LkExpr) (bi : LkBinderInfo) :
    lkExprBetaWeight b < lkExprBetaWeight (.lam nm ty b bi) := by
  unfold lkExprBetaWeight; conv => rhs; unfold lkExprEvalWeight
  rw [show lkEnvCons 1 (fun _ => 1) = (fun _ => 1) by funext i; unfold lkEnvCons; split <;> rfl]
  omega

theorem lkExprBetaWeight_mdata_lt (md : LkMData) (e : LkExpr) :
    lkExprBetaWeight e < lkExprBetaWeight (.mdata md e) := by
  unfold lkExprBetaWeight; conv => rhs; unfold lkExprEvalWeight
  omega

theorem lkExprBetaWeight_letE_lt (nm : LkName) (ty v b : LkExpr) (nd : Bool) :
    lkExprBetaWeight (b.instantiatePure 0 [v] false) < lkExprBetaWeight (.letE nm ty v b nd) := by
  unfold lkExprBetaWeight
  rw [lkExprEvalWeight_inst1, envSplice_zero]
  have heq : envIns 0 (lkExprEvalWeight (fun _ => 1) v) (fun _ => 1) =
      lkEnvCons (lkExprEvalWeight (fun _ => 1) v) (fun _ => 1) := by
    funext i; cases i <;> rfl
  rw [heq]; conv => rhs; unfold lkExprEvalWeight
  dsimp only; omega

/-- Pure reverse-argument application: applies `revArgs[rem-1]`, ..., `revArgs[0]` left-to-right
onto `fn` (matching `lk_expr_apply_beta`'s `while (k > 0)` loop and upstream `mk_rev_app`). -/
@[expose] def lkExprMkRevAppPure (fn : LkExpr) (revArgs : List LkExpr) : LkExpr :=
  revArgs.foldr (fun a acc => .app acc a) fn

/-- Pure recursive model of `lk_expr_apply_beta`'s head-stripping + instantiation + reverse-app
loop (`Core/Instantiate.lean:1252-1329`). -/
@[expose] def lkExprApplyBetaAux (revArgs : List LkExpr) (preserveData zeta : Bool)
    (e : LkExpr) (i : Nat) : LkExpr :=
  match e with
  | .lam _ _ b _ =>
    if i + 1 < revArgs.length then
      lkExprApplyBetaAux revArgs preserveData zeta b (i + 1)
    else
      b.instantiatePure 0 revArgs false
  | .letE _ _ val body _ =>
    if zeta && i < revArgs.length then
      lkExprApplyBetaAux revArgs preserveData zeta (body.instantiatePure 0 [val] false) i
    else
      let rem := revArgs.length - i
      let acc := if i > 0 then e.instantiatePure 0 (revArgs.drop rem) false else e
      lkExprMkRevAppPure acc (revArgs.take rem)
  | .mdata _ inner =>
    if !preserveData then
      lkExprApplyBetaAux revArgs preserveData zeta inner i
    else
      let rem := revArgs.length - i
      let acc := if i > 0 then e.instantiatePure 0 (revArgs.drop rem) false else e
      lkExprMkRevAppPure acc (revArgs.take rem)
  | _ =>
    let rem := revArgs.length - i
    let acc := if i > 0 then e.instantiatePure 0 (revArgs.drop rem) false else e
    lkExprMkRevAppPure acc (revArgs.take rem)
termination_by lkExprBetaWeight e
decreasing_by
  · exact lkExprBetaWeight_lam_lt _ _ _ _
  · exact lkExprBetaWeight_letE_lt _ _ _ _ _
  · exact lkExprBetaWeight_mdata_lt _ _

/-- Exact pure specification of `lk_expr_apply_beta(rt, e, n, rev_args, preserve_data, zeta)`. -/
@[expose] def lkExprApplyBetaPure (e : LkExpr) (revArgs : List LkExpr)
    (preserveData zeta : Bool) : LkExpr :=
  if revArgs.isEmpty then e
  else lkExprApplyBetaAux revArgs preserveData zeta e 0

/-- FrameCalc WP specification of `lk_expr_apply_beta`. -/
@[expose] def lkExprApplyBetaSpec : Spec [i64, i64, i64, i64, i32, i32] [i64] :=
  fun (rt, ep, n, revArgs, preserveData, zeta, ()) m Q _ =>
    ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (_ops : LkExprWorldOps W)
      (s0 : σ) (ext : AllocMap) (e : LkExpr) (argExprs : List LkExpr)
      (argPtrs : List (BitVec 64)) (F : Mem 64 → Prop),
      W.RealE s0 e ep ∧ e.BVarRangeBounded ∧
      LkExprListRealBvr W s0 argExprs argPtrs ∧ argExprs.length = n.toNat ∧
      (zeta ≠ 0#32 → ∀ s ex p, W.RealE s ex p → ex.BVarRangeBounded) ∧
      (W.Inv s0 ext ⋆ array64 revArgs argPtrs ⋆ F) m ∧
      ∀ (r : BitVec 64) (s' : σ) (m' : Mem 64),
        W.Step s0 s' → (W.Inv s' ext ⋆ array64 revArgs argPtrs ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧
          W.RealE s' (lkExprApplyBetaPure e argExprs (preserveData != 0#32) (zeta != 0#32)) r)) →
        Q (r, ()) m'

end

/-! ## 2. Pure Arithmetic, `array64`, & `lkExprApplyBetaAux` Helpers -/

private theorem jnz_t {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩
private theorem jnz_f {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩
private theorem jnz_p {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩
private theorem jnz_np {P A B : Prop} (hp : ¬P) (hb : B) : (P → A) ∧ (¬P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩

private theorem array64_split_k (p : BitVec 64) (xs : List (BitVec 64)) (k : Nat)
    (hk : k ≤ xs.length) :
    array64 p xs = (array64 p (xs.take k) ⋆ array64 (p + BitVec.ofNat 64 (8 * k)) (xs.drop k)) := by
  have h1 := array64_append p (xs.take k) (xs.drop k)
  rw [List.take_append_drop, List.length_take_of_le hk] at h1; exact h1

private theorem bv64_mul8_any (x : BitVec 64) : x * 8#64 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm]

private theorem lkExprMkRevAppPure_drop_step (fn : LkExpr) (xs : List LkExpr) (k : Nat)
    (hkPos : 0 < k) (hkLe : k ≤ xs.length) :
    lkExprMkRevAppPure fn (xs.drop (k - 1)) =
      .app (lkExprMkRevAppPure fn (xs.drop k)) (xs[k - 1]'(by omega)) := by
  have hdrop : xs.drop (k - 1) = xs[k - 1]'(by omega) :: xs.drop k := by
    rw [List.drop_eq_getElem_cons (by omega), show k - 1 + 1 = k by omega]
  rw [lkExprMkRevAppPure, hdrop, List.foldr_cons]; rfl

private theorem lkExprApplyBetaAux_break {revArgs : List LkExpr} {pd z : Bool} {e : LkExpr}
    {i : Nat}
    (hNotLam : ∀ nm ty b bi, e ≠ .lam nm ty b bi)
    (hNotLet : ∀ nm ty v b nd, z = true → i < revArgs.length → e ≠ .letE nm ty v b nd)
    (hNotMd : ∀ md inner, pd = false → e ≠ .mdata md inner) :
    lkExprApplyBetaAux revArgs pd z e i =
      let rem := revArgs.length - i
      let acc := if i > 0 then e.instantiatePure 0 (revArgs.drop rem) false else e
      lkExprMkRevAppPure acc (revArgs.take rem) := by
  unfold lkExprApplyBetaAux
  cases e with
  | lam nm ty b bi => exact absurd rfl (hNotLam nm ty b bi)
  | letE nm ty v b nd =>
    have hf : (z && decide (i < revArgs.length)) = false := by
      cases z with
      | false => rfl
      | true =>
        by_cases hlt : i < revArgs.length
        · exact absurd rfl (hNotLet nm ty v b nd rfl hlt)
        · simp [hlt]
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
  | mdata md inner =>
    have hf : (!pd) = false := by
      cases pd with
      | false => exact absurd rfl (hNotMd md inner rfl)
      | true => rfl
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

/-! ## 3. Small Factored WP Helpers (`optDec`, `optIncDec`) & `lk_expr_apply_beta_wp` -/

local fc_simp_set! wpU := [
  op1_eq_mk, op2_eq_mk, op3_eq_mk,
  wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq, wp_let_shl_eq, wp_let_lshr_eq,
  wp_let_cmp_eq, wp_let_zext_eq, wp_let_trunc_eq, wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge,
  vals_nil, vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there,
  evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq,
  evalBool_eq_beq, evalBool_ne_bne, evalBool_ult_eq, evalBool_ule_eq,
  lift1, lift2, liftCmp, shl_three, cast_eq,
  Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
  Bool.not_eq_true, beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true,
  BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff
]

private theorem wp_opt_dec {Γ : Env} {rt pool cur : BitVec 64} {curOwned : BitVec 32} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s : σ} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {body : Tup Val [] → Expr Val Cont [i64]}
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) (hcurV : W.ValidObj s cur) (hm : (W.Inv s ext ⋆ F) m)
    (hk : ∀ s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' → wp Γ Q X (body ()) m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons body .nil) fun Js =>
      .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
              args := (.var curOwned, .imm 0, ()) } fun pc =>
        .jnz (.var pc.fst)
          (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var cur, ())
            fun _ => .jump Js.fst ())
          (.jump Js.fst ())) m := by
  refine wp_join_state0 (α := σ) (fun sw mk => W.Step s sw ∧ (W.Inv sw ext ⋆ F) mk)
    (fun _ sw mk ⟨hst, hmk⟩ => hk sw mk hst hmk) fun J hJ => ?_
  fsimp [wpU]; by_cases h0 : curOwned = 0#32
  · exact ⟨fun h => absurd h0 h, fun _ => hJ s m ⟨W.step_refl _, hm⟩⟩
  · refine ⟨fun _ => ?_, fun h => absurd h h0⟩
    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
    exact W.dec_ok hcurV hm fun _ s' m' hst hm' => hJ s' m' ⟨hst, hm'⟩

private theorem wp_opt_inc_dec {Γ : Env} {rt pool cur ch : BitVec 64} {curOwned : BitVec 32}
    {σ : Type} {W : LkBaseWorld rt pool σ} {s : σ} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} {body : Tup Val [] → Expr Val Cont [i64]}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hchV : W.ValidObj s ch) (hcurV : W.ValidObj s cur) (hm : (W.Inv s ext ⋆ F) m)
    (hk : ∀ s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' → wp Γ Q X (body ()) m') :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons body .nil) fun Js =>
      .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
              args := (.var curOwned, .imm 0, ()) } fun pc =>
        .jnz (.var pc.fst)
          (.call "lk_inc" (as := [i64]) (bs := []) (.var ch, ()) fun _ =>
            .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var cur, ())
              fun _ => .jump Js.fst ())
          (.jump Js.fst ())) m := by
  refine wp_join_state0 (α := σ) (fun sw mk => W.Step s sw ∧ (W.Inv sw ext ⋆ F) mk)
    (fun _ sw mk ⟨hst, hmk⟩ => hk sw mk hst hmk) fun J hJ => ?_
  fsimp [wpU]; by_cases h0 : curOwned = 0#32
  · exact ⟨fun h => absurd h0 h, fun _ => hJ s m ⟨W.step_refl _, hm⟩⟩
  · refine ⟨fun _ => ?_, fun h => absurd h h0⟩
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine W.inc_ok hchV hm fun s1 m1 hst1 hm1 => ?_
    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
    exact W.dec_ok (W.valid_mono hst1 hcurV) hm1 fun _ s2 m2 hst2 hm2 =>
      hJ s2 m2 ⟨W.step_trans hst1 hst2, hm2⟩

private structure BetaSt (σ : Type) where
  mk :: (cur : BitVec 64) (curOwned : BitVec 32) (i : BitVec 64) (stW : σ) (curE : LkExpr)

private def BetaSt.proj {σ : Type} (st : BetaSt σ) : Tup Val [i64, i32, i64] :=
  (st.cur, st.curOwned, st.i, ())

public section

theorem lk_expr_apply_beta_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec)
    (hInst : Γ.Has "lk_expr_instantiate" lkExprInstantiateSpec)
    (hInst1 : Γ.Has "lk_expr_instantiate1" lkExprInstantiate1Spec) :
    ∀ xs m Q X, lkExprApplyBetaSpec xs m Q X →
      Func.wp Γ lk_expr_apply_beta.body xs m Q X := by
  dsimp [lk_expr_apply_beta]
  rintro ⟨rt, e0p, n, revArgs, pd, zeta, ⟨⟩⟩ m0 Q X
    ⟨pool, σ, W, ops, s0, ext0, e0, argExprs, argPtrs, F, he0, hb0, hargsR, hnLen, hBvrZ, hm0, hQ0⟩
  unfold Func.wp lk_expr_apply_beta_body
  let Fa := array64 revArgs argPtrs ⋆ F
  have hlenPtr : argPtrs.length = argExprs.length := (lkExprListRealBvr_length hargsR).symm
  have hQ0' : ∀ (r : BitVec 64) (s' : σ) (m' : Mem 64), W.Step s0 s' → (W.Inv s' ext0 ⋆ Fa) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧
        W.RealE s' (lkExprApplyBetaPure e0 argExprs (pd != 0#32) (zeta != 0#32)) r)) →
      Q (r, ()) m' := fun r s' m' hst hm' hr =>
    hQ0 r s' m' hst (by dsimp only [Fa] at hm'; fperm hm') hr
  fsimp [wpU]; by_cases hn0 : n = 0#64
  · refine jnz_p hn0 ?_
    have hnil : argExprs = [] := List.eq_nil_of_length_eq_zero (by rw [hnLen, hn0]; rfl)
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine W.inc_ok (W.valid_of_realE he0) (F := Fa) (by dsimp only [Fa]; fperm hm0)
      fun s1 m1 hst1 hm1 => hQ0' e0p s1 m1 hst1 hm1 ?_
    by_cases h0 : e0p = 0#64; exact Or.inl h0
    refine Or.inr ⟨h0, ?_⟩
    rw [hnil, show lkExprApplyBetaPure e0 [] (pd != 0#32) (zeta != 0#32) = e0 from rfl]
    exact W.realE_mono hst1 he0
  · refine jnz_np hn0 ?_
    have hnPos : 0 < n.toNat := Nat.pos_of_ne_zero fun h => hn0 (BitVec.eq_of_toNat_eq h)
    have hargNe : argExprs ≠ [] := fun h => by subst h; simp at hnLen; omega
    have hpureEq : lkExprApplyBetaPure e0 argExprs (pd != 0#32) (zeta != 0#32) =
        lkExprApplyBetaAux argExprs (pd != 0#32) (zeta != 0#32) e0 0 := by
      unfold lkExprApplyBetaPure
      cases argExprs with | nil => exact absurd rfl hargNe | cons _ _ => rfl
    let target := lkExprApplyBetaAux argExprs (pd != 0#32) (zeta != 0#32) e0 0
    have hQ0T : ∀ (r : BitVec 64) (s' : σ) (m' : Mem 64), W.Step s0 s' → (W.Inv s' ext0 ⋆ Fa) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' target r)) → Q (r, ()) m' := fun r s' m' hst hm' hr =>
      hQ0' r s' m' hst hm' (by rw [hpureEq]; exact hr)
    let LoopInv : BetaSt σ → Prop := fun st =>
      W.Step s0 st.stW ∧ st.i.toNat < n.toNat ∧ W.RealE st.stW st.curE st.cur ∧
      st.curE.BVarRangeBounded ∧
      lkExprApplyBetaAux argExprs (pd != 0#32) (zeta != 0#32) st.curE st.i.toNat = target
    let BrkInv : BetaSt σ → Prop := fun st =>
      LoopInv st ∧
      (∀ nm ty b bi, st.curE ≠ .lam nm ty b bi) ∧
      (∀ nm ty v b nd, (zeta != 0#32) = true → st.i.toNat < argExprs.length →
        st.curE ≠ .letE nm ty v b nd) ∧
      (∀ md inner, (pd != 0#32) = false → st.curE ≠ .mdata md inner)
    let LoopMem : BetaSt σ → Mem 64 → Prop := fun st => W.Inv st.stW ext0 ⋆ Fa
    refine wp_while_record_break (brkTs := [i64, i32, i64]) (lpTs := [i64, i32, i64])
      (β := BetaSt σ) (α := BetaSt σ) BetaSt.proj BrkInv LoopMem
      BetaSt.proj (fun st => lkExprBetaWeight st.curE) LoopInv LoopMem emp ?_ ?_ ?_
    · rintro _B ⟨cur, curOwned, i, sw, curE⟩ mB ⟨⟨hstB, hiLt, hcurR, hcurB, hauxEq⟩,
        hNoLam, hNoLet, hNoMd⟩ hmB
      rw [sep_emp] at hmB; dsimp only [Blocks.get, BetaSt.proj, LoopMem] at *
      fsimp [wpU]
      have hremN : (n - i).toNat = argExprs.length - i.toNat := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hnLen]
      have hremPos : 0 < (n - i).toNat := by omega
      have htargetEq : target =
          lkExprMkRevAppPure
            (if i.toNat > 0 then curE.instantiatePure 0 (argExprs.drop (n - i).toNat) false
             else curE)
            (argExprs.take (n - i).toNat) := by
        rw [← hauxEq, lkExprApplyBetaAux_break hNoLam hNoLet hNoMd, hremN]
      let acc0E := if i.toNat > 0 then curE.instantiatePure 0 (argExprs.drop (n - i).toNat) false
                   else curE
      refine wp_join_state1 (t := i64) (α := BitVec 64 × σ) Prod.fst
        (fun a m1 => W.Step s0 a.2 ∧ W.RealE a.2 acc0E a.1 ∧ (W.Inv a.2 ext0 ⋆ Fa) m1) ?_ ?_
      · rintro _Jacc ⟨acc0, s1⟩ m1 ⟨hst1, hacc0R, hm1⟩; dsimp only [Blocks.get]
        refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × σ)
          (fun a => (a.1, a.2.1, ())) (fun a => a.2.1.toNat)
          (fun a => let (acc, k, sk) := a
            W.Step s0 sk ∧ k.toNat ≤ (n - i).toNat ∧ (k = 0#64 → acc ≠ 0#64) ∧
            W.RealE sk (lkExprMkRevAppPure acc0E ((argExprs.take (n - i).toNat).drop k.toNat)) acc)
          (fun a => W.Inv a.2.2 ext0 ⋆ Fa) emp
          (fun _L2 hL2 => hL2 (acc0, n - i, s1) m1
            ⟨hst1, Nat.le_refl _, fun h0 => by
                have := congrArg BitVec.toNat h0; change (n - i).toNat = 0 at this; omega,
              by rw [List.drop_eq_nil_of_le
                   (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _)]
                 exact hacc0R⟩ (by rw [sep_emp]; exact hm1))
          fun _L2 ⟨acc, k, sk⟩ mk ⟨hstk, hkLe, hk0Ne, haccR⟩ hmk ih2 => ?_
        rw [sep_emp] at hmk; dsimp only [Blocks.get] at hmk ⊢; fsimp [wpU]
        by_cases hk0 : (0#64 : BitVec 64).ult k = true
        · refine jnz_t hk0 ?_
          have hkPos : 0 < k.toNat := by unfold BitVec.ult at hk0; simp at hk0; omega
          have hkm1 : (k - 1#64).toNat = k.toNat - 1 := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
              show (1#64 : BitVec 64).toNat = 1 from rfl]
          have hkm1Lt : (k - 1#64).toNat < argExprs.length := by omega
          have hld : loadVal mk i64 (revArgs + (k - 1#64) * (8 : BitVec 64)) =
              some (argPtrs[(k - 1#64).toNat]'(by omega)) := by
            rw [show (8 : BitVec 64) = 8#64 from rfl, bv64_mul8_any]
            exact loadVal_array64 (R := W.Inv sk ext0 ⋆ F) (by omega)
              (by dsimp only [Fa] at hmk; fperm hmk)
          obtain ⟨haR, _⟩ := lkExprListRealBvr_getElem (lkExprListRealBvr_mono hstk hargsR)
            hkm1Lt (by omega)
          refine ⟨_, hld, ?_⟩
          apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
          refine W.inc_ok (W.valid_of_realE haR) hmk fun s2 m2 hst12 hm2 => ?_
          apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
          refine ops.mk_app_ok (W.realE_mono hst12 haccR) (W.realE_mono hst12 haR) hm2
            fun acc' s3 m3 hst23 hm3 hres => ?_
          fsimp [wpU]; by_cases hacc0' : acc' = 0#64
          · exact jnz_p hacc0' (hQ0T 0#64 s3 m3 (W.step_trans (W.step_trans hstk hst12) hst23)
              hm3 (Or.inl rfl))
          · refine jnz_np hacc0' ?_
            have hstep' := lkExprMkRevAppPure_drop_step acc0E (argExprs.take (n - i).toNat)
              k.toNat hkPos (by rw [List.length_take_of_le (by omega)]; exact hkLe)
            have hgetTake : (argExprs.take (n - i).toNat)[k.toNat - 1]'(by
                rw [List.length_take_of_le (by omega)]; omega) = argExprs[(k - 1#64).toNat] := by
              rw [List.getElem_take]; congr 1; exact hkm1.symm
            rw [hgetTake, ← hkm1] at hstep'
            have hacc'R : W.RealE s3
                (lkExprMkRevAppPure acc0E ((argExprs.take (n - i).toNat).drop (k - 1#64).toNat))
                acc' := by
              rcases hres with h0 | ⟨_, hr⟩; exact absurd h0 hacc0'; rw [hstep']; exact hr
            exact ih2 (acc', k - 1#64, s3) m3 (by dsimp only; omega)
              ⟨W.step_trans (W.step_trans hstk hst12) hst23, by omega, fun _ => hacc0', hacc'R⟩
              (by rw [sep_emp]; exact hm3)
        · have hkZ : k = 0#64 := BitVec.eq_of_toNat_eq (by
            have hf := Bool.eq_false_iff.mpr hk0; unfold BitVec.ult at hf
            rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hf ⊢; simp at hf; omega)
          refine jnz_f (Bool.eq_false_iff.mpr hk0)
            (hQ0T acc sk mk hstk hmk (Or.inr ⟨hk0Ne hkZ, ?_⟩))
          rw [hkZ, show (0#64 : BitVec 64).toNat = 0 from rfl, List.drop_zero] at haccR
          rwa [htargetEq]
      · intro Jacc hJacc; fsimp [wpU]; by_cases hi0 : (0#64 : BitVec 64).ult i = true
        · refine jnz_t hi0 ?_
          have hiPos : 0 < i.toNat := by
            unfold BitVec.ult at hi0
            rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hi0; simpa using hi0
          have hsp := array64_split_k revArgs argPtrs (n - i).toNat (by omega)
          apply wp_call_of_spec; apply hInst
          dsimp only [vals, Arg.val, lkExprInstantiateSpec, LkInstArrSpec]
          refine ⟨pool, σ, W, ops, sw, ext0, curE, argExprs.drop (n - i).toNat,
            argPtrs.drop (n - i).toNat, array64 revArgs (argPtrs.take (n - i).toNat) ⋆ F,
            hcurR, hcurB, lkExprListRealBvr_drop _ (lkExprListRealBvr_mono hstB hargsR),
            by rw [List.length_drop]; omega,
            by dsimp only [Fa] at hmB; rw [hsp] at hmB; fperm hmB,
            fun acc s1 m1 hst1 hm1 hres => ?_⟩
          have hm1' : (W.Inv s1 ext0 ⋆ Fa) m1 := by
            dsimp only [Fa]; rw [hsp]; fperm hm1
          refine wp_opt_dec hDec (W.valid_of_realE (W.realE_mono hst1 hcurR)) hm1'
            fun s2 m2 hst2 hm2 => ?_; fsimp [wpU]
          by_cases hacc0 : acc = 0#64
          · exact jnz_p hacc0 (hQ0T 0#64 s2 m2 (W.step_trans (W.step_trans hstB hst1) hst2)
              hm2 (Or.inl rfl))
          · refine jnz_np hacc0 ?_
            have haccR : W.RealE s2 acc0E acc := by
              rcases hres with h0 | ⟨_, hr⟩; exact absurd h0 hacc0
              dsimp only [acc0E]; rw [ite_eq_left hiPos]; exact W.realE_mono hst2 hr
            exact hJacc (acc, s2) m2 ⟨W.step_trans (W.step_trans hstB hst1) hst2, haccR, hm2⟩
        · have hiZ : i.toNat = 0 := by
            have hf := Bool.eq_false_iff.mpr hi0; unfold BitVec.ult at hf; simp at hf; omega
          refine jnz_f (Bool.eq_false_iff.mpr hi0) ?_
          refine wp_join_state0 (α := σ) (fun sw1 m1 => W.Step s0 sw1 ∧ W.RealE sw1 acc0E cur ∧
            (W.Inv sw1 ext0 ⋆ Fa) m1) (fun _ sw1 m1 ⟨hst1, hr1, hm1⟩ =>
              hJacc (cur, sw1) m1 ⟨hst1, hr1, hm1⟩) fun Jinc2 hJinc2 => ?_
          have hcurAcc : W.RealE sw acc0E cur := by
            dsimp only [acc0E]; rw [ite_eq_right (by omega)]; exact hcurR
          fsimp [wpU]; by_cases hco : curOwned = 0#32
          · refine jnz_p hco ?_; apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
            exact W.inc_ok (W.valid_of_realE hcurR) hmB fun s1 m1 hst1 hm1 =>
              hJinc2 s1 m1 ⟨W.step_trans hstB hst1, W.realE_mono hst1 hcurAcc, hm1⟩
          · exact jnz_np hco (hJinc2 sw mB ⟨hstB, hcurAcc, hmB⟩)
    · rintro B _L ⟨cur, curOwned, i, sw, curE⟩ mL hB ih ⟨hstL, hiLt, hcurR, hcurB, hauxEq⟩ hmL
      rw [sep_emp] at hmL; dsimp only [Blocks.get, BetaSt.proj, LoopMem] at *
      fsimp [wpU]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine ops.expr_tag_ok hcurR hmL ?_; fsimp [wpU]
      cases he : curE with
      | lam nm ty b bi =>
        rw [he] at hcurR hcurB hauxEq; dsimp only [lkExprTag]
        refine jnz_p rfl ?_; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ops.expr_lam_body_ok hcurR hmL fun bp hbR => ?_; fsimp [wpU]
        have hi1N : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := n.isLt; omega)]
        by_cases hlt1 : (i + (1 : BitVec 64)).ult n = true
        · refine jnz_t hlt1 ?_
          have hlt1N : i.toNat + 1 < argExprs.length := by
            unfold BitVec.ult at hlt1; rw [hi1N, ← hnLen] at hlt1; simpa using hlt1
          refine wp_opt_inc_dec hInc hDec (W.valid_of_realE hbR) (W.valid_of_realE hcurR) hmL
            fun s1 m1 hst1 hm1 => ?_; fsimp [wpU]
          have haux' : lkExprApplyBetaAux argExprs (pd != 0#32) (zeta != 0#32) b
              (i + (1 : BitVec 64)).toNat = target := by
            rw [← hauxEq]; conv => rhs; unfold lkExprApplyBetaAux
            rw [ite_eq_left hlt1N, hi1N]
          exact ih ⟨bp, curOwned, i + (1 : BitVec 64), s1, b⟩ m1
            (he ▸ lkExprBetaWeight_lam_lt nm ty b bi)
            ⟨W.step_trans hstL hst1, by rw [hi1N]; omega, W.realE_mono hst1 hbR, hcurB.2, haux'⟩
            (by rw [sep_emp]; exact hm1)
        · have hge1N : ¬ (i.toNat + 1 < argExprs.length) := by
            have hf := Bool.eq_false_iff.mpr hlt1
            unfold BitVec.ult at hf; rw [hi1N, ← hnLen] at hf; simpa using hf
          refine jnz_f (Bool.eq_false_iff.mpr hlt1) ?_
          apply wp_call_of_spec; apply hInst
          dsimp only [vals, Arg.val, lkExprInstantiateSpec, LkInstArrSpec]
          refine ⟨pool, σ, W, ops, sw, ext0, b, argExprs, argPtrs, F, hbR, hcurB.2,
            lkExprListRealBvr_mono hstL hargsR, hnLen, by dsimp only [Fa] at hmL; fperm hmL,
            fun out s1 m1 hst1 hm1 hres => ?_⟩
          refine wp_opt_dec hDec (W.valid_of_realE (W.realE_mono hst1 hcurR)) (F := Fa)
            (by dsimp only [Fa]; fperm hm1) fun s2 m2 hst2 hm2 => ?_
          refine hQ0T out s2 m2 (W.step_trans (W.step_trans hstL hst1) hst2) hm2 ?_
          rcases hres with rfl | ⟨ho0, hoR⟩; exact Or.inl rfl
          refine Or.inr ⟨ho0, ?_⟩
          have htEq : target = b.instantiatePure 0 argExprs false := by
            rw [← hauxEq]; unfold lkExprApplyBetaAux; rw [ite_eq_right hge1N]
          rw [htEq]; exact W.realE_mono hst2 hoR
      | letE nm ty val b nd =>
        rw [he] at hcurR hcurB hauxEq; dsimp only [lkExprTag]
        refine jnz_np (by decide) ?_
        refine wp_join_state0 (α := Unit) (fun _ ml => mL = ml ∧ (zeta != 0#32) = false)
          (fun _ _ _ ⟨hEq, hzF⟩ => by
            subst hEq; fsimp [wpU]; refine jnz_np (by decide) ?_
            exact hB ⟨cur, curOwned, i, sw, .letE nm ty val b nd⟩ mL
              ⟨⟨hstL, hiLt, hcurR, hcurB, hauxEq⟩, (fun _ _ _ _ h => by cases h),
                (fun _ _ _ _ _ hzT _ _ => by rw [hzF] at hzT; cases hzT),
                (fun _ _ _ h => by cases h)⟩
              (by rw [sep_emp]; exact hmL))
          fun Jm hJm => ?_
        fsimp [wpU]; refine jnz_p rfl ?_; by_cases hz0 : zeta = 0#32
        · exact ⟨fun h => absurd hz0 h, fun _ => hJm () mL ⟨rfl, by rw [hz0]; rfl⟩⟩
        · have hzT : (zeta != 0#32) = true := bne_iff_ne.mpr hz0
          refine ⟨fun _ => ?_, fun h => absurd h hz0⟩
          have hilt : i.ult n = true := decide_eq_true hiLt
          refine jnz_t hilt ?_
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ops.expr_let_body_ok hcurR hmL fun bp hbR => ?_
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ops.expr_let_val_ok hcurR hmL fun vp hvR => ?_
          apply wp_call_of_spec; apply hInst1; dsimp only [vals, Arg.val, lkExprInstantiate1Spec]
          refine ⟨pool, σ, W, ops, sw, ext0, b, val, Fa, hbR, hcurB.2.2, hvR, hcurB.2.1, hmL,
            fun next s1 m1 hst1 hm1 hres => ?_⟩
          refine wp_opt_dec hDec (W.valid_of_realE (W.realE_mono hst1 hcurR)) hm1
            fun s2 m2 hst2 hm2 => ?_; fsimp [wpU]
          by_cases hnx0 : next = 0#64
          · exact jnz_p hnx0 (hQ0T 0#64 s2 m2 (W.step_trans (W.step_trans hstL hst1) hst2)
              hm2 (Or.inl rfl))
          · refine jnz_np hnx0 ?_
            have hnxR : W.RealE s2 (b.instantiatePure 0 [val] false) next := by
              rcases hres with h0 | ⟨_, hr⟩; exact absurd h0 hnx0; exact W.realE_mono hst2 hr
            have haux' : lkExprApplyBetaAux argExprs (pd != 0#32) (zeta != 0#32)
                (b.instantiatePure 0 [val] false) i.toNat = target := by
              rw [← hauxEq]; conv => rhs; unfold lkExprApplyBetaAux
              simp only [hzT, show i.toNat < argExprs.length by omega, decide_true, Bool.and_self,
                ↓reduceIte]
            exact ih ⟨next, 1#32, i, s2, b.instantiatePure 0 [val] false⟩ m2
              (he ▸ lkExprBetaWeight_letE_lt nm ty val b nd)
              ⟨W.step_trans (W.step_trans hstL hst1) hst2, hiLt, hnxR, hBvrZ hz0 s2 _ next hnxR,
                haux'⟩ (by rw [sep_emp]; exact hm2)
      | mdata md inner =>
        rw [he] at hcurR hcurB hauxEq; dsimp only [lkExprTag]
        refine jnz_np (by decide) ?_
        refine wp_join_state0 (α := Unit) (fun _ ml => mL = ml) (fun _ _ _ hEq => by
          subst hEq; fsimp [wpU]; refine jnz_p rfl ?_; by_cases hpd0 : pd = 0#32
          · refine jnz_p hpd0 ?_; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ops.expr_mdata_expr_ok hcurR hmL fun inp hinR => ?_
            refine wp_opt_inc_dec hInc hDec (W.valid_of_realE hinR) (W.valid_of_realE hcurR) hmL
              fun s1 m1 hst1 hm1 => ?_
            have haux' : lkExprApplyBetaAux argExprs (pd != 0#32) (zeta != 0#32) inner i.toNat =
                target := by
              rw [← hauxEq]; conv => rhs; unfold lkExprApplyBetaAux
              simp [hpd0]
            exact ih ⟨inp, curOwned, i, s1, inner⟩ m1 (he ▸ lkExprBetaWeight_mdata_lt md inner)
              ⟨W.step_trans hstL hst1, hiLt, W.realE_mono hst1 hinR, hcurB, haux'⟩
              (by rw [sep_emp]; exact hm1)
          · refine jnz_np hpd0 (hB ⟨cur, curOwned, i, sw, .mdata md inner⟩ mL
              ⟨⟨hstL, hiLt, hcurR, hcurB, hauxEq⟩, (fun _ _ _ _ h => by cases h),
                (fun _ _ _ _ _ _ _ h => by cases h),
                (fun _ _ hpdF _ => by rw [bne_iff_ne.mpr hpd0] at hpdF; cases hpdF)⟩
              (by rw [sep_emp]; exact hmL)))
          fun Jm hJm => by fsimp [wpU]; exact jnz_np (by decide) (hJm () mL rfl)
      | _ =>
        rw [he] at hcurR hcurB hauxEq; dsimp only [lkExprTag]
        refine jnz_np (by decide) ?_
        refine wp_join_state0 (α := Unit) (fun _ ml => mL = ml) (fun _ _ _ hEq => by
          subst hEq; fsimp [wpU]; refine jnz_np (by decide) ?_
          exact hB ⟨cur, curOwned, i, sw, curE⟩ mL
            ⟨⟨hstL, hiLt, he ▸ hcurR, he ▸ hcurB, he ▸ hauxEq⟩,
              (fun _ _ _ _ h => by rw [he] at h; cases h),
              (fun _ _ _ _ _ _ _ h => by rw [he] at h; cases h),
              (fun _ _ _ h => by rw [he] at h; cases h)⟩
            (by rw [sep_emp]; exact hmL))
          fun Jm hJm => by fsimp [wpU]; exact jnz_np (by decide) (hJm () mL rfl)
    · intro _ _ _ hL
      exact hL ⟨e0p, 0#32, 0#64, s0, e0⟩ m0 ⟨W.step_refl _, hnPos, he0, hb0, rfl⟩
        (by rw [sep_emp]; dsimp only [LoopMem, Fa]; fperm hm0)

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate2b
