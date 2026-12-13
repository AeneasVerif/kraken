/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Groundness, βδιζ `WHNF`, & Cache FrameCalc WP Proofs (`Env/ProofsWhnf.lean`)

Zero-`sorry`, `Γ`-parametric, `XPost := False`, `<= std3` soundness proofs for `LK-2c`:
1. **`NON_GROUND_MASK == 0` Groundness Invariants**:
   - `lkDataIsGround_iff`, `lkExpr_data_isGround_iff` (linking cached `Expr.Data` bitmask
     `0xFFFFFF0000000000` to pure structural `lkExprIsGround` via `Core.ProofsData`).
   - `lkExpr_isGround_fixed_points`: ground expressions are invariant under `lift`, `lower`,
     `instantiate`, `abstract`, and `instantiateLParams` (justifying context-free WHNF caching!).
2. **Pure βδιζ `LkWhnfRel`, `lkWhnfPure`, `LkDefEqRel`, & Table Invariants**:
   - `lkWhnfRel_trans`, `lkWhnfPure_sound`, `lkDefEqRel_of_whnf`, `lkDefEqRel_proofIrrel_thm`.
   - `lkWhnfProbeLookup_sound`, `whnfCacheInv_{empty,set_ground,mono}`,
     `lkEnvTableInv_{empty,find_sound,mono}`.
3. **FrameCalc WP Proofs (`10` functions)**:
   - `lk_hash_u64_wp`, `lk_pset_init_wp`, `lk_expr_is_ground_wp`, `lk_is_prop_sort_wp`,
     `lk_cinfo_can_unfold_wp`, `lk_whnf_cache_init_wp`, `lk_whnf_cache_lookup_wp`,
     `lk_whnf_ctx_init_wp`, `lk_whnf_ctx_set_fuel_wp`, `lk_whnf_ctx_last_err_wp`.
4. **End-to-End Two-Zone Corollary** (`lk_whnf_cache_lookup_twoZone_sound`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open scoped LeanQbe.T.FC

public section

/-! ## 1. `NON_GROUND_MASK == 0` Groundness & Context-Invariance Theorems -/

private theorem bv64_nonGroundMask_bit (i : Nat) (hi : i < 64) :
    lkNonGroundMask.getLsbD i = decide (40 ≤ i) := by
  have h : ∀ k : Fin 64, lkNonGroundMask.getLsbD k.val = decide (40 ≤ k.val) := by decide
  exact h ⟨i, hi⟩

private theorem bv64_bit_eq_getLsbD (d : BitVec 64) (k : Nat) :
    (((d >>> k) &&& 1#64) == 1#64) = d.getLsbD k := by
  have heq : (d >>> k) &&& 1#64 = if d.getLsbD k then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    cases j with
    | zero => cases hx : d.getLsbD k <;> simp [hx]
    | succ m =>
      have h0 : (1#64 : BitVec 64).getLsbD (m + 1) = false :=
        (by decide : ∀ t : Fin 63, (1#64 : BitVec 64).getLsbD (t.val + 1) = false) ⟨m, by omega⟩
      cases d.getLsbD k <;> simp [BitVec.getLsbD_and, h0]
  rw [heq]; cases d.getLsbD k <;> rfl

theorem lkDataIsGround_iff (d : BitVec 64) :
    lkDataIsGround d = true ↔
      lkDataHasFVar d = false ∧ lkDataHasExprMVar d = false ∧
      lkDataHasLevelMVar d = false ∧ lkDataHasLevelParam d = false ∧
      lkDataLooseBVarRange d = 0 := by
  unfold lkDataIsGround lkDataHasFVar lkDataHasExprMVar lkDataHasLevelMVar lkDataHasLevelParam
    lkDataLooseBVarRange
  rw [beq_iff_eq, bv64_bit_eq_getLsbD d 40, bv64_bit_eq_getLsbD d 41,
    bv64_bit_eq_getLsbD d 42, bv64_bit_eq_getLsbD d 43]
  constructor
  · intro hz
    have hge : ∀ i, 40 ≤ i → i < 64 → d.getLsbD i = false := fun i h40 h64 => by
      have h := congrArg (fun x : BitVec 64 => x.getLsbD i) hz
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, bv64_nonGroundMask_bit i h64,
        decide_eq_true h40, Bool.and_true] at h
      exact h
    refine ⟨hge 40 (by omega) (by omega), hge 41 (by omega) (by omega),
      hge 42 (by omega) (by omega), hge 43 (by omega) (by omega), ?_⟩
    have hs0 : d >>> (44 : Nat) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
      by_cases hlt : 44 + j < 64
      · exact hge (44 + j) (by omega) hlt
      · exact BitVec.getLsbD_of_ge d (44 + j) (by omega)
    exact congrArg BitVec.toNat hs0
  · rintro ⟨h40, h41, h42, h43, hbvr⟩
    have hs0 : d >>> (44 : Nat) = 0#64 := BitVec.eq_of_toNat_eq hbvr
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, bv64_nonGroundMask_bit i hi]
    by_cases hlt40 : i < 40
    · simp [show ¬ (40 ≤ i) by omega]
    · simp only [show 40 ≤ i by omega, decide_true, Bool.and_true]
      by_cases h44 : i < 44
      · have hcases : i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> assumption
      · have hsh := congrArg (fun x : BitVec 64 => x.getLsbD (i - 44)) hs0
        rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero,
          show 44 + (i - 44) = i by omega] at hsh
        exact hsh

theorem lkExpr_data_isGround_iff (e : LkExpr) (hb : e.BVarRangeBounded) :
    lkDataIsGround e.data = true ↔ lkExprIsGround e = true := by
  have inv := lkExpr_data_invariant e hb
  rw [lkDataIsGround_iff, inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1]
  unfold lkExprIsGround
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

/-- **Context-Invariance Theorem (`<= std3`):** Every ground expression (`lkExprIsGround e = true`,
equivalently `NON_GROUND_MASK == 0`) is a simultaneous fixed point of `lift`, `lower`,
`instantiate`, `abstract`, and `instantiateLParams`! -/
theorem lkExpr_isGround_fixed_points (e : LkExpr) (hg : lkExprIsGround e = true) :
    (∀ s d, e.liftLooseBVarsPure s d = e) ∧
    (∀ s d, e.lowerLooseBVarsPure s d = e) ∧
    (∀ off subst rev, e.instantiatePure off subst rev = e) ∧
    (∀ off subst, e.abstractPure off subst = e) ∧
    (∀ ps vs, e.instantiateLParamsPure ps vs = e) := by
  unfold lkExprIsGround at hg
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨hfv, hem⟩, hlm⟩, hlp⟩, hbvr⟩ := hg
  refine ⟨fun s d => liftLooseBVarsPure_shortCircuit e s d (Or.inl (by omega)),
    fun s d => lowerLooseBVarsPure_shortCircuit e s d (Or.inl (by omega)),
    fun off subst rev => instantiatePure_shortCircuit e off subst rev (Or.inl (by omega)),
    fun off subst => abstractPure_shortCircuit e off subst (Or.inl ⟨hfv, hem⟩),
    fun ps vs => instantiateLParamsPure_shortCircuit e ps vs (Or.inl hlp)⟩

/-! ## 2. Pure βδιζ `LkWhnfRel`, `lkWhnfPure`, `LkDefEqRel`, & Table Invariants -/

theorem lkWhnfRel_trans {env : LkEnv} {a b c : LkExpr}
    (h1 : LkWhnfRel env a b) (h2 : LkWhnfRel env b c) : LkWhnfRel env a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem lkWhnfRel_appHead {env : LkEnv} {f f' a : LkExpr}
    (h : LkWhnfRel env f f') : LkWhnfRel env (.app f a) (.app f' a) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.appHead _ _ a hs) ih

theorem lkWhnfRel_mkAppSpine {env : LkEnv} {f f' : LkExpr} (args : List LkExpr)
    (h : LkWhnfRel env f f') : LkWhnfRel env (lkMkAppSpine f args) (lkMkAppSpine f' args) := by
  induction args generalizing f f' with
  | nil => exact h
  | cons a rest ih => exact ih (lkWhnfRel_appHead h)

theorem lkWhnfRel_projArg {env : LkEnv} {sn : LkName} {idx : Nat} {e e' : LkExpr}
    (h : LkWhnfRel env e e') : LkWhnfRel env (.proj sn idx e) (.proj sn idx e') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.projArg sn idx _ _ hs) ih

theorem lkWhnfRel_natArg1 {env : LkEnv} {nm : LkName} {a a' : LkExpr}
    (hop : lkIsNatUnaryOp nm = true) (h : LkWhnfRel env a a') :
    LkWhnfRel env (.app (.const nm []) a) (.app (.const nm []) a') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.natArg1 nm _ _ hop hs) ih

theorem lkWhnfRel_natArg2L {env : LkEnv} {nm : LkName} {a a' b : LkExpr}
    (hop : lkIsNatBinOp nm = true) (h : LkWhnfRel env a a') :
    LkWhnfRel env (.app (.app (.const nm []) a) b) (.app (.app (.const nm []) a') b) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.natArg2L nm _ _ b hop hs) ih

theorem lkWhnfRel_natArg2R {env : LkEnv} {nm : LkName} {a b b' : LkExpr}
    (hop : lkIsNatBinOp nm = true) (h : LkWhnfRel env b b') :
    LkWhnfRel env (.app (.app (.const nm []) a) b) (.app (.app (.const nm []) a) b') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.natArg2R nm a _ _ hop hs) ih

private theorem lkAppSpineAcc_mkAppSpine (e : LkExpr) (acc : List LkExpr) :
    lkMkAppSpine (lkAppSpineAcc e acc).1 (lkAppSpineAcc e acc).2 = lkMkAppSpine e acc := by
  induction e generalizing acc with
  | app f a ihf _ =>
    simpa [lkAppSpineAcc, lkMkAppSpine] using ihf (a :: acc)
  | _ => rfl

theorem lkAppSpine_mkAppSpine (e : LkExpr) :
    lkMkAppSpine (lkAppSpine e).1 (lkAppSpine e).2 = e :=
  lkAppSpineAcc_mkAppSpine e []

private theorem lkPeelLams_le : ∀ (n : Nat) (e : LkExpr), (lkPeelLams n e).1 ≤ n
  | 0, _ => Nat.zero_le 0
  | n + 1, .lam _ _ b _ => Nat.succ_le_succ (lkPeelLams_le n b)
  | _ + 1, .bvar _ | _ + 1, .fvar _ | _ + 1, .mvar _ | _ + 1, .sort _
  | _ + 1, .const _ _ | _ + 1, .app _ _ | _ + 1, .forallE _ _ _ _
  | _ + 1, .letE _ _ _ _ _ | _ + 1, .lit _ | _ + 1, .mdata _ _ | _ + 1, .proj _ _ _ =>
    Nat.zero_le _

/-- **Pure βδιζ `whnf_core` Soundness Theorem (`<= std3`):** Every execution of fuel-bounded
`lkWhnfPure env fuel e` produces a valid multi-step `LkWhnfRel env` reduct! -/
theorem lkWhnfPure_sound (env : LkEnv) (fuel : Nat) (e : LkExpr) :
    LkWhnfRel env e (lkWhnfPure env fuel e) := by
  induction fuel generalizing e with
  | zero => exact .refl e
  | succ k ih =>
    cases e with
    | mdata md inner =>
      exact .step (.mdata md inner) (ih inner)
    | letE n ty val body nd =>
      exact .step (.zeta n ty val body nd) (ih _)
    | const nm us =>
      unfold lkWhnfPure
      cases hu : lkUnfoldDefnPure env (.const nm us) with
      | none => exact .refl _
      | some e' => exact .step (.delta _ _ hu) (ih e')
    | proj sn idx se =>
      unfold lkWhnfPure
      dsimp only
      have hse := lkWhnfRel_projArg (sn := sn) (idx := idx) (ih se)
      generalize hse_eq : lkWhnfPure env k se = se' at hse ⊢
      have hrecon : lkMkAppSpine (lkAppSpine se').1 (lkAppSpine se').2 = se' :=
        lkAppSpine_mkAppSpine se'
      cases se' with
      | lit l =>
        cases l with
        | strVal bs =>
          exact lkWhnfRel_trans hse (.step (.projStr sn idx bs) (ih _))
        | natVal _ =>
          simpa [lkAppSpine, lkAppSpineAcc] using LkWhnfRel.refl (.proj sn idx se)
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _
      | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
        dsimp only at hrecon ⊢
        generalize hsp : lkAppSpine _ = sp at hrecon ⊢
        rcases sp with ⟨sh, sargs⟩
        cases sh with
        | const cnm us =>
          dsimp only
          cases hfc : env.findCtor? cnm with
          | none => dsimp only; exact .refl _
          | some cv =>
            dsimp only
            by_cases hpc : (cv.induct == sn && idx < cv.numFields &&
                sargs.length == cv.numParams + cv.numFields) = true
            · simp only [hpc, ↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
              cases hfld : sargs[cv.numParams + idx]? with
              | none => dsimp only; exact .refl _
              | some fld =>
                dsimp only at hrecon ⊢
                rw [← hrecon] at hse
                exact lkWhnfRel_trans hse
                  (.step (.proj sn idx cnm us sargs cv fld hfc hpc.1.1 hpc.1.2 hpc.2 hfld) (ih fld))
            · simp only [hpc, Bool.false_eq_true, ↓reduceIte]; exact .refl _
        | _ => dsimp only; exact .refl _
    | app f a =>
      unfold lkWhnfPure
      dsimp only
      have hrecon : lkMkAppSpine (lkAppSpine (.app f a)).1 (lkAppSpine (.app f a)).2 = .app f a :=
        lkAppSpine_mkAppSpine (.app f a)
      generalize hsp : lkAppSpine (.app f a) = sp at hrecon ⊢
      rcases sp with ⟨hd, args⟩
      dsimp only at hrecon ⊢
      have hhd := lkWhnfRel_mkAppSpine args (ih hd)
      rw [hrecon] at hhd
      generalize hhd_eq : lkWhnfPure env k hd = hd' at hhd ⊢
      cases hd' with
      | lam n ty b bi =>
        dsimp only
        have hple := lkPeelLams_le args.length (.lam n ty b bi)
        generalize hpl : lkPeelLams args.length (.lam n ty b bi) = pl at hple ⊢
        rcases pl with ⟨m, body⟩
        dsimp only at hple ⊢
        by_cases hm : 0 < m
        · simp only [hm, ↓reduceIte]
          exact lkWhnfRel_trans hhd
            (.step (.betaMany (.lam n ty b bi) body args m hm hple hpl) (ih _))
        · simp only [hm, ↓reduceIte]; exact hhd
      | const nm us =>
        cases us with
        | nil =>
          dsimp only
          by_cases hsucc : lkIsNatUnaryOp nm = true
          · simp only [hsucc, ↓reduceIte]
            cases args with
            | cons a0 rest =>
              cases rest with
              | nil =>
                dsimp only [lkMkAppSpine, List.foldl] at hhd ⊢
                have ha0 := lkWhnfRel_natArg1 (nm := nm) hsucc (ih a0)
                have h1 := lkWhnfRel_trans hhd ha0
                cases hr : lkReduceNatOpPure nm [lkWhnfPure env k a0] with
                | none => exact hhd
                | some r =>
                  exact lkWhnfRel_trans h1 (.step (.natOp nm [lkWhnfPure env k a0] r hr) (.refl r))
              | cons a1 rest' =>
                cases hu : lkUnfoldDefnPure env
                    (lkMkAppSpine (.const nm []) (a0 :: a1 :: rest')) with
                | none => exact hhd
                | some u => exact lkWhnfRel_trans hhd (.step (.delta _ _ hu) (ih u))
            | nil =>
              cases hu : lkUnfoldDefnPure env (lkMkAppSpine (.const nm []) []) with
              | none => exact hhd
              | some u => exact lkWhnfRel_trans hhd (.step (.delta _ _ hu) (ih u))
          · simp only [hsucc, Bool.false_eq_true, ↓reduceIte]
            by_cases hbin : (args.length == 2 && lkIsNatBinOp nm) = true
            · simp only [hbin, ↓reduceIte]
              have hbinOp : lkIsNatBinOp nm = true := (Bool.and_eq_true _ _).mp hbin |>.2
              cases args with
              | cons a0 rest =>
                cases rest with
                | cons a1 rest2 =>
                  cases rest2 with
                  | nil =>
                    dsimp only [lkMkAppSpine, List.foldl] at hhd ⊢
                    cases ha0n : lkExprToNat? (lkWhnfPure env k a0) with
                    | some _ =>
                      dsimp only
                      have hL := lkWhnfRel_natArg2L (nm := nm) (b := a1) hbinOp (ih a0)
                      have hR := lkWhnfRel_natArg2R (nm := nm) (a := lkWhnfPure env k a0)
                        hbinOp (ih a1)
                      have h12 := lkWhnfRel_trans (lkWhnfRel_trans hhd hL) hR
                      cases hr : lkReduceNatOpPure nm
                          [lkWhnfPure env k a0, lkWhnfPure env k a1] with
                      | some r =>
                        exact lkWhnfRel_trans h12
                          (.step (.natOp nm [lkWhnfPure env k a0, lkWhnfPure env k a1] r hr)
                            (.refl r))
                      | none =>
                        cases hu : lkUnfoldDefnPure env (.app (.app (.const nm []) a0) a1) with
                        | none => exact hhd
                        | some u => exact lkWhnfRel_trans hhd (.step (.delta _ _ hu) (ih u))
                    | none =>
                      dsimp only
                      cases hu : lkUnfoldDefnPure env (.app (.app (.const nm []) a0) a1) with
                      | none => exact hhd
                      | some u => exact lkWhnfRel_trans hhd (.step (.delta _ _ hu) (ih u))
                  | cons _ _ => exact hhd
                | nil => exact hhd
              | nil => exact hhd
            · simp only [hbin, Bool.false_eq_true, ↓reduceIte]
              cases hu : lkUnfoldDefnPure env (lkMkAppSpine (.const nm []) args) with
              | none => exact hhd
              | some u => exact lkWhnfRel_trans hhd (.step (.delta _ _ hu) (ih u))
        | cons u us' =>
          cases hu : lkUnfoldDefnPure env (lkMkAppSpine (.const nm (u :: us')) args) with
          | none => exact hhd
          | some w => exact lkWhnfRel_trans hhd (.step (.delta _ _ hu) (ih w))
      | _ => exact hhd
    | _ => exact .refl _

theorem lkDefEqRel_of_whnf {env : LkEnv} {a b : LkExpr} (h : LkWhnfRel env a b) :
    LkDefEqRel env a b :=
  .whnfL h (.refl b)

/-- Pure linear-probe `LkWhnfCache` soundness: any non-null hit returned by `lkWhnfProbeLookup`
under `TwoZoneWf H_in P` and `WhnfCacheInv env H_in H_out P slots` guarantees `lkExprIsGround e`
and a valid `LkWhnfRel env` reduct in `(H_out, P)`! -/
theorem lkWhnfProbeLookup_sound {env : LkEnv} {H_in H_out : LkHeapMap} {P : LkPersistMap}
    {slots : List LkWhnfEntryVal} {e : LkExpr} {key : BitVec 64}
    (hwf : TwoZoneWf H_in P) (hinv : WhnfCacheInv env H_in H_out P slots)
    (hreal : e.Realizes H_in P key) :
    ∀ (mask idx fuel : Nat),
      lkWhnfProbeLookup slots mask key idx fuel ≠ 0#64 →
      lkExprIsGround e = true ∧
      ∃ e' : LkExpr,
        e'.Realizes H_out P (lkWhnfProbeLookup slots mask key idx fuel) ∧
        LkWhnfRel env e e' := by
  intro mask idx fuel
  induction fuel generalizing idx with
  | zero => intro h; exact absurd rfl h
  | succ f ih =>
    unfold lkWhnfProbeLookup
    cases hget : slots[idx]? with
    | none => intro h; exact absurd rfl h
    | some ent =>
      dsimp only
      by_cases hst0 : ent.state = 0#64
      · simp only [hst0, ↓reduceIte]; intro h; exact absurd rfl h
      · simp only [hst0, ↓reduceIte]
        by_cases hhit : ent.state = 1#64 ∧ ent.key = key
        · simp only [hhit, and_self, ↓reduceIte]; intro _
          have hmem : ent ∈ slots := List.mem_of_getElem? hget
          obtain ⟨e0, e', hg0, hr0, hr', hrel⟩ := hinv ent hmem hhit.1
          rw [hhit.2] at hr0
          have heq := lkExpr_realizes_det hwf hr0 hreal
          subst heq
          exact ⟨hg0, e', hr', hrel⟩
        · simp only [hhit, ↓reduceIte]
          exact ih ((idx + 1) &&& mask)

theorem whnfCacheInv_empty (env : LkEnv) (H_in H_out : LkHeapMap) (P : LkPersistMap) (n : Nat) :
    WhnfCacheInv env H_in H_out P (List.replicate n ⟨0#64, 0#64, 0#64⟩) := by
  intro ent hmem hst
  have heq := List.eq_of_mem_replicate hmem
  subst heq; exact absurd hst (by decide)

theorem whnfCacheInv_mono {env : LkEnv} {H_in H_out H_out' : LkHeapMap} {P : LkPersistMap}
    {slots : List LkWhnfEntryVal} (hm : LkHeapMono H_out H_out')
    (hinv : WhnfCacheInv env H_in H_out P slots) :
    WhnfCacheInv env H_in H_out' P slots := by
  intro ent hmem hst
  obtain ⟨e, e', hg, hr1, hr2, hrel⟩ := hinv ent hmem hst
  exact ⟨e, e', hg, hr1, lkExpr_realizes_mono hm hr2, hrel⟩

theorem whnfCacheInv_set_ground {env : LkEnv} {H_in H_out : LkHeapMap} {P : LkPersistMap}
    {slots : List LkWhnfEntryVal} (hinv : WhnfCacheInv env H_in H_out P slots)
    (idx : Nat) {key val : BitVec 64} {e e' : LkExpr}
    (hg : lkExprIsGround e = true) (hr1 : e.Realizes H_in P key)
    (hr2 : e'.Realizes H_out P val) (hrel : LkWhnfRel env e e') :
    WhnfCacheInv env H_in H_out P (slots.set idx ⟨key, val, 1#64⟩) := by
  intro ent hmem hst
  rcases List.mem_or_eq_of_mem_set hmem with h_old | rfl
  · exact hinv ent h_old hst
  · exact ⟨e, e', hg, hr1, hr2, hrel⟩

theorem lkEnvTableInv_empty (H : LkHeapMap) (P : LkPersistMap) (env : LkEnv) (n : Nat) :
    LkEnvTableInv H P env (List.replicate n ⟨0#64, 0#64, 0#64, 0#64⟩) := by
  intro ent hmem hst
  have heq := List.eq_of_mem_replicate hmem
  subst heq; exact absurd hst (by decide)

theorem lkEnvTableInv_mono {H H' : LkHeapMap} {P : LkPersistMap} {env : LkEnv}
    {slots : List LkEnvEntryVal} (hm : LkHeapMono H H')
    (hinv : LkEnvTableInv H P env slots) : LkEnvTableInv H' P env slots := by
  intro ent hmem hst
  obtain ⟨nm, ci, hnm, hh, hci, hcn, hf⟩ := hinv ent hmem hst
  exact ⟨nm, ci, ProofsDecl.lkName_realizes_mono hm hnm, hh,
    lkConstInfo_realizes_mono hm hci, hcn, hf⟩

theorem lkEnvTableInv_find_sound {H : LkHeapMap} {P : LkPersistMap} {env : LkEnv}
    {slots : List LkEnvEntryVal} {ent : LkEnvEntryVal} {nm : LkName} {np : BitVec 64}
    (hwf : TwoZoneWf H P) (hinv : LkEnvTableInv H P env slots)
    (hmem : ent ∈ slots) (hst : ent.state = 1#64)
    (hreal : nm.Realizes H P np) (heq_ptr : ent.name = np) :
    ∃ ci : LkConstInfo, ci.Realizes H P ent.cinfo ∧ env.find? nm = some ci := by
  obtain ⟨nm0, ci, hnm0, _, hci, _, hf⟩ := hinv ent hmem hst
  rw [heq_ptr] at hnm0
  have hnm_eq := lkName_realizes_det hwf hnm0 hreal
  subst hnm_eq
  exact ⟨ci, hci, hf⟩

/-! ## 3. FrameCalc WP Proofs (`10` functions) -/

private theorem lkExprDataSpec_mono {e : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    {X1 X2 : XPost} (h : lkExprDataSpec (e, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') : lkExprDataSpec (e, ()) m Q2 X2 := by
  rcases h with ⟨hdr, d, R, hm, hQ⟩
  exact ⟨hdr, d, R, hm, himp _ _ hQ⟩

theorem lk_hash_u64_wp (Γ : Env) :
    ∀ xs m Q X, lkHashU64Spec xs m Q X → Func.wp Γ lk_hash_u64.body xs m Q X := by
  dsimp [lk_hash_u64]; rintro ⟨x, ⟨⟩⟩ m Q X hQ; unfold Func.wp lk_hash_u64_body
  dsimp only [lkHashU64Spec, lkHashU64] at hQ; sym => fsteps

private theorem region24_to_3cells {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) :
    ∃ w0 w1 w2 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
  have hsp : region p 24 = (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8) := by
    rw [← region_merge_eq (a := p) (n1 := 8) (n2 := 16) (n := 24) (by decide) (by decide),
      ← region_merge_eq (a := p + 8#64) (n1 := 8) (n2 := 8) (n := 16) (by decide) (by decide),
      show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
    ac_rfl
  rw [hsp] at hm
  obtain ⟨w0, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by ac_rfl) : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆ R)) m))
  change (cell64 p w0 ⋆ _) m at h1
  obtain ⟨w1, h2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h1 (by ac_rfl) : (region (p + 8#64) 8 ⋆ (cell64 p w0 ⋆ region (p + 16#64) 8 ⋆ R)) m))
  change (cell64 (p + 8#64) w1 ⋆ _) m at h2
  obtain ⟨w2, h3⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h2 (by ac_rfl) : (region (p + 16#64) 8 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ R)) m))
  change (cell64 (p + 16#64) w2 ⋆ _) m at h3
  exact ⟨w0, w1, w2, sep_cast h3 (by ac_rfl)⟩

theorem lk_pset_init_wp (Γ : Env) :
    ∀ xs m Q X, lkPsetInitSpec xs m Q X → Func.wp Γ lk_pset_init.body xs m Q X := by
  dsimp [lk_pset_init]; rintro ⟨s, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨w0, w1, w2, hmc⟩ := region24_to_3cells hm
  unfold Func.wp lk_pset_init_body
  sym => fsteps; tactic => rename_i hm1; unfold lkPtrPairSetMem; framecalc using hm1

theorem lk_expr_is_ground_wp (Γ : Env) (hED : Γ.Has "lk_expr_data" lkExprDataSpec) :
    ∀ xs m Q X, lkExprIsGroundSpec xs m Q X → Func.wp Γ lk_expr_is_ground.body xs m Q X := by
  dsimp [lk_expr_is_ground]; rintro ⟨e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_expr_is_ground_body; dsimp only [lkExprIsGroundSpec] at hspec
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val]
      refine lkExprDataSpec_mono hspec fun ⟨d, ⟨⟩⟩ m' hQ => ?_
      unfold lkDataIsGround lkNonGroundMask at hQ
      by_cases hg : (d &&& 0xFFFFFF0000000000#64) = 0#64
      · simp only [hg, beq_self_eq_true, ↓reduceIte] at hQ; sym => fsteps
      · have hbf : ((d &&& 0xFFFFFF0000000000#64) == 0#64) = false := beq_false_of_ne hg
        rw [hbf] at hQ; sym => fsteps

theorem lk_is_prop_sort_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkIsPropSortSpec xs m Q X → Func.wp Γ lk_is_prop_sort.body xs m Q X := by
  dsimp [lk_is_prop_sort]; rintro ⟨e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_is_prop_sort_body; dsimp only [lkIsPropSortSpec] at hspec
  by_cases hbad : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | hsc
    · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne' e).mp hsc
      by_cases h0 : e = 0#64
      · subst h0; exact absurd rfl hand
      · sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have ⟨he0, hsc_ne⟩ := not_or.mp hbad
    have hns : isTaggedScalar e = false := Bool.eq_false_iff.mpr hsc_ne
    have hand0 := (isTaggedScalar_false_iff_and1_eq' e).mp hns
    rcases hspec with ⟨hdr, R, hm, hbr⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
        rw [ite_eq_right hsc_ne]
        refine ⟨hdr, R, hm, ?_⟩
        by_cases h3 : hdr.tag = 3#8
        · rw [ite_eq_left h3] at hbr; rcases hbr with ⟨u, Ru, hcu, hQ⟩
          have ht3 : hdr.tag.setWidth 32 = 3#32 := by rw [h3]; rfl
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              have ha0 : e + 8#64 + (0 : BitVec 32).setWidth 64 <<< 3 = e + 8#64 := by simp
              refine ⟨u, Ru, by rw [ha0]; exact hcu, ?_⟩
              by_cases hsc : isTaggedScalar u = true
              · have hand := (isTaggedScalar_iff_and1_ne' u).mp hsc
                rw [ite_eq_left hsc] at hQ; sym => fsteps
              · have huf : isTaggedScalar u = false := Bool.eq_false_iff.mpr hsc
                have hand0 := (isTaggedScalar_false_iff_and1_eq' u).mp huf
                rw [ite_eq_right hsc] at hQ; sym => fsteps
        · have htne3 : hdr.tag.setWidth 32 ≠ 3#32 := fun he => h3 ((bv8_sw32_eq_iff _ _).mp he)
          rw [ite_eq_right h3] at hbr; sym => fsteps

theorem lk_cinfo_can_unfold_wp (Γ : Env)
    (hKind : Γ.Has "lk_cinfo_kind" lkCinfoKindSpec)
    (hNumLp : Γ.Has "lk_cinfo_num_lparams" lkCinfoNumLParamsSpec)
    (hLen : Γ.Has "lk_list_length" lkListLengthSpec) :
    ∀ xs m Q X, lkCinfoCanUnfoldSpec xs m Q X → Func.wp Γ lk_cinfo_can_unfold.body xs m Q X := by
  dsimp [lk_cinfo_can_unfold]; rintro ⟨ci, us, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cinfo_can_unfold_body; dsimp only [lkCinfoCanUnfoldSpec] at hspec
  by_cases hbad : ci = 0#64 ∨ isTaggedScalar ci = true
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | hsc
    · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne' ci).mp hsc
      by_cases h0 : ci = 0#64
      · subst h0; exact absurd rfl hand
      · sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have ⟨hci0, hsc_ne⟩ := not_or.mp hbad
    have hns : isTaggedScalar ci = false := Bool.eq_false_iff.mpr hsc_ne
    have hand0 := (isTaggedScalar_false_iff_and1_eq' ci).mp hns
    rcases hspec with ⟨hdr, R, hm, hbr⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hKind
        dsimp only [vals, Arg.val, lkCinfoKindSpec, lkObjTagSpec]
        rw [ite_eq_right hsc_ne]
        refine ⟨hdr, R, hm, ?_⟩
        by_cases h1 : hdr.tag = 1#8
        · rw [ite_eq_left (Or.inl h1)] at hbr
          rcases hbr with ⟨vp, cv, lp, n1, n2, R1, R2, R3, hc1, hc2, hc3, hch1, hch2, hQ⟩
          have ht1 : hdr.tag.setWidth 32 = 1#32 := by rw [h1]; rfl
          sym =>
            fsteps
            ftactic =>
              apply wp_call_of_spec; apply hNumLp
              dsimp only [vals, Arg.val, lkCinfoNumLParamsSpec]
              refine ⟨vp, cv, lp, n1, R1, R2, R3, hc1, hc2, hc3, hch1, ?_⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hLen
                  dsimp only [vals, Arg.val, lkListLengthSpec]
                  refine ⟨n2, hch2, ?_⟩
                  by_cases heq : BitVec.ofNat 64 n1 = BitVec.ofNat 64 n2
                  · simp only [heq, beq_self_eq_true, ↓reduceIte] at hQ; sym => fsteps
                  · have hbf : (BitVec.ofNat 64 n1 == BitVec.ofNat 64 n2) = false :=
                      beq_false_of_ne heq
                    rw [hbf] at hQ; sym => fsteps
        · have htne1 : hdr.tag.setWidth 32 ≠ 1#32 := fun he => h1 ((bv8_sw32_eq_iff _ _).mp he)
          by_cases h2 : hdr.tag = 2#8
          · rw [ite_eq_left (Or.inr h2)] at hbr
            rcases hbr with ⟨vp, cv, lp, n1, n2, R1, R2, R3, hc1, hc2, hc3, hch1, hch2, hQ⟩
            have ht2 : hdr.tag.setWidth 32 = 2#32 := by rw [h2]; rfl
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; apply hNumLp
                dsimp only [vals, Arg.val, lkCinfoNumLParamsSpec]
                refine ⟨vp, cv, lp, n1, R1, R2, R3, hc1, hc2, hc3, hch1, ?_⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hLen
                    dsimp only [vals, Arg.val, lkListLengthSpec]
                    refine ⟨n2, hch2, ?_⟩
                    by_cases heq : BitVec.ofNat 64 n1 = BitVec.ofNat 64 n2
                    · simp only [heq, beq_self_eq_true, ↓reduceIte] at hQ; sym => fsteps
                    · have hbf : (BitVec.ofNat 64 n1 == BitVec.ofNat 64 n2) = false :=
                        beq_false_of_ne heq
                      rw [hbf] at hQ; sym => fsteps
          · have htne2 : hdr.tag.setWidth 32 ≠ 2#32 := fun he => h2 ((bv8_sw32_eq_iff _ _).mp he)
            have hn12 : ¬ (hdr.tag = 1#8 ∨ hdr.tag = 2#8) := fun h => h.elim h1 h2
            rw [ite_eq_right hn12] at hbr; sym => fsteps

theorem lk_whnf_cache_init_wp (Γ : Env) :
    ∀ xs m Q X, lkWhnfCacheInitSpec xs m Q X → Func.wp Γ lk_whnf_cache_init.body xs m Q X := by
  dsimp [lk_whnf_cache_init]; rintro ⟨c, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨w0, w1, w2, hmc⟩ := region24_to_3cells hm
  unfold Func.wp lk_whnf_cache_init_body
  sym => fsteps; tactic => rename_i hm1; unfold lkWhnfCacheMem; framecalc using hm1

private theorem lkWhnfEntriesMem_append (base : BitVec 64) (xs ys : List LkWhnfEntryVal) :
    lkWhnfEntriesMem base (xs ++ ys) =
      (lkWhnfEntriesMem base xs ⋆
       lkWhnfEntriesMem (base + BitVec.ofNat 64 (xs.length * 24)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.zero_mul, lkWhnfEntriesMem]
    rw [show base + BitVec.ofNat 64 0 = base by simp, sep_comm, sep_emp]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, lkWhnfEntriesMem]
    rw [ih (base + 24#64), show base + 24#64 + BitVec.ofNat 64 (xs.length * 24) =
      base + BitVec.ofNat 64 ((xs.length + 1) * 24) by
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add]; congr 2; omega]
    ac_rfl

private theorem lkWhnfEntriesMem_split_at (base : BitVec 64) (slots : List LkWhnfEntryVal)
    (i : Nat) (hi : i < slots.length) :
    lkWhnfEntriesMem base slots =
      (lkWhnfEntriesMem base (slots.take i) ⋆
       slots[i].atPtr (base + BitVec.ofNat 64 (i * 24)) ⋆
       lkWhnfEntriesMem (base + BitVec.ofNat 64 ((i + 1) * 24)) (slots.drop (i + 1))) := by
  have hdecomp : slots = slots.take i ++ slots[i] :: slots.drop (i + 1) := by
    have h1 := List.take_append_drop i slots
    have h2 : slots.drop i = slots[i] :: slots.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1; exact h1.symm
  conv => lhs; rw [hdecomp]
  rw [lkWhnfEntriesMem_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi),
    lkWhnfEntriesMem, show base + BitVec.ofNat 64 (i * 24) + 24#64 =
      base + BitVec.ofNat 64 ((i + 1) * 24) by
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add]; congr 2; omega]
  ac_rfl

theorem lk_whnf_cache_lookup_wp (Γ : Env)
    (hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec)
    (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec) :
    ∀ xs m Q X, lkWhnfCacheLookupSpec xs m Q X → Func.wp Γ lk_whnf_cache_lookup.body xs m Q X := by
  dsimp [lk_whnf_cache_lookup]; rintro ⟨c, key, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_whnf_cache_lookup_body; dsimp only [lkWhnfCacheLookupSpec] at hspec
  by_cases hbad : key = 0#64 ∨ isTaggedScalar key = true
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | hsc
    · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne' key).mp hsc
      by_cases h0 : key = 0#64
      · subst h0; exact absurd rfl hand
      · sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have ⟨hk0, hsc_ne⟩ := not_or.mp hbad
    have hns : isTaggedScalar key = false := Bool.eq_false_iff.mpr hsc_ne
    have hand0 := (isTaggedScalar_false_iff_and1_eq' key).mp hns
    rcases hspec with ⟨hdr, d, ⟨Fd, hmd⟩, hbr⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGnd
        dsimp only [vals, Arg.val, lkExprIsGroundSpec, lkExprDataSpec]
        refine ⟨hdr, d, Fd, hmd, ?_⟩
        by_cases hng : lkDataIsGround d = false
        · rw [ite_eq_left hng] at hbr
          simp only [hng, Bool.false_eq_true, ↓reduceIte]
          sym => fsteps
        · rw [ite_eq_right hng] at hbr
          have hg : lkDataIsGround d = true := by cases h : lkDataIsGround d <;> simp_all
          simp only [hg, ↓reduceIte]
          rcases hbr with ⟨es, cap, len, R, hbr2⟩
          by_cases hzero : cap = 0#64 ∨ es = 0#64
          · rw [ite_eq_left hzero] at hbr2; rcases hbr2 with ⟨hm, hQ⟩
            unfold lkWhnfCacheMem at hm
            rcases hzero with rfl | rfl
            · sym => fsteps
            · by_cases hc0 : cap = 0#64
              · subst hc0; sym => fsteps
              · sym => fsteps
          · rw [ite_eq_right hzero] at hbr2
            have ⟨hcap0, hes0⟩ := not_or.mp hzero
            rcases hbr2 with ⟨slots, hcap_eq, hlen_pos, hlen_lt, hm, hQ⟩
            unfold lkWhnfCacheMem at hm
            have hmask_tn : (cap - 1#64).toNat = slots.length - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcap_eq]; change 1 ≤ _; omega),
                hcap_eq, show (1#64 : BitVec 64).toNat = 1 from rfl]
            have hland_lt : ∀ x : BitVec 64, (x &&& (cap - 1#64)).toNat < slots.length :=
              fun x => by
              rw [BitVec.toNat_and]
              have hle := Nat.and_le_right (n := x.toNat) (m := (cap - 1#64).toNat)
              omega
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkHashU64Spec]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
                      (fun s => (s.1, s.2, ())) (fun s => slots.length - s.2.toNat)
                      (fun s => s.1.toNat < slots.length ∧ s.2.toNat ≤ slots.length ∧
                        lkWhnfProbeLookup slots (cap - 1#64).toNat key s.1.toNat
                          (slots.length - s.2.toNat) =
                          lkWhnfProbeLookup slots (cap - 1#64).toNat key
                            (lkHashU64 key &&& (cap - 1#64)).toNat slots.length)
                      (fun _ => Eq m) emp
                      (fun _L hL => hL (lkHashU64 key &&& (cap - 1#64), 0#64) m
                        ⟨hland_lt _, Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
                      fun _L ⟨idx, step⟩ m1 ⟨hidx_lt, hstep_le, hprobe_eq⟩ hm1 ih => ?_
                    rw [sep_emp] at hm1; subst hm1
                    dsimp only [Blocks.get] at hidx_lt hstep_le hprobe_eq ⊢
                    by_cases hslt : step.toNat < slots.length
                    · have hstep_ult : step.ult cap = true := by
                        unfold BitVec.ult; rw [hcap_eq]; simp [hslt]
                      have hrem : slots.length - step.toNat =
                          (slots.length - (step.toNat + 1)) + 1 := by omega
                      have hget : slots[idx.toNat]? = some slots[idx.toNat] :=
                        List.getElem?_eq_getElem hidx_lt
                      have hm_sp := hm
                      rw [lkWhnfEntriesMem_split_at es slots idx.toNat hidx_lt] at hm_sp
                      unfold LkWhnfEntryVal.atPtr at hm_sp
                      have hmul : idx * 24#64 = BitVec.ofNat 64 (idx.toNat * 24) := by
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_mul, show (24#64 : BitVec 64).toNat = 24 from rfl,
                          BitVec.toNat_ofNat]
                      rw [← hmul] at hm_sp
                      by_cases hst0 : slots[idx.toNat].state = 0#64
                      · rw [hrem] at hprobe_eq
                        conv at hprobe_eq => lhs; unfold lkWhnfProbeLookup
                        rw [hget] at hprobe_eq; dsimp only at hprobe_eq
                        rw [ite_eq_left hst0] at hprobe_eq; rw [← hprobe_eq] at hQ
                        sym => fsteps
                      · by_cases hhit : slots[idx.toNat].state = 1#64 ∧ slots[idx.toNat].key = key
                        · rw [hrem] at hprobe_eq
                          conv at hprobe_eq => lhs; unfold lkWhnfProbeLookup
                          rw [hget] at hprobe_eq; dsimp only at hprobe_eq
                          rw [ite_eq_right hst0, ite_eq_left hhit] at hprobe_eq
                          rw [← hprobe_eq] at hQ
                          have hs1 := hhit.1; have hk1 := hhit.2
                          sym => fsteps
                        · rw [hrem] at hprobe_eq
                          conv at hprobe_eq => lhs; unfold lkWhnfProbeLookup
                          rw [hget] at hprobe_eq; dsimp only at hprobe_eq
                          rw [ite_eq_right hst0, ite_eq_right hhit] at hprobe_eq
                          have hstep1 : (step + 1#64).toNat = step.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          have hnext_idx :
                              ((idx + 1#64) &&& (cap - 1#64)).toNat =
                                (idx.toNat + 1) &&& (cap - 1#64).toNat := by
                            rw [BitVec.toNat_and, BitVec.toNat_add,
                              show (1#64 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          by_cases hs1 : slots[idx.toNat].state = 1#64
                          · have hkne : slots[idx.toNat].key ≠ key := fun hk => hhit ⟨hs1, hk⟩
                            sym =>
                              fsteps
                              tactic =>
                                exact ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64) m
                                  (by dsimp only; rw [hstep1]; omega)
                                  ⟨hland_lt _, by rw [hstep1]; omega,
                                   by dsimp only; rw [hstep1, hnext_idx]; exact hprobe_eq⟩
                                  (by rw [sep_emp])
                          · sym =>
                              fsteps
                              tactic =>
                                exact ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64) m
                                  (by dsimp only; rw [hstep1]; omega)
                                  ⟨hland_lt _, by rw [hstep1]; omega,
                                   by dsimp only; rw [hstep1, hnext_idx]; exact hprobe_eq⟩
                                  (by rw [sep_emp])
                    · have hstep_ult : step.ult cap = false := by
                        unfold BitVec.ult; rw [hcap_eq]; simp [hslt]
                      have hzero' : slots.length - step.toNat = 0 := by omega
                      rw [hzero'] at hprobe_eq
                      conv at hprobe_eq => lhs; unfold lkWhnfProbeLookup
                      rw [← hprobe_eq] at hQ
                      sym => fsteps

private theorem region96_to_ctx_parts {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 96 ⋆ R) m) :
    ∃ (e0 f0 c0 v0 : BitVec 64) (u0 u1 u2 u3 : BitVec 32),
      (cell64 p e0 ⋆ region (p + 8#64) 24 ⋆ region (p + 32#64) 24 ⋆
       cell64 (p + 56#64) f0 ⋆ cell (t := i32) (p + 64#64) u0 ⋆
       cell (t := i32) (p + 68#64) u1 ⋆ cell (t := i32) (p + 72#64) u2 ⋆
       cell (t := i32) (p + 76#64) u3 ⋆ cell64 (p + 80#64) c0 ⋆
       cell64 (p + 88#64) v0 ⋆ R) m := by
  have hsp : region p 96 = (region p 8 ⋆ region (p + 8#64) 24 ⋆ region (p + 32#64) 24 ⋆
      region (p + 56#64) 8 ⋆ region (p + 64#64) 4 ⋆ region (p + 68#64) 4 ⋆
      region (p + 72#64) 4 ⋆ region (p + 76#64) 4 ⋆ region (p + 80#64) 8 ⋆
      region (p + 88#64) 8) := by
    rw [← region_merge_eq (a := p) (n1 := 8) (n2 := 88) (n := 96) (by decide) (by decide),
      ← region_merge_eq (a := p + 8#64) (n1 := 24) (n2 := 64) (n := 88) (by decide) (by decide),
      show p + 8#64 + 24#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
      ← region_merge_eq (a := p + 32#64) (n1 := 24) (n2 := 40) (n := 64) (by decide) (by decide),
      show p + 32#64 + 24#64 = p + 56#64 by rw [BitVec.add_assoc]; rfl,
      ← region_merge_eq (a := p + 56#64) (n1 := 8) (n2 := 32) (n := 40) (by decide) (by decide),
      show p + 56#64 + 8#64 = p + 64#64 by rw [BitVec.add_assoc]; rfl,
      ← region_merge_eq (a := p + 64#64) (n1 := 4) (n2 := 28) (n := 32) (by decide) (by decide),
      show p + 64#64 + 4#64 = p + 68#64 by rw [BitVec.add_assoc]; rfl,
      ← region_merge_eq (a := p + 68#64) (n1 := 4) (n2 := 24) (n := 28) (by decide) (by decide),
      show p + 68#64 + 4#64 = p + 72#64 by rw [BitVec.add_assoc]; rfl,
      ← region_merge_eq (a := p + 72#64) (n1 := 4) (n2 := 20) (n := 24) (by decide) (by decide),
      show p + 72#64 + 4#64 = p + 76#64 by rw [BitVec.add_assoc]; rfl,
      ← region_merge_eq (a := p + 76#64) (n1 := 4) (n2 := 16) (n := 20) (by decide) (by decide),
      show p + 76#64 + 4#64 = p + 80#64 by rw [BitVec.add_assoc]; rfl,
      ← region_merge_eq (a := p + 80#64) (n1 := 8) (n2 := 8) (n := 16) (by decide) (by decide),
      show p + 80#64 + 8#64 = p + 88#64 by rw [BitVec.add_assoc]; rfl]
    ac_rfl
  rw [hsp] at hm
  obtain ⟨e0, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by ac_rfl) : (region p 8 ⋆ (region (p + 8#64) 24 ⋆ region (p + 32#64) 24 ⋆
      region (p + 56#64) 8 ⋆ region (p + 64#64) 4 ⋆ region (p + 68#64) 4 ⋆
      region (p + 72#64) 4 ⋆ region (p + 76#64) 4 ⋆ region (p + 80#64) 8 ⋆
      region (p + 88#64) 8 ⋆ R)) m))
  change (cell64 p e0 ⋆ _) m at h1
  obtain ⟨f0, h2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h1 (by ac_rfl) : (region (p + 56#64) 8 ⋆ (cell64 p e0 ⋆ region (p + 8#64) 24 ⋆
      region (p + 32#64) 24 ⋆ region (p + 64#64) 4 ⋆ region (p + 68#64) 4 ⋆
      region (p + 72#64) 4 ⋆ region (p + 76#64) 4 ⋆ region (p + 80#64) 8 ⋆
      region (p + 88#64) 8 ⋆ R)) m))
  change (cell64 (p + 56#64) f0 ⋆ _) m at h2
  obtain ⟨u0, h3⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (sep_cast h2 (by ac_rfl) : (region (p + 64#64) 4 ⋆ (cell64 p e0 ⋆ region (p + 8#64) 24 ⋆
      region (p + 32#64) 24 ⋆ cell64 (p + 56#64) f0 ⋆ region (p + 68#64) 4 ⋆
      region (p + 72#64) 4 ⋆ region (p + 76#64) 4 ⋆ region (p + 80#64) 8 ⋆
      region (p + 88#64) 8 ⋆ R)) m))
  change (cell (t := i32) (p + 64#64) u0 ⋆ _) m at h3
  obtain ⟨u1, h4⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (sep_cast h3 (by ac_rfl) : (region (p + 68#64) 4 ⋆ (cell64 p e0 ⋆ region (p + 8#64) 24 ⋆
      region (p + 32#64) 24 ⋆ cell64 (p + 56#64) f0 ⋆ cell (t := i32) (p + 64#64) u0 ⋆
      region (p + 72#64) 4 ⋆ region (p + 76#64) 4 ⋆ region (p + 80#64) 8 ⋆
      region (p + 88#64) 8 ⋆ R)) m))
  change (cell (t := i32) (p + 68#64) u1 ⋆ _) m at h4
  obtain ⟨u2, h5⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (sep_cast h4 (by ac_rfl) : (region (p + 72#64) 4 ⋆ (cell64 p e0 ⋆ region (p + 8#64) 24 ⋆
      region (p + 32#64) 24 ⋆ cell64 (p + 56#64) f0 ⋆ cell (t := i32) (p + 64#64) u0 ⋆
      cell (t := i32) (p + 68#64) u1 ⋆ region (p + 76#64) 4 ⋆ region (p + 80#64) 8 ⋆
      region (p + 88#64) 8 ⋆ R)) m))
  change (cell (t := i32) (p + 72#64) u2 ⋆ _) m at h5
  obtain ⟨u3, h6⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (sep_cast h5 (by ac_rfl) : (region (p + 76#64) 4 ⋆ (cell64 p e0 ⋆ region (p + 8#64) 24 ⋆
      region (p + 32#64) 24 ⋆ cell64 (p + 56#64) f0 ⋆ cell (t := i32) (p + 64#64) u0 ⋆
      cell (t := i32) (p + 68#64) u1 ⋆ cell (t := i32) (p + 72#64) u2 ⋆
      region (p + 80#64) 8 ⋆ region (p + 88#64) 8 ⋆ R)) m))
  change (cell (t := i32) (p + 76#64) u3 ⋆ _) m at h6
  obtain ⟨c0, h7⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h6 (by ac_rfl) : (region (p + 80#64) 8 ⋆ (cell64 p e0 ⋆ region (p + 8#64) 24 ⋆
      region (p + 32#64) 24 ⋆ cell64 (p + 56#64) f0 ⋆ cell (t := i32) (p + 64#64) u0 ⋆
      cell (t := i32) (p + 68#64) u1 ⋆ cell (t := i32) (p + 72#64) u2 ⋆
      cell (t := i32) (p + 76#64) u3 ⋆ region (p + 88#64) 8 ⋆ R)) m))
  change (cell64 (p + 80#64) c0 ⋆ _) m at h7
  obtain ⟨v0, h8⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h7 (by ac_rfl) : (region (p + 88#64) 8 ⋆ (cell64 p e0 ⋆ region (p + 8#64) 24 ⋆
      region (p + 32#64) 24 ⋆ cell64 (p + 56#64) f0 ⋆ cell (t := i32) (p + 64#64) u0 ⋆
      cell (t := i32) (p + 68#64) u1 ⋆ cell (t := i32) (p + 72#64) u2 ⋆
      cell (t := i32) (p + 76#64) u3 ⋆ cell64 (p + 80#64) c0 ⋆ R)) m))
  change (cell64 (p + 88#64) v0 ⋆ _) m at h8
  exact ⟨e0, f0, c0, v0, u0, u1, u2, u3, sep_cast h8 (by ac_rfl)⟩

theorem lk_whnf_ctx_init_wp (Γ : Env)
    (hWc : Γ.Has "lk_whnf_cache_init" lkWhnfCacheInitSpec)
    (hPs : Γ.Has "lk_pset_init" lkPsetInitSpec) :
    ∀ xs m Q X, lkWhnfCtxInitSpec xs m Q X → Func.wp Γ lk_whnf_ctx_init.body xs m Q X := by
  dsimp [lk_whnf_ctx_init]; rintro ⟨ctx, env, fuel, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨e0, f0, c0, v0, u0, u1, u2, u3, hmc⟩ := region96_to_ctx_parts hm
  unfold Func.wp lk_whnf_ctx_init_body
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1
      apply wp_call_of_spec; apply hWc; dsimp only [vals, Arg.val, lkWhnfCacheInitSpec]
      refine ⟨cell64 ctx env ⋆ region (ctx + 32#64) 24 ⋆ cell64 (ctx + 56#64) f0 ⋆
        cell (t := i32) (ctx + 64#64) u0 ⋆ cell (t := i32) (ctx + 68#64) u1 ⋆
        cell (t := i32) (ctx + 72#64) u2 ⋆ cell (t := i32) (ctx + 76#64) u3 ⋆
        cell64 (ctx + 80#64) c0 ⋆ cell64 (ctx + 88#64) v0 ⋆ R,
        by framecalc using hm1, fun m2 hm2 => ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hPs; dsimp only [vals, Arg.val, lkPsetInitSpec]
          refine ⟨cell64 ctx env ⋆ lkWhnfCacheMem (ctx + 8#64) 0#64 0#64 0#64 ⋆
            cell64 (ctx + 56#64) f0 ⋆ cell (t := i32) (ctx + 64#64) u0 ⋆
            cell (t := i32) (ctx + 68#64) u1 ⋆ cell (t := i32) (ctx + 72#64) u2 ⋆
            cell (t := i32) (ctx + 76#64) u3 ⋆ cell64 (ctx + 80#64) c0 ⋆
            cell64 (ctx + 88#64) v0 ⋆ R,
            sep_cast hm2 (by ac_rfl), fun m3 hm3 => ?_⟩
          sym => fsteps; tactic => rename_i hm4; unfold lkWhnfCtxMem; framecalc using hm4

theorem lk_whnf_ctx_set_fuel_wp (Γ : Env) :
    ∀ xs m Q X, lkWhnfCtxSetFuelSpec xs m Q X → Func.wp Γ lk_whnf_ctx_set_fuel.body xs m Q X := by
  dsimp [lk_whnf_ctx_set_fuel]; rintro ⟨ctx, fuel, ⟨⟩⟩ m Q X ⟨oldF, oldE, R, hm, hQ⟩
  unfold Func.wp lk_whnf_ctx_set_fuel_body
  sym => fsteps; tactic => rename_i hm1; framecalc using hm1

theorem lk_whnf_ctx_last_err_wp (Γ : Env) :
    ∀ xs m Q X, lkWhnfCtxLastErrSpec xs m Q X → Func.wp Γ lk_whnf_ctx_last_err.body xs m Q X := by
  dsimp [lk_whnf_ctx_last_err]; rintro ⟨ctx, ⟨⟩⟩ m Q X ⟨e, R, hm, hQ⟩
  unfold Func.wp lk_whnf_ctx_last_err_body; sym => fsteps

/-! ## 4. End-to-End Two-Zone `LkWhnfCache` Soundness Corollary -/

/-- **End-to-End Two-Zone `LkWhnfCache` Soundness Corollary (`<= std3`):**
Composes `lk_whnf_cache_lookup_wp` with `lkWhnfProbeLookup_sound` and `twoZoneWf_of_inv` under
`LkTwoZoneInv = H_heap ∪ H_persist` and `WhnfCacheInv`! Any non-null cached reduct `r` returned
by `lk_whnf_cache_lookup` guarantees `lkExprIsGround e = true` and `∃ e', e'.Realizes H_out P r ∧
LkWhnfRel env e e'`! -/
theorem lk_whnf_cache_lookup_twoZone_sound (Γ : Env)
    (hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec)
    (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec)
    {rt c key es cap len : BitVec 64} {env : LkEnv}
    {H_in H_out : LkHeapMap} {P : LkPersistMap}
    {slots : List LkWhnfEntryVal} {e : LkExpr} {hdr : LeanObjHdr} {d : BitVec 64}
    {R : Mem 64 → Prop} {m m_in : Mem 64}
    (htz : LkTwoZoneInv rt H_in P m_in)
    (hinv : WhnfCacheInv env H_in H_out P slots)
    (hreal : e.Realizes H_in P key)
    (hobj : lkExprObjDataAt key hdr d m)
    (hcap_eq : cap.toNat = slots.length) (hlen_lt : slots.length < 2 ^ 64)
    (hm : (lkWhnfCacheMem c es cap len ⋆ lkWhnfEntriesMem es slots ⋆ R) m) :
    Func.wp Γ lk_whnf_cache_lookup.body (c, key, ()) m
      (fun (r, ()) m' => m' = m ∧
        (r ≠ 0#64 → lkExprIsGround e = true ∧
          ∃ e' : LkExpr, e'.Realizes H_out P r ∧ LkWhnfRel env e e'))
      (fun _ _ _ _ => False) := by
  apply lk_whnf_cache_lookup_wp Γ hGnd hHash
  dsimp only [lkWhnfCacheLookupSpec]
  by_cases hbad : key = 0#64 ∨ isTaggedScalar key = true
  · rw [ite_eq_left hbad]; exact ⟨rfl, fun h => absurd rfl h⟩
  · rw [ite_eq_right hbad]
    refine ⟨hdr, d, hobj, ?_⟩
    by_cases hng : lkDataIsGround d = false
    · rw [ite_eq_left hng]; exact ⟨rfl, fun h => absurd rfl h⟩
    · rw [ite_eq_right hng]
      by_cases hzero : cap = 0#64 ∨ es = 0#64
      · refine ⟨es, cap, len, lkWhnfEntriesMem es slots ⋆ R, ?_⟩
        rw [ite_eq_left hzero]
        exact ⟨sep_cast hm (by ac_rfl), rfl, fun h => absurd rfl h⟩
      · refine ⟨es, cap, len, R, ?_⟩
        rw [ite_eq_right hzero]
        have hlen_pos : 0 < slots.length := by
          have hc0 : cap ≠ 0#64 := (not_or.mp hzero).1
          have hnz : cap.toNat ≠ 0 := fun hz => hc0 (BitVec.eq_of_toNat_eq hz)
          omega
        refine ⟨slots, hcap_eq, hlen_pos, hlen_lt, hm, rfl, fun hne => ?_⟩
        exact lkWhnfProbeLookup_sound (twoZoneWf_of_inv htz) hinv hreal
          (cap - 1#64).toNat (lkHashU64 key &&& (cap - 1#64)).toNat slots.length hne

end

end LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
