/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.WP
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
public import LeanQbe.T.Examples.LeanKernel.Accel.Det
public import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook

/-!
# Formal High-Fidelity Soundness Spec for C++0 Native Execution (`TypeChecker/Spec`)

Architecture-free (`0` `Amd64`/`Arm64`/`Kraken.{X64,AArch64}` imports, `<= std3`) mathematical
and separation-logic specification layer tying the upstreamable C++0 hook in
`TypeChecker/AccelHook.lean` directly to the **exact** high-fidelity kernel specification
`LeanKernel/Env/Spec.lean` (`LkEnv`, `LkWhnfStep`, `LkWhnfRel`, `LkDefEqRel`, `WhnfCacheInv`,
`lkExprIsGround`, `LkTwoZoneInv`, `LkExpr.Realizes`) and Mode-V zero-SFI `Wp`-requiring
interpreters (`Accel.Det.SoundInterp`, `Accel.JitWp.JitWpBackend`):

1. **Ground `LkExpr` LQB0 Trigger & Result Builders**:
   - `LkAccelNames`, `lkMkPairNatExpr`, `lkMkResOkPairExpr`, `lkMkRunSafeLqb0App`,
     `lkMkRunSafeLqb0WpApp`, `lkMkEvalWpLqb0App`, `lkMkCallSafeType`, `lkMkCallSafeWithinType`.
   - Groundness & `BVarRangeBounded` proofs showing `lkExprIsGround = true` and
     `lkDataIsGround e.data = true`.
2. **High-Fidelity Environment Pinning, Arbitrary Local Contexts `lctx`, & `std3` Proof Gate**:
   - `LkLocalCtx`, `LkHasType` (with `fvar`, `falseElim`, `sorryAx`, `trueIntro`, `defEqConv`),
     `CallSafeWithin`, `LkExprClosedStd3`, `LkEnvPinnedForLqb0`, and `LkKernelStd3Sound`.
   - **Top-Level Kernel Soundness Contract (`LkWhnfAccelTopSpec`)**: universally quantified over
     ALL `(env : LkEnv)` and ALL local contexts `(lctx : LkLocalCtx)` — including contradictory
     `lctx = [(x, False)]` — requiring BOTH that zero-SFI native execution is ONLY ever invoked
     when `CallSafe` holds AND that every accelerated reduction is valid in `Env.Spec.LkWhnfRel`
     & `Env.Spec.LkDefEqRel`!
3. **Pure Bridge Theorems (`<= std3`, zero lockstep bisimulation!)**:
   - `lkWp_soundInterp_whnfRel`, `lkWp_accel_result_det`, `lkWp_jitBackend_returns_whnfRel`,
     `lkWp_evalWp_det_sound`, `whnfCacheInv_insert_accel`,
     `lkVerifiedAccelKernel_satisfies_topSpec`.
4. **Separation-Logic Layouts & `wpRoInd` / `wp` Function Contracts (`XFree`, `XPost := False`)**:
   - `lkAccelHooksMem`, `lkWhnfProbePut` (with `lkWhnfProbePut_preserves_inv` and
     `lkWhnfProbeLookup_after_put`), `LkWpAccelCallbackSound`, `LkFallbackWhnfSound`, and
     WP specs for all `6` C++0 functions in `AccelHook.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook

public section

/-! ## 1. Pure Ground `LkExpr` Builders for LQB0 Triggers & Results -/

/-- Pinned constant names in `LkEnv` for LQB0 triggers, results, and proof types. -/
structure LkAccelNames where
  natName            : LkName := lkStrName1 "Nat"
  prodName           : LkName := lkStrName1 "Prod"
  prodMkName         : LkName := lkStrName2 "Prod" "mk"
  resName            : LkName := lkStrName2 "Accel" "Res"
  resOkName          : LkName := lkStrName2 "Res" "ok"
  runSafeLqb0Name    : LkName := lkStrName2 "Accel" "runSafeLqb0"
  runSafeLqb0WpName  : LkName := lkStrName2 "Accel" "runSafeLqb0Wp"
  evalWpLqb0Name     : LkName := lkStrName2 "Accel" "evalWpLqb0"
  callSafeName       : LkName := lkStrName2 "Accel" "CallSafe"
  callSafeWithinName : LkName := lkStrName2 "Accel" "CallSafeWithin"
  deriving DecidableEq, Repr

/-- Ground `LkExpr` prefix `@Prod.mk.{0, 0} Nat Nat`. -/
@[expose] def lkMkProdMkNatNatHead (ns : LkAccelNames) : LkExpr :=
  .app (.app (.const ns.prodMkName [.zero, .zero]) (.const ns.natName [])) (.const ns.natName [])

/-- Ground `LkExpr` pair `@Prod.mk.{0, 0} Nat Nat (lit rc) (lit outBuf)`. -/
@[expose] def lkMkPairNatExpr (ns : LkAccelNames) (rc outBuf : Nat) : LkExpr :=
  .app (.app (lkMkProdMkNatNatHead ns) (.lit (.natVal rc))) (.lit (.natVal outBuf))

/-- Ground `LkExpr` prefix `@Res.ok (Prod.{0, 0} Nat Nat)`. -/
@[expose] def lkMkResOkProdNatNatHead (ns : LkAccelNames) : LkExpr :=
  let prodNatNat :=
    .app (.app (.const ns.prodName [.zero, .zero]) (.const ns.natName [])) (.const ns.natName [])
  .app (.const ns.resOkName []) prodNatNat

/-- Ground `LkExpr` result `@Res.ok (Nat × Nat) (Prod.mk rc outBuf)`. -/
@[expose] def lkMkResOkPairExpr (ns : LkAccelNames) (rc outBuf : Nat) : LkExpr :=
  .app (lkMkResOkProdNatNatHead ns) (lkMkPairNatExpr ns rc outBuf)

/-- Ground 4-argument `runSafeLqb0 prog inBuf scrLen fuel` trigger `LkExpr`. -/
@[expose] def lkMkRunSafeLqb0App (ns : LkAccelNames) (prog inBuf scrLen fuel : Nat) : LkExpr :=
  lkMkAppSpine (.const ns.runSafeLqb0Name [])
    [.lit (.natVal prog), .lit (.natVal inBuf), .lit (.natVal scrLen), .lit (.natVal fuel)]

/-- 5-argument `runSafeLqb0Wp prog inBuf scrLen fuel h` Mode-V trigger `LkExpr`. -/
@[expose] def lkMkRunSafeLqb0WpApp (ns : LkAccelNames) (prog inBuf scrLen fuel : Nat)
    (h : LkExpr) : LkExpr :=
  lkMkAppSpine (.const ns.runSafeLqb0WpName [])
    [.lit (.natVal prog), .lit (.natVal inBuf), .lit (.natVal scrLen), .lit (.natVal fuel), h]

/-- 4-argument fuel-free `evalWpLqb0 prog inBuf scrLen h` Mode-V trigger `LkExpr`. -/
@[expose] def lkMkEvalWpLqb0App (ns : LkAccelNames) (prog inBuf scrLen : Nat)
    (h : LkExpr) : LkExpr :=
  lkMkAppSpine (.const ns.evalWpLqb0Name [])
    [.lit (.natVal prog), .lit (.natVal inBuf), .lit (.natVal scrLen), h]

/-- Ground `CallSafe prog inBuf scrLen` proposition `LkExpr`. -/
@[expose] def lkMkCallSafeType (ns : LkAccelNames) (prog inBuf scrLen : Nat) : LkExpr :=
  lkMkAppSpine (.const ns.callSafeName [])
    [.lit (.natVal prog), .lit (.natVal inBuf), .lit (.natVal scrLen)]

/-- Ground `CallSafeWithin prog inBuf scrLen fuel` proposition `LkExpr`. -/
@[expose] def lkMkCallSafeWithinType (ns : LkAccelNames) (prog inBuf scrLen fuel : Nat) : LkExpr :=
  lkMkAppSpine (.const ns.callSafeWithinName [])
    [.lit (.natVal prog), .lit (.natVal inBuf), .lit (.natVal scrLen), .lit (.natVal fuel)]

theorem lkExprIsGround_app {f a : LkExpr}
    (hf : lkExprIsGround f = true) (ha : lkExprIsGround a = true) :
    lkExprIsGround (.app f a) = true := by
  unfold lkExprIsGround at hf ha ⊢
  simp only [LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
    LkExpr.structHasLevelParam, LkExpr.structLooseBVarRange,
    Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_iff_eq] at hf ha ⊢
  obtain ⟨⟨⟨⟨hf1, hf2⟩, hf3⟩, hf4⟩, hf5⟩ := hf
  obtain ⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩, ha5⟩ := ha
  refine ⟨⟨⟨⟨⟨hf1, ha1⟩, ⟨hf2, ha2⟩⟩, ⟨hf3, ha3⟩⟩, ⟨hf4, ha4⟩⟩, ?_⟩
  rw [hf5, ha5]; rfl

theorem lkExprIsGround_app_iff (f a : LkExpr) :
    lkExprIsGround (.app f a) = true ↔ lkExprIsGround f = true ∧ lkExprIsGround a = true := by
  constructor
  · intro h
    unfold lkExprIsGround at h ⊢
    simp only [LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
      LkExpr.structHasLevelParam, LkExpr.structLooseBVarRange,
      Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_iff_eq] at h ⊢
    obtain ⟨⟨⟨⟨⟨hf1, ha1⟩, ⟨hf2, ha2⟩⟩, ⟨hf3, ha3⟩⟩, ⟨hf4, ha4⟩⟩, hmax⟩ := h
    have hfz : f.structLooseBVarRange = 0 :=
      Nat.eq_zero_of_le_zero (hmax ▸ Nat.le_max_left _ _)
    have haz : a.structLooseBVarRange = 0 :=
      Nat.eq_zero_of_le_zero (hmax ▸ Nat.le_max_right _ _)
    exact ⟨⟨⟨⟨⟨hf1, hf2⟩, hf3⟩, hf4⟩, hfz⟩, ⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩, haz⟩⟩
  · rintro ⟨hf, ha⟩; exact lkExprIsGround_app hf ha

theorem lkExprIsGround_const_nil (nm : LkName) : lkExprIsGround (.const nm []) = true := by
  rfl

theorem lkExprIsGround_const_zeros (nm : LkName) :
    lkExprIsGround (.const nm [.zero, .zero]) = true := by
  rfl

theorem lkExprIsGround_lit (l : LkLiteral) : lkExprIsGround (.lit l) = true := by
  rfl

theorem lkExprIsGround_fvar_false (id : LkName) : lkExprIsGround (.fvar id) = false := by
  rfl

theorem lkMkProdMkNatNatHead_isGround (ns : LkAccelNames) :
    lkExprIsGround (lkMkProdMkNatNatHead ns) = true := by
  unfold lkMkProdMkNatNatHead
  exact lkExprIsGround_app
    (lkExprIsGround_app (lkExprIsGround_const_zeros _) (lkExprIsGround_const_nil _))
    (lkExprIsGround_const_nil _)

theorem lkMkResOkProdNatNatHead_isGround (ns : LkAccelNames) :
    lkExprIsGround (lkMkResOkProdNatNatHead ns) = true := by
  unfold lkMkResOkProdNatNatHead
  exact lkExprIsGround_app (lkExprIsGround_const_nil _)
    (lkExprIsGround_app
      (lkExprIsGround_app (lkExprIsGround_const_zeros _) (lkExprIsGround_const_nil _))
      (lkExprIsGround_const_nil _))

theorem lkMkPairNatExpr_isGround (ns : LkAccelNames) (rc outBuf : Nat) :
    lkExprIsGround (lkMkPairNatExpr ns rc outBuf) = true :=
  lkExprIsGround_app
    (lkExprIsGround_app (lkMkProdMkNatNatHead_isGround ns) (lkExprIsGround_lit _))
    (lkExprIsGround_lit _)

theorem lkMkResOkPairExpr_isGround (ns : LkAccelNames) (rc outBuf : Nat) :
    lkExprIsGround (lkMkResOkPairExpr ns rc outBuf) = true :=
  lkExprIsGround_app (lkMkResOkProdNatNatHead_isGround ns) (lkMkPairNatExpr_isGround ns rc outBuf)

theorem lkMkPairNatExpr_bvarBounded (ns : LkAccelNames) (rc outBuf : Nat) :
    (lkMkPairNatExpr ns rc outBuf).BVarRangeBounded := by
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, trivial⟩, trivial⟩
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact Nat.zero_le _
  · intro _ h; exact nomatch h
  · intro _ h; exact nomatch h

theorem lkMkResOkPairExpr_bvarBounded (ns : LkAccelNames) (rc outBuf : Nat) :
    (lkMkResOkPairExpr ns rc outBuf).BVarRangeBounded := by
  refine ⟨⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩, lkMkPairNatExpr_bvarBounded ns rc outBuf⟩
  · intro _ h; exact nomatch h
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact Nat.zero_le _
  · intro _ h; exact nomatch h
  · intro _ h; exact nomatch h

theorem lkMkPairNatExpr_data_isGround (ns : LkAccelNames) (rc outBuf : Nat) :
    lkDataIsGround (lkMkPairNatExpr ns rc outBuf).data = true :=
  (lkExpr_data_isGround_iff _ (lkMkPairNatExpr_bvarBounded ns rc outBuf)).mpr
    (lkMkPairNatExpr_isGround ns rc outBuf)

theorem lkMkResOkPairExpr_data_isGround (ns : LkAccelNames) (rc outBuf : Nat) :
    lkDataIsGround (lkMkResOkPairExpr ns rc outBuf).data = true :=
  (lkExpr_data_isGround_iff _ (lkMkResOkPairExpr_bvarBounded ns rc outBuf)).mpr
    (lkMkResOkPairExpr_isGround ns rc outBuf)

theorem lkMkRunSafeLqb0App_isGround (ns : LkAccelNames) (prog inBuf scrLen fuel : Nat) :
    lkExprIsGround (lkMkRunSafeLqb0App ns prog inBuf scrLen fuel) = true := by
  unfold lkMkRunSafeLqb0App lkMkAppSpine
  dsimp only [List.foldl]
  exact lkExprIsGround_app
    (lkExprIsGround_app
      (lkExprIsGround_app
        (lkExprIsGround_app (lkExprIsGround_const_nil _) (lkExprIsGround_lit _))
        (lkExprIsGround_lit _))
      (lkExprIsGround_lit _))
    (lkExprIsGround_lit _)

theorem lkMkRunSafeLqb0WpApp_isGround (ns : LkAccelNames) (prog inBuf scrLen fuel : Nat)
    {h : LkExpr} (hg : lkExprIsGround h = true) :
    lkExprIsGround (lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h) = true := by
  unfold lkMkRunSafeLqb0WpApp lkMkAppSpine
  dsimp only [List.foldl]
  exact lkExprIsGround_app
    (lkExprIsGround_app
      (lkExprIsGround_app
        (lkExprIsGround_app
          (lkExprIsGround_app (lkExprIsGround_const_nil _) (lkExprIsGround_lit _))
          (lkExprIsGround_lit _))
        (lkExprIsGround_lit _))
      (lkExprIsGround_lit _))
    hg

theorem lkMkEvalWpLqb0App_isGround (ns : LkAccelNames) (prog inBuf scrLen : Nat)
    {h : LkExpr} (hg : lkExprIsGround h = true) :
    lkExprIsGround (lkMkEvalWpLqb0App ns prog inBuf scrLen h) = true := by
  unfold lkMkEvalWpLqb0App lkMkAppSpine
  dsimp only [List.foldl]
  exact lkExprIsGround_app
    (lkExprIsGround_app
      (lkExprIsGround_app
        (lkExprIsGround_app (lkExprIsGround_const_nil _) (lkExprIsGround_lit _))
        (lkExprIsGround_lit _))
      (lkExprIsGround_lit _))
    hg

theorem lkMkCallSafeType_isGround (ns : LkAccelNames) (prog inBuf scrLen : Nat) :
    lkExprIsGround (lkMkCallSafeType ns prog inBuf scrLen) = true := by
  unfold lkMkCallSafeType lkMkAppSpine
  dsimp only [List.foldl]
  exact lkExprIsGround_app
    (lkExprIsGround_app
      (lkExprIsGround_app (lkExprIsGround_const_nil _) (lkExprIsGround_lit _))
      (lkExprIsGround_lit _))
    (lkExprIsGround_lit _)

theorem lkMkCallSafeWithinType_isGround (ns : LkAccelNames) (prog inBuf scrLen fuel : Nat) :
    lkExprIsGround (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) = true := by
  unfold lkMkCallSafeWithinType lkMkAppSpine
  dsimp only [List.foldl]
  exact lkExprIsGround_app
    (lkExprIsGround_app
      (lkExprIsGround_app
        (lkExprIsGround_app (lkExprIsGround_const_nil _) (lkExprIsGround_lit _))
        (lkExprIsGround_lit _))
      (lkExprIsGround_lit _))
    (lkExprIsGround_lit _)

/-! ## 2. Local Contexts `lctx`, `LkHasType`, Transitive `LkExprClosedStd3`, & `LkEnvPinnedForLqb0`
-/

/-- The three standard Lean axioms (`<= std3`): `propext`, `Classical.choice`, `Quot.sound`. -/
@[expose] def lkStd3Axioms : List LkName :=
  [lkStrName1 "propext", lkStrName2 "Classical" "choice", lkStrName2 "Quot" "sound"]

/-- Pure predicate characterizing the exact three Lean 4 standard axioms (`<= std3`). -/
@[expose] def lkNameIsStd3Axiom (nm : LkName) : Prop :=
  nm = lkStrName1 "propext" ∨
  nm = lkStrName2 "Quot" "sound" ∨
  nm = lkStrName2 "Classical" "choice"

/-- Pure whitelist of the four Lean 4 quotient primitives (`Quot`, `Quot.mk`, `Quot.lift`,
`Quot.ind`). -/
@[expose] def lkNameIsQuotPrimitive (nm : LkName) : Prop :=
  nm = lkStrName1 "Quot" ∨
  nm = lkStrName2 "Quot" "mk" ∨
  nm = lkStrName2 "Quot" "lift" ∨
  nm = lkStrName2 "Quot" "ind"

/-- Arbitrary kernel local context mapping free-variable IDs to their assumed types
(explicitly including contradictory local contexts such as `[(x, False)]`). -/
abbrev LkLocalCtx : Type := List (LkName × LkExpr)

/-- Minimal faithful kernel typing judgment `LkHasType env lctx tm ty` over `Env.Spec.LkEnv`
and arbitrary local context `lctx`, capturing:
- local hypotheses (`fvar`),
- pure `False.elim` (0 axioms, `<= std3`, usable under contradictory `lctx = [(x, False)]`!),
- unverified non-`std3` axioms (restricted strictly to `¬ lkNameIsStd3Axiom axName`, NEVER
  firing on `propext`, `Quot.sound`, or `Classical.choice`!),
- `True.intro` (closed, empty `lctx`, `0` axioms!),
- definitional-equality conversion (`Env.Spec.LkDefEqRel env`),
- and pluggable sound ground derivations (`ext`). -/
inductive LkHasType (ext : LkEnv → LkExpr → LkExpr → Prop) (env : LkEnv) (lctx : LkLocalCtx) :
    LkExpr → LkExpr → Prop where
  | fvar {x : LkName} {ty : LkExpr} :
      (x, ty) ∈ lctx →
      LkHasType ext env lctx (.fvar x) ty
  | falseElim {p target : LkExpr} :
      LkHasType ext env lctx p (.const (lkStrName1 "False") []) →
      LkHasType ext env lctx
        (.app (.app (.const (lkStrName2 "False" "elim") [.zero]) target) p) target
  | unverifiedAx {axName : LkName} {target : LkExpr} {av : LkAxiomVal} :
      ¬ lkNameIsStd3Axiom axName →
      env.find? axName = some (.axInfo av) →
      LkHasType ext env lctx (.app (.const axName [.zero]) target) target
  | trueIntro :
      LkHasType ext env lctx (.const (lkStrName2 "True" "intro") []) (.const (lkStrName1 "True") [])
  | defEqConv {tm ty₁ ty₂ : LkExpr} :
      LkHasType ext env lctx tm ty₁ →
      LkDefEqRel env ty₁ ty₂ →
      LkHasType ext env lctx tm ty₂
  | extRule {tm ty : LkExpr} :
      ext env tm ty →
      LkHasType ext env lctx tm ty

/-- Single-source-of-truth equivalence between `Accel.CallSafe` and `Accel.CallSafeWithin`
(reused directly from `Accel/WpTrigger.lean`). -/
theorem callSafe_iff_exists_within (prog inBuf scrLen : Nat) :
    CallSafe prog inBuf scrLen ↔ ∃ fuel, CallSafeWithin prog inBuf scrLen fuel := by
  constructor
  · intro hsafe
    obtain ⟨out, _, fuel0, hok⟩ := runSafeLqb0_total hsafe
    refine ⟨fuel0, ?_⟩
    unfold CallSafeWithin
    rw [hok fuel0 (Nat.le_refl fuel0)]
    rfl
  · rintro ⟨_, hw⟩
    exact callSafeWithin_to_callSafe hw

/-- Canonical Lean 4 type shape of `propext` (`uvars = 0`, alpha-invariant over binder names &
binder infos): `∀ (_ _ : Prop), Iff #1 #0 → Eq.{1} Prop #2 #1`. -/
@[expose] def lkIsCanonPropextAxiom (av : LkAxiomVal) : Prop :=
  av.toConstantVal.name = lkStrName1 "propext" ∧
  av.toConstantVal.levelParams = [] ∧
  ∃ (n1 n2 n3 : LkName) (b1 b2 b3 : LkBinderInfo),
    av.toConstantVal.type =
      .forallE n1 (.sort .zero)
        (.forallE n2 (.sort .zero)
          (.forallE n3
            (lkMkAppSpine (.const (lkStrName1 "Iff") []) [.bvar 1, .bvar 0])
            (lkMkAppSpine (.const (lkStrName1 "Eq") [.succ .zero])
              [.sort .zero, .bvar 2, .bvar 1]) b3) b2) b1

/-- Canonical Lean 4 type shape of `Quot.sound` (`uvars = 1`, accepting BOTH Lean 4.38
`Eq.{max 1 u}` and Lean 4.37 `Eq.{u}`, alpha-invariant over binder names & infos):
`∀ {α : Sort u} {r : α → α → Prop} {a b : α}, r a b →
  Eq.{u_eq} (Quot.{u} α r) (Quot.mk.{u} α r a) (Quot.mk.{u} α r b)`. -/
@[expose] def lkIsCanonQuotSoundAxiom (av : LkAxiomVal) : Prop :=
  av.toConstantVal.name = lkStrName2 "Quot" "sound" ∧
  ∃ (u n1 n2 n3 n4 n5 nr1 nr2 : LkName)
    (b1 b2 b3 b4 b5 br1 br2 : LkBinderInfo) (eqLvl : LkLevel),
    av.toConstantVal.levelParams = [u] ∧
    (eqLvl = .max (.succ .zero) (.param u) ∨ eqLvl = .param u) ∧
    let rTy := .forallE nr1 (.bvar 0) (.forallE nr2 (.bvar 1) (.sort .zero) br2) br1
    let qTy := lkMkAppSpine (.const (lkStrName1 "Quot") [.param u]) [.bvar 4, .bvar 3]
    let mkA := lkMkAppSpine (.const (lkStrName2 "Quot" "mk") [.param u])
      [.bvar 4, .bvar 3, .bvar 2]
    let mkB := lkMkAppSpine (.const (lkStrName2 "Quot" "mk") [.param u])
      [.bvar 4, .bvar 3, .bvar 1]
    av.toConstantVal.type =
      .forallE n1 (.sort (.param u))
        (.forallE n2 rTy
          (.forallE n3 (.bvar 1)
            (.forallE n4 (.bvar 2)
              (.forallE n5 (lkMkAppSpine (.bvar 2) [.bvar 1, .bvar 0])
                (lkMkAppSpine (.const (lkStrName1 "Eq") [eqLvl]) [qTy, mkA, mkB]) b5)
              b4) b3) b2) b1

/-- Canonical Lean 4 type shape of `Classical.choice` (`uvars = 1`, alpha-invariant over binder
names & infos): `∀ {α : Sort u}, Nonempty.{u} α → α`. -/
@[expose] def lkIsCanonClassicalChoiceAxiom (av : LkAxiomVal) : Prop :=
  av.toConstantVal.name = lkStrName2 "Classical" "choice" ∧
  ∃ (u n1 n2 : LkName) (b1 b2 : LkBinderInfo),
    av.toConstantVal.levelParams = [u] ∧
    av.toConstantVal.type =
      .forallE n1 (.sort (.param u))
        (.forallE n2 (.app (.const (lkStrName1 "Nonempty") [.param u]) (.bvar 0))
          (.bvar 1) b2) b1

/-- Exact canonical `<= std3` axiom check (`propext`, `Quot.sound`, `Classical.choice`):
rejects BOTH non-`std3` names AND spoofed types such as `axiom propext : ∀ p : Prop, p`! -/
@[expose] def lkIsCanonStd3Axiom (nm : LkName) (av : LkAxiomVal) : Prop :=
  av.isUnsafe = false ∧
  ((nm = lkStrName1 "propext" ∧ lkIsCanonPropextAxiom av) ∨
   (nm = lkStrName2 "Quot" "sound" ∧ lkIsCanonQuotSoundAxiom av) ∨
   (nm = lkStrName2 "Classical" "choice" ∧ lkIsCanonClassicalChoiceAxiom av))

/-- Canonical primitive `Quot` name/kind match (`Quot`→`.type`, `Quot.mk`→`.ctor`,
`Quot.lift`→`.lift`, `Quot.ind`→`.ind`). -/
@[expose] def lkQuotNameMatchesKind (nm : LkName) (k : LkQuotKind) : Prop :=
  (nm = lkStrName1 "Quot" ∧ k = .type) ∨
  (nm = lkStrName2 "Quot" "mk" ∧ k = .ctor) ∨
  (nm = lkStrName2 "Quot" "lift" ∧ k = .lift) ∨
  (nm = lkStrName2 "Quot" "ind" ∧ k = .ind)

theorem lkQuotNameMatchesKind.to_isQuotPrimitive {nm : LkName} {k : LkQuotKind}
    (h : lkQuotNameMatchesKind nm k) : lkNameIsQuotPrimitive nm := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem lkIsCanonStd3Axiom.to_nameIsStd3 {nm : LkName} {av : LkAxiomVal}
    (h : lkIsCanonStd3Axiom nm av) : lkNameIsStd3Axiom nm := by
  rcases h.2 with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

/-- Single-declaration safety predicate hardened against `TCB-P0-1` (spoofed `std3` axiom types
and shadowed `def Quot := α`):
- `.axInfo`: non-unsafe AND exact canonical `(name, levelParams, type)` of `propext`,
  `Quot.sound`, or `Classical.choice`,
- `.defnInfo`: `safety = .safeDef` AND not shadowing `{Quot, Quot.mk, Quot.lift, Quot.ind}`,
- `.thmInfo`: safe (body walked transitively below) AND not shadowing `Quot*`,
- `.opaqueInfo`: **REJECTED** (`False`!),
- `.quotInfo`: whitelisted strictly to `{Quot, Quot.mk, Quot.lift, Quot.ind}` with matching
  `QuotVal.kind`,
- `.inductInfo`/`.ctorInfo`/`.recInfo`: `isUnsafe = false` AND not shadowing `Quot*`. -/
@[expose] def lkConstInfoIsSafeDecl (nm : LkName) : LkConstInfo → Prop
  | .axInfo av =>
      lkIsCanonStd3Axiom nm av ∧ ¬ lkNameIsQuotPrimitive nm
  | .defnInfo dv =>
      dv.safety = .safeDef ∧
      ¬ lkNameIsQuotPrimitive nm ∧ ¬ lkNameIsQuotPrimitive dv.toConstantVal.name
  | .thmInfo tv =>
      ¬ lkNameIsQuotPrimitive nm ∧ ¬ lkNameIsQuotPrimitive tv.toConstantVal.name
  | .opaqueInfo _ => False
  | .quotInfo qv =>
      lkQuotNameMatchesKind qv.toConstantVal.name qv.kind ∧
      lkQuotNameMatchesKind nm qv.kind
  | .inductInfo iv =>
      iv.isUnsafe = false ∧
      ¬ lkNameIsQuotPrimitive nm ∧ ¬ lkNameIsQuotPrimitive iv.toConstantVal.name
  | .ctorInfo cv =>
      cv.isUnsafe = false ∧
      ¬ lkNameIsQuotPrimitive nm ∧ ¬ lkNameIsQuotPrimitive cv.toConstantVal.name
  | .recInfo rv =>
      rv.isUnsafe = false ∧
      ¬ lkNameIsQuotPrimitive nm ∧ ¬ lkNameIsQuotPrimitive rv.toConstantVal.name

/-- All constant names syntactically referenced in `e` (including `Expr.proj.typeName`!). -/
@[expose] def lkExprConsts : LkExpr → List LkName
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => []
  | .const nm _ => [nm]
  | .app f a => lkExprConsts f ++ lkExprConsts a
  | .lam _ ty body _ | .forallE _ ty body _ => lkExprConsts ty ++ lkExprConsts body
  | .letE _ ty val body _ => lkExprConsts ty ++ lkExprConsts val ++ lkExprConsts body
  | .mdata _ inner => lkExprConsts inner
  | .proj typeName _ inner => typeName :: lkExprConsts inner

/-- All child expressions stored inside a declaration `ci` (type, value, and recursor rule RHSs). -/
@[expose] def lkConstInfoDeclExprs : LkConstInfo → List LkExpr
  | .axInfo av => [av.toConstantVal.type]
  | .defnInfo dv => [dv.toConstantVal.type, dv.value]
  | .thmInfo tv => [tv.toConstantVal.type, tv.value]
  | .opaqueInfo ov => [ov.toConstantVal.type, ov.value]
  | .quotInfo qv => [qv.toConstantVal.type]
  | .inductInfo iv => [iv.toConstantVal.type]
  | .ctorInfo cv => [cv.toConstantVal.type]
  | .recInfo rv => rv.toConstantVal.type :: rv.rules.map LkRecursorRule.rhs

/-- All direct constant-name dependencies stored inside a declaration `ci` (`all`, `ctors`,
`induct`, `rules[].ctor`). -/
@[expose] def lkConstInfoDirectNames : LkConstInfo → List LkName
  | .axInfo _ => []
  | .defnInfo dv => dv.all
  | .thmInfo tv => tv.all
  | .opaqueInfo ov => ov.all
  | .quotInfo _ => []
  | .inductInfo iv => iv.ctors ++ iv.all
  | .ctorInfo cv => [cv.induct]
  | .recInfo rv => rv.all ++ rv.rules.map LkRecursorRule.ctor

/-- Single-step constant dependency in `LkEnv`. -/
@[expose] def LkConstStep (env : LkEnv) (nm nm' : LkName) : Prop :=
  ∃ ci : LkConstInfo,
    env.find? nm = some ci ∧
    (nm' ∈ lkConstInfoDirectNames ci ∨
     ∃ e ∈ lkConstInfoDeclExprs ci, nm' ∈ lkExprConsts e)

/-- Reflexive-transitive closure of constant dependencies in `LkEnv`. -/
inductive LkConstReach (env : LkEnv) : LkName → LkName → Prop where
  | refl (nm : LkName) : LkConstReach env nm nm
  | step {a b c : LkName} :
      LkConstStep env a b → LkConstReach env b c → LkConstReach env a c

/-- Constant `nm` is transitively reachable from `e` in `env`. -/
@[expose] def LkExprReachesConst (env : LkEnv) (e : LkExpr) (nm : LkName) : Prop :=
  ∃ nm0 ∈ lkExprConsts e, LkConstReach env nm0 nm

/-- Every universe parameter `Level.param p` occurring in `u` belongs to `lparams`
(and no `Level.mvar` occurs), matching upstream `type_checker::check_level` / `get_undef_param`. -/
@[expose] def lkLevelParamsScoped (lparams : List LkName) : LkLevel → Bool
  | .zero => true
  | .succ u => lkLevelParamsScoped lparams u
  | .max u v | .imax u v => lkLevelParamsScoped lparams u && lkLevelParamsScoped lparams v
  | .param p => lparams.contains p
  | .mvar _ => false

/-- Every universe parameter occurring in `e` belongs to `lparams` (and no `Level.mvar` occurs). -/
@[expose] def lkExprLevelParamsScoped (lparams : List LkName) : LkExpr → Bool
  | .bvar _ | .fvar _ | .mvar _ | .lit _ => true
  | .sort u => lkLevelParamsScoped lparams u
  | .const _ us => us.all (lkLevelParamsScoped lparams)
  | .app f a => lkExprLevelParamsScoped lparams f && lkExprLevelParamsScoped lparams a
  | .lam _ ty body _ | .forallE _ ty body _ =>
      lkExprLevelParamsScoped lparams ty && lkExprLevelParamsScoped lparams body
  | .letE _ ty val body _ =>
      lkExprLevelParamsScoped lparams ty && lkExprLevelParamsScoped lparams val &&
      lkExprLevelParamsScoped lparams body
  | .mdata _ inner | .proj _ _ inner => lkExprLevelParamsScoped lparams inner

/-- `levelParams`-scoped closedness for a declaration expression `e` under `lparams`:
no `fvar`, no `expr`/`level` metavars, `looseBVarRange == 0`, AND every `Level.param p`
appearing in `e` satisfies `p ∈ lparams` (matching upstream `type_checker.cpp:85-91` and
`ProofGate.lean:556`), allowing universe-polymorphic library declarations (`Eq.{u}`,
`Exists.{u}`, `Prod.{u,v}`, `False.elim.{u}`) while still rejecting unbound params, mvars,
fvars, and loose bvars! -/
@[expose] def lkExprClosedInLParams (lparams : List LkName) (e : LkExpr) : Bool :=
  !e.structHasFVar && !e.structHasExprMVar && !e.structHasLevelMVar &&
    e.structLooseBVarRange == 0 && lkExprLevelParamsScoped lparams e

theorem lkLevelParamsScoped_of_no_param_no_mvar (lparams : List LkName) :
    ∀ u : LkLevel, u.structHasMVar = false → u.structHasParam = false →
      lkLevelParamsScoped lparams u = true
  | .zero, _, _ => rfl
  | .succ u, hm, hp => lkLevelParamsScoped_of_no_param_no_mvar lparams u hm hp
  | .max u v, hm, hp => by
    simp only [LkLevel.structHasMVar, LkLevel.structHasParam, Bool.or_eq_false_iff] at hm hp
    simp [lkLevelParamsScoped, lkLevelParamsScoped_of_no_param_no_mvar lparams u hm.1 hp.1,
      lkLevelParamsScoped_of_no_param_no_mvar lparams v hm.2 hp.2]
  | .imax u v, hm, hp => by
    simp only [LkLevel.structHasMVar, LkLevel.structHasParam, Bool.or_eq_false_iff] at hm hp
    simp [lkLevelParamsScoped, lkLevelParamsScoped_of_no_param_no_mvar lparams u hm.1 hp.1,
      lkLevelParamsScoped_of_no_param_no_mvar lparams v hm.2 hp.2]
  | .param _, _, hp => by simp [LkLevel.structHasParam] at hp
  | .mvar _, hm, _ => by simp [LkLevel.structHasMVar] at hm

private theorem lkLevelParamsScoped_nil_no_param :
    ∀ u : LkLevel, lkLevelParamsScoped [] u = true → u.structHasParam = false
  | .zero, _ => rfl
  | .succ u, h => lkLevelParamsScoped_nil_no_param u h
  | .max u v, h => by
    simp only [lkLevelParamsScoped, Bool.and_eq_true] at h
    simp [LkLevel.structHasParam, lkLevelParamsScoped_nil_no_param u h.1,
      lkLevelParamsScoped_nil_no_param v h.2]
  | .imax u v, h => by
    simp only [lkLevelParamsScoped, Bool.and_eq_true] at h
    simp [LkLevel.structHasParam, lkLevelParamsScoped_nil_no_param u h.1,
      lkLevelParamsScoped_nil_no_param v h.2]
  | .param _, h => by simp [lkLevelParamsScoped] at h
  | .mvar _, h => by simp [lkLevelParamsScoped] at h

theorem lkExprLevelParamsScoped_of_no_param_no_mvar (lparams : List LkName) :
    ∀ e : LkExpr, e.structHasLevelMVar = false → e.structHasLevelParam = false →
      lkExprLevelParamsScoped lparams e = true
  | .bvar _, _, _ | .fvar _, _, _ | .mvar _, _, _ | .lit _, _, _ => rfl
  | .sort u, hm, hp => lkLevelParamsScoped_of_no_param_no_mvar lparams u hm hp
  | .const _ us, hm, hp => by
    simp only [LkExpr.structHasLevelMVar, LkExpr.structHasLevelParam, List.any_eq_false] at hm hp
    simp only [lkExprLevelParamsScoped, List.all_eq_true]
    intro u hu
    exact lkLevelParamsScoped_of_no_param_no_mvar lparams u
      (Bool.eq_false_iff.mpr (hm u hu)) (Bool.eq_false_iff.mpr (hp u hu))
  | .app f a, hm, hp => by
    simp only [LkExpr.structHasLevelMVar, LkExpr.structHasLevelParam, Bool.or_eq_false_iff] at hm hp
    simp [lkExprLevelParamsScoped,
      lkExprLevelParamsScoped_of_no_param_no_mvar lparams f hm.1 hp.1,
      lkExprLevelParamsScoped_of_no_param_no_mvar lparams a hm.2 hp.2]
  | .lam _ ty body _, hm, hp | .forallE _ ty body _, hm, hp => by
    simp only [LkExpr.structHasLevelMVar, LkExpr.structHasLevelParam, Bool.or_eq_false_iff] at hm hp
    simp [lkExprLevelParamsScoped,
      lkExprLevelParamsScoped_of_no_param_no_mvar lparams ty hm.1 hp.1,
      lkExprLevelParamsScoped_of_no_param_no_mvar lparams body hm.2 hp.2]
  | .letE _ ty val body _, hm, hp => by
    simp only [LkExpr.structHasLevelMVar, LkExpr.structHasLevelParam, Bool.or_eq_false_iff] at hm hp
    simp [lkExprLevelParamsScoped,
      lkExprLevelParamsScoped_of_no_param_no_mvar lparams ty hm.1.1 hp.1.1,
      lkExprLevelParamsScoped_of_no_param_no_mvar lparams val hm.1.2 hp.1.2,
      lkExprLevelParamsScoped_of_no_param_no_mvar lparams body hm.2 hp.2]
  | .mdata _ inner, hm, hp | .proj _ _ inner, hm, hp =>
    lkExprLevelParamsScoped_of_no_param_no_mvar lparams inner hm hp

private theorem lkExprLevelParamsScoped_nil_no_param :
    ∀ e : LkExpr, lkExprLevelParamsScoped [] e = true → e.structHasLevelParam = false
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .lit _, _ => rfl
  | .sort u, h => lkLevelParamsScoped_nil_no_param u h
  | .const _ us, h => by
    simp only [lkExprLevelParamsScoped, List.all_eq_true] at h
    simp only [LkExpr.structHasLevelParam, List.any_eq_false]
    intro u hu htrue
    have hf := lkLevelParamsScoped_nil_no_param u (h u hu)
    rw [hf] at htrue; cases htrue
  | .app f a, h => by
    simp only [lkExprLevelParamsScoped, Bool.and_eq_true] at h
    simp [LkExpr.structHasLevelParam, lkExprLevelParamsScoped_nil_no_param f h.1,
      lkExprLevelParamsScoped_nil_no_param a h.2]
  | .lam _ ty body _, h | .forallE _ ty body _, h => by
    simp only [lkExprLevelParamsScoped, Bool.and_eq_true] at h
    simp [LkExpr.structHasLevelParam, lkExprLevelParamsScoped_nil_no_param ty h.1,
      lkExprLevelParamsScoped_nil_no_param body h.2]
  | .letE _ ty val body _, h => by
    simp only [lkExprLevelParamsScoped, Bool.and_eq_true] at h
    simp [LkExpr.structHasLevelParam, lkExprLevelParamsScoped_nil_no_param ty h.1.1,
      lkExprLevelParamsScoped_nil_no_param val h.1.2,
      lkExprLevelParamsScoped_nil_no_param body h.2]
  | .mdata _ inner, h | .proj _ _ inner, h =>
    lkExprLevelParamsScoped_nil_no_param inner h

theorem lkExprClosedInLParams_of_isGround (lparams : List LkName) {e : LkExpr}
    (hg : lkExprIsGround e = true) : lkExprClosedInLParams lparams e = true := by
  unfold lkExprIsGround at hg
  unfold lkExprClosedInLParams
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hg ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hg
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, lkExprLevelParamsScoped_of_no_param_no_mvar lparams e h3 h4⟩

theorem lkExprClosedInLParams_nil_iff_isGround (e : LkExpr) :
    lkExprClosedInLParams [] e = true ↔ lkExprIsGround e = true := by
  constructor
  · intro h
    unfold lkExprClosedInLParams at h
    unfold lkExprIsGround
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, hsc⟩ := h
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, lkExprLevelParamsScoped_nil_no_param e hsc⟩, h5⟩
  · exact lkExprClosedInLParams_of_isGround []

/-- Declaration `nm` exists in `env`, satisfies `lkConstInfoIsSafeDecl nm ci` (rejecting
`.opaqueInfo`, `partial`, `unsafe`, non-`std3` axioms, and non-primitive `.quotInfo`), and has
`ci.levelParams`-scoped closed child expressions (`type`, `value`, `rules[].rhs`) — permitting
universe-polymorphic declarations (`Eq.{u}`, `Exists.{u}`, `Prod.{u,v}`, `False.elim.{u}`) while
rejecting unbound `Level.param`s, metavars, fvars, and loose bvars. -/
@[expose] def LkConstSafeStd3 (env : LkEnv) (nm : LkName) : Prop :=
  ∃ ci : LkConstInfo,
    env.find? nm = some ci ∧
    lkConstInfoIsSafeDecl nm ci ∧
    (∀ e ∈ lkConstInfoDeclExprs ci, lkExprClosedInLParams ci.levelParams e = true)

/-- **Master Transitive Proof-Gate Closedness & `<= std3` Hygiene Predicate (`LkExprClosedStd3`):**
`e` is ground (no loose bvars, `fvar`, `mvar`, or level params) AND every transitively reachable
constant `nm` (walking `Expr.const`, `Expr.proj.typeName`, `defn.{type,value,all}`,
`thm.{type,value,all}`, `induct.{type,ctors,all}`, `ctor.{type,induct}`, and
`rec.{type,all,rules[].{ctor,rhs}}`) satisfies `LkConstSafeStd3 env nm`! -/
@[expose] def LkExprClosedStd3 (env : LkEnv) (e : LkExpr) : Prop :=
  lkExprIsGround e = true ∧
  ∀ nm : LkName, LkExprReachesConst env e nm → LkConstSafeStd3 env nm

/-- Honest well-typed 4-lambda body
`fun p i s f => @Eq.{1} Bool (@Res.isOk (Prod.{0, 0} Nat Nat) (runSafeLqb0 p i s f)) Bool.true`
representing `Accel.CallSafeWithin` in `LkEnv`. -/
@[expose] def lkCallSafeWithinBody (ns : LkAccelNames) : LkExpr :=
  let natTy := LkExpr.const ns.natName []
  let boolTy := LkExpr.const (lkStrName1 "Bool") []
  let prodNatNat := .app (.app (.const ns.prodName [.zero, .zero]) natTy) natTy
  let call := lkMkAppSpine (.const ns.runSafeLqb0Name []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]
  let isOk := .app (.app (.const (lkStrName2 "Res" "isOk") []) prodNatNat) call
  let eqApp :=
    .app (.app (.app (.const (lkStrName1 "Eq") [.succ .zero]) boolTy) isOk)
      (.const (lkStrName2 "Bool" "true") [])
  .lam (lkStrName1 "p") natTy
    (.lam (lkStrName1 "i") natTy
      (.lam (lkStrName1 "s") natTy
        (.lam (lkStrName1 "f") natTy eqApp .default) .default) .default) .default

/-- Honest well-typed 3-lambda body
`fun p i s => @Exists.{1} Nat (fun f : Nat => CallSafeWithin p i s f)`
representing `Accel.CallSafe` in `LkEnv`. -/
@[expose] def lkCallSafeBody (ns : LkAccelNames) : LkExpr :=
  let natTy := LkExpr.const ns.natName []
  let within := lkMkAppSpine (.const ns.callSafeWithinName []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]
  let exBody := .app (.app (.const (lkStrName1 "Exists") [.succ .zero]) natTy)
    (.lam (lkStrName1 "f") natTy within .default)
  .lam (lkStrName1 "p") natTy
    (.lam (lkStrName1 "i") natTy
      (.lam (lkStrName1 "s") natTy exBody .default) .default) .default

/-- Ground `LkExpr` application `@Res.isOk (Prod.{0, 0} Nat Nat) (runSafeLqb0 p i s f)`. -/
@[expose] def lkMkResIsOkRunApp (ns : LkAccelNames) (prog inBuf scrLen fuel : Nat) : LkExpr :=
  let natTy := LkExpr.const ns.natName []
  let prodNatNat := .app (.app (.const ns.prodName [.zero, .zero]) natTy) natTy
  .app (.app (.const (lkStrName2 "Res" "isOk") []) prodNatNat)
    (lkMkRunSafeLqb0App ns prog inBuf scrLen fuel)

/-- High-fidelity `Env/Spec.lean` environment-pinning contract (`LkEnvPinnedForLqb0`):
`env` pins `runSafeLqb0`, `runSafeLqb0Wp`, `evalWpLqb0`, **`CallSafeWithin`**, **`CallSafe`**,
**`Quot` / `Quot.mk` / `Quot.lift` / `Quot.ind`** (must be `.quotInfo`, NOT `defnInfo`!),
**`Res.isOk`** (forbidding shadowed `def Res.isOk := fun _ _ => Bool.true`!), **`Eq`**,
**`Bool`**, and **`Nat`** consistently with `Accel.runSafeLqb0`, `Accel.CallSafeWithin`,
`Accel.CallSafe`, and `Accel.evalFuelFree` under exact unmodified `Env.Spec.LkWhnfRel env` and
`Env.Spec.LkDefEqRel env`! -/
structure LkEnvPinnedForLqb0 (ns : LkAccelNames) (env : LkEnv) : Prop where
  runSafeLqb0_reduces :
    ∀ (prog inBuf scrLen fuel rc outBuf : Nat),
      runSafeLqb0 prog inBuf scrLen fuel = .ok (rc, outBuf) →
      LkWhnfRel env (lkMkRunSafeLqb0App ns prog inBuf scrLen fuel)
        (lkMkResOkPairExpr ns rc outBuf)
  runSafeLqb0Wp_reduces :
    ∀ (prog inBuf scrLen fuel rc outBuf : Nat) (h : LkExpr),
      lkExprIsGround h = true →
      runSafeLqb0 prog inBuf scrLen fuel = .ok (rc, outBuf) →
      LkWhnfRel env (lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h)
        (lkMkResOkPairExpr ns rc outBuf)
  evalWpLqb0_defEq :
    ∀ (prog inBuf scrLen : Nat)
      (hPow : ∃ e, (runSafeLqb0 prog inBuf scrLen (2 ^ e)).isOk) (h : LkExpr),
      lkExprIsGround h = true →
      LkDefEqRel env (lkMkEvalWpLqb0App ns prog inBuf scrLen h)
        (lkMkPairNatExpr ns (evalFuelFree prog inBuf scrLen hPow).1
          (evalFuelFree prog inBuf scrLen hPow).2)
  callSafeWithin_pinned :
    ∃ dv : LkDefinitionVal,
      env.findDefn? ns.callSafeWithinName = some dv ∧
      dv.safety = .safeDef ∧
      dv.toConstantVal.levelParams = [] ∧
      dv.value = lkCallSafeWithinBody ns
  callSafeWithin_not_true_of_unsafe :
    ∀ (prog inBuf scrLen fuel : Nat),
      ¬ CallSafeWithin prog inBuf scrLen fuel →
      ¬ LkDefEqRel env (lkMkCallSafeWithinType ns prog inBuf scrLen fuel)
          (.const (lkStrName1 "True") [])
  callSafe_pinned :
    ∃ dv : LkDefinitionVal,
      env.findDefn? ns.callSafeName = some dv ∧
      dv.safety = .safeDef ∧
      dv.toConstantVal.levelParams = [] ∧
      dv.value = lkCallSafeBody ns
  callSafe_not_true_of_unsafe :
    ∀ (prog inBuf scrLen : Nat),
      ¬ CallSafe prog inBuf scrLen →
      ¬ LkDefEqRel env (lkMkCallSafeType ns prog inBuf scrLen)
          (.const (lkStrName1 "True") [])
  quot_init : env.quotInit = true
  quot_primitives_pinned :
    ∀ (nm : LkName) (k : LkQuotKind),
      lkQuotNameMatchesKind nm k →
      ∃ qv : LkQuotVal,
        env.find? nm = some (.quotInfo qv) ∧
        qv.toConstantVal.name = nm ∧
        qv.kind = k
  eq_induct_pinned :
    ∃ iv : LkInductiveVal,
      env.find? (lkStrName1 "Eq") = some (.inductInfo iv) ∧
      iv.isUnsafe = false ∧
      iv.ctors = [lkStrName2 "Eq" "refl"]
  bool_induct_pinned :
    ∃ iv : LkInductiveVal,
      env.find? (lkStrName1 "Bool") = some (.inductInfo iv) ∧
      iv.isUnsafe = false ∧
      iv.ctors = [lkStrName2 "Bool" "false", lkStrName2 "Bool" "true"]
  nat_induct_pinned :
    ∃ iv : LkInductiveVal,
      env.find? ns.natName = some (.inductInfo iv) ∧
      iv.isUnsafe = false ∧
      iv.ctors = [lkStrName2 "Nat" "zero", lkStrName2 "Nat" "succ"]
  res_isOk_pinned :
    ∃ dv : LkDefinitionVal,
      env.findDefn? (lkStrName2 "Res" "isOk") = some dv ∧
      dv.safety = .safeDef
  res_isOk_not_true_of_unsafe :
    ∀ (prog inBuf scrLen fuel : Nat),
      ¬ CallSafeWithin prog inBuf scrLen fuel →
      ¬ LkDefEqRel env (lkMkResIsOkRunApp ns prog inBuf scrLen fuel)
          (.const (lkStrName2 "Bool" "true") [])

/-- Transparent well-typed 5-lambda body
`fun p i s f (h : CallSafeWithin p i s f) => runSafeLqb0 p i s f` for `runSafeLqb0Wp`. -/
@[expose] def lkRunSafeLqb0WpWrapperBody (ns : LkAccelNames) : LkExpr :=
  let natTy := LkExpr.const ns.natName []
  let hTy := lkMkAppSpine (.const ns.callSafeWithinName []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]
  let body := lkMkAppSpine (.const ns.runSafeLqb0Name []) [.bvar 4, .bvar 3, .bvar 2, .bvar 1]
  .lam (lkStrName1 "p") natTy
    (.lam (lkStrName1 "i") natTy
      (.lam (lkStrName1 "s") natTy
        (.lam (lkStrName1 "f") natTy
          (.lam (lkStrName1 "h") hTy body .default) .default) .default) .default) .default

/-- Exact `Env.Spec.LkWhnfRel` unfolding lemma: if `env` binds `ns.runSafeLqb0WpName` to the
transparent 5-lambda wrapper `lkRunSafeLqb0WpWrapperBody`, then `lkMkRunSafeLqb0WpApp` reduces
in two exact `Env.Spec.LkWhnfStep` steps (`delta` + `betaMany`) to `lkMkRunSafeLqb0App`! -/
theorem lkWhnfRel_runSafeLqb0Wp_of_defn (ns : LkAccelNames) (env : LkEnv)
    (dv : LkDefinitionVal)
    (hfind : env.findDefn? ns.runSafeLqb0WpName = some dv)
    (hlps : dv.toConstantVal.levelParams = [])
    (hval : dv.value = lkRunSafeLqb0WpWrapperBody ns)
    (prog inBuf scrLen fuel : Nat) (h : LkExpr) :
    LkWhnfRel env (lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h)
      (lkMkRunSafeLqb0App ns prog inBuf scrLen fuel) := by
  let args : List LkExpr :=
    [.lit (.natVal prog), .lit (.natVal inBuf), .lit (.natVal scrLen), .lit (.natVal fuel), h]
  have hsp : lkAppSpine (lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h) =
      (.const ns.runSafeLqb0WpName [], args) := rfl
  have hdelta : lkUnfoldDefnPure env (lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h) =
      some (lkMkAppSpine (lkRunSafeLqb0WpWrapperBody ns) args) := by
    unfold lkUnfoldDefnPure
    rw [hsp]
    dsimp only
    rw [hfind]
    dsimp only
    rw [hlps, hval]
    rfl
  let spine := lkMkAppSpine (.const ns.runSafeLqb0Name []) [.bvar 4, .bvar 3, .bvar 2, .bvar 1]
  have hpeel : lkPeelLams args.length (lkRunSafeLqb0WpWrapperBody ns) = (5, spine) := by
    rfl
  have hbeta :
      LkWhnfStep env (lkMkAppSpine (lkRunSafeLqb0WpWrapperBody ns) args)
        (lkMkAppSpine (spine.instantiatePure 0 (args.take 5) true) (args.drop 5)) :=
    .betaMany (lkRunSafeLqb0WpWrapperBody ns) _ args 5 (by decide) (Nat.le_refl 5) hpeel
  have heq :
      lkMkAppSpine (spine.instantiatePure 0 (args.take 5) true) (args.drop 5) =
      lkMkRunSafeLqb0App ns prog inBuf scrLen fuel := by
    rfl
  rw [heq] at hbeta
  exact .step (.delta _ _ hdelta) (.step hbeta (.refl _))

/-- Explicit, transparent meta-theoretic soundness boundary (`<= std3`, ZERO extra axioms!)
for an empty-`lctx` kernel proof gate `gate env h ty`:
accepting a closed `std3`-clean proof term `h` in a pinned `env` at type `CallSafeWithin` /
`CallSafe` implies the corresponding semantic `Accel` safety predicate holds. -/
structure LkKernelStd3Sound (ns : LkAccelNames) (env : LkEnv)
    (gate : LkExpr → LkExpr → Prop) : Prop where
  gate_closedStd3 : ∀ h ty, gate h ty → LkExprClosedStd3 env h
  sound_within :
    ∀ (prog inBuf scrLen fuel : Nat) (h : LkExpr),
      gate h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) →
      CallSafeWithin prog inBuf scrLen fuel
  sound_safe :
    ∀ (prog inBuf scrLen : Nat) (h : LkExpr),
      gate h (lkMkCallSafeType ns prog inBuf scrLen) →
      CallSafe prog inBuf scrLen

/-! ## 3. Top-Level Arbitrary-`lctx` Soundness Spec (`LkWhnfAccelTopSpec`) & Bridge Theorems -/

/-- Abstract interface of an accelerated kernel reducer for mutation testing and end-to-end
soundness over arbitrary `(env, lctx, delta)` (`delta = true` for `whnf`, `delta = false` for
δ-free `whnf_core` / `cheap_rec` / `cheap_proj`). -/
structure LkAccelKernelModel where
  /-- Pinned acceleration symbol names associated with this kernel model. -/
  ns               : LkAccelNames := {}
  /-- Holds when reducing `e` in `(env, lctx, delta)` invokes zero-SFI Mode-V native execution
  on `(prog, inBuf, scrLen)`. -/
  dispatchesNative : LkEnv → LkLocalCtx → Bool → LkExpr → Nat → Nat → Nat → Prop
  /-- Holds when reducing `e` in `(env, lctx, delta)` returns accelerated WHNF reduct `e'`. -/
  reducesTo        : LkEnv → LkLocalCtx → Bool → LkExpr → LkExpr → Prop

/-- **Top-Level Arbitrary-`lctx` Kernel Correctness Specification (`LkWhnfAccelTopSpec`):**
Universally quantified over ALL environments `env : LkEnv`, ALL local contexts
`lctx : LkLocalCtx` (explicitly including contradictory `lctx = [(x, False)]`!), and ALL
δ-unfolding modes `delta : Bool` (`true` for `whnf`, `false` for δ-free `whnf_core`):
1. **`native_only_when_callSafe`**: zero-SFI native execution is NEVER invoked unless
   `delta = true`, `lkExprIsGround e = true` (no open terms!), AND `CallSafe prog inBuf scrLen`!
2. **`whnf_core_no_dispatch`**: native execution NEVER fires in δ-free `whnf_core`
   (`delta = false`)!
3. **`reduces_sound`**: every accelerated reduct `e'` occurs only when `delta = true` and is a
   ground reduct in **EXACT unmodified `Env.Spec.LkWhnfRel env`** and **`Env.Spec.LkDefEqRel env`**!
4. **`reduces_det`**: accelerated reduction is functionally deterministic (`e₁ = e₂`)!
5. **`reduces_evalFuelFree`**: any accelerated reduction of a 5-arg `runSafeLqb0Wp` trigger
   equals the unique fuel-free `evalFuelFree` result! -/
structure LkWhnfAccelTopSpec (K : LkAccelKernelModel) : Prop where
  native_only_when_callSafe :
    ∀ (env : LkEnv) (lctx : LkLocalCtx) (delta : Bool) (e : LkExpr)
      (prog inBuf scrLen : Nat),
      K.dispatchesNative env lctx delta e prog inBuf scrLen →
      delta = true ∧ lkExprIsGround e = true ∧ CallSafe prog inBuf scrLen
  whnf_core_no_dispatch :
    ∀ (env : LkEnv) (lctx : LkLocalCtx) (e : LkExpr) (prog inBuf scrLen : Nat),
      ¬ K.dispatchesNative env lctx false e prog inBuf scrLen
  reduces_sound :
    ∀ (env : LkEnv) (lctx : LkLocalCtx) (delta : Bool) (e e' : LkExpr),
      K.reducesTo env lctx delta e e' →
      delta = true ∧
      LkWhnfRel env e e' ∧ LkDefEqRel env e e' ∧
      lkExprIsGround e = true ∧ lkExprIsGround e' = true
  reduces_det :
    ∀ (env : LkEnv) (lctx : LkLocalCtx) (delta : Bool) (e e₁ e₂ : LkExpr),
      K.reducesTo env lctx delta e e₁ →
      K.reducesTo env lctx delta e e₂ →
      e₁ = e₂
  reduces_evalFuelFree :
    ∀ (env : LkEnv) (lctx : LkLocalCtx) (delta : Bool)
      (prog inBuf scrLen fuel : Nat) (h e' : LkExpr),
      K.reducesTo env lctx delta (lkMkRunSafeLqb0WpApp K.ns prog inBuf scrLen fuel h) e' →
      ∃ (hSafe : CallSafe prog inBuf scrLen),
        let hPow := (callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hSafe
        let res := evalFuelFree prog inBuf scrLen hPow
        e' = lkMkResOkPairExpr K.ns res.1 res.2

/-- **Master `SoundInterp` → `Env.Spec.LkWhnfRel` / `LkDefEqRel` Soundness Bridge (`<= std3`):**
Given `LkEnvPinnedForLqb0 ns env`, `LkKernelStd3Sound ns env gate`, ANY fuel-free `SoundInterp`
`I` (in particular `B.toSoundInterp` for BOTH `JitWpA64` and `JitWpX64` — zero SFI, zero fuel!),
and a closed `std3`-only kernel-checked proof term `h` of `CallSafeWithin prog inBuf scrLen fuel`,
the `LkExpr` built from `I.run prog inBuf scrLen hSafe hdom` is a ground reduct in **EXACT
unmodified `Env.Spec.LkWhnfRel env`** and **`Env.Spec.LkDefEqRel env`**! -/
theorem lkWp_soundInterp_whnfRel {ns : LkAccelNames} {env : LkEnv}
    {gate : LkExpr → LkExpr → Prop}
    (hpin : LkEnvPinnedForLqb0 ns env)
    (hsound : LkKernelStd3Sound ns env gate)
    (I : SoundInterp)
    {prog inBuf scrLen fuel : Nat} {h : LkExpr}
    (hgate : gate h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel))
    (hdom : I.Dom prog inBuf scrLen) :
    let hSafe : CallSafe prog inBuf scrLen :=
      callSafeWithin_to_callSafe (hsound.sound_within prog inBuf scrLen fuel h hgate)
    let res := I.run prog inBuf scrLen hSafe hdom
    let e := lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h
    let e' := lkMkResOkPairExpr ns res.1 res.2
    LkWhnfRel env e e' ∧
    LkDefEqRel env e e' ∧
    lkExprIsGround e = true ∧
    lkExprIsGround e' = true := by
  dsimp only
  have hwithin := hsound.sound_within prog inBuf scrLen fuel h hgate
  have hrun : runSafeLqb0 prog inBuf scrLen fuel =
      .ok (I.run prog inBuf scrLen (callSafeWithin_to_callSafe hwithin) hdom) :=
    runSafeLqb0Wp_eq_ok_of_soundInterp I hwithin hdom
  have hhg : lkExprIsGround h = true := (hsound.gate_closedStd3 _ _ hgate).1
  have hwhnf := hpin.runSafeLqb0Wp_reduces prog inBuf scrLen fuel
    (I.run prog inBuf scrLen (callSafeWithin_to_callSafe hwithin) hdom).1
    (I.run prog inBuf scrLen (callSafeWithin_to_callSafe hwithin) hdom).2 h hhg hrun
  exact ⟨hwhnf, lkDefEqRel_of_whnf hwhnf,
    lkMkRunSafeLqb0WpApp_isGround ns prog inBuf scrLen fuel hhg,
    lkMkResOkPairExpr_isGround ns _ _⟩

/-- **Backend- & Proof-Independent Determinism (`<= std3`):**
For ANY two `SoundInterp`s `I₁, I₂` (e.g. `JitWpA64`, `JitWpX64`, `CoreVM`, `refInterp`) and ANY
two accepted proof terms `h₁, h₂`, the resulting `LkExpr` is IDENTICAL! -/
theorem lkWp_accel_result_det {ns : LkAccelNames} {env : LkEnv}
    {gate : LkExpr → LkExpr → Prop}
    (hsound : LkKernelStd3Sound ns env gate)
    (I₁ I₂ : SoundInterp)
    {prog inBuf scrLen fuel₁ fuel₂ : Nat} {h₁ h₂ : LkExpr}
    (hg₁ : gate h₁ (lkMkCallSafeWithinType ns prog inBuf scrLen fuel₁))
    (hg₂ : gate h₂ (lkMkCallSafeWithinType ns prog inBuf scrLen fuel₂))
    (hd₁ : I₁.Dom prog inBuf scrLen) (hd₂ : I₂.Dom prog inBuf scrLen) :
    let hSafe₁ := callSafeWithin_to_callSafe (hsound.sound_within prog inBuf scrLen fuel₁ h₁ hg₁)
    let hSafe₂ := callSafeWithin_to_callSafe (hsound.sound_within prog inBuf scrLen fuel₂ h₂ hg₂)
    let r₁ := I₁.run prog inBuf scrLen hSafe₁ hd₁
    let r₂ := I₂.run prog inBuf scrLen hSafe₂ hd₂
    lkMkResOkPairExpr ns r₁.1 r₁.2 = lkMkResOkPairExpr ns r₂.1 r₂.2 := by
  dsimp only
  have hSafe := callSafeWithin_to_callSafe (hsound.sound_within prog inBuf scrLen fuel₁ h₁ hg₁)
  have hdet : I₁.run prog inBuf scrLen hSafe hd₁ = I₂.run prog inBuf scrLen hSafe hd₂ :=
    soundInterp_det I₁ I₂ prog inBuf scrLen hSafe hd₁ hd₂ hSafe.toSingleton
  rw [hdet]

/-- **Direct Mode-V Zero-SFI `JitWpBackend` Native `byteSem` → `LkWhnfRel` Bridge (`<= std3`):**
For ANY Mode-V zero-SFI, zero-fuel `JitWpBackend` `B` (Arm64 or x86-64!), whenever `B.compileMod m
= .ok img` and conforming native `byteSem` execution returns `obs`, the decoded `(rc, outBuf)`
builds a ground `LkExpr` in exact **`Env.Spec.LkWhnfRel env`** and **`Env.Spec.LkDefEqRel env`**! -/
theorem lkWp_jitBackend_returns_whnfRel {ns : LkAccelNames} {env : LkEnv}
    {gate : LkExpr → LkExpr → Prop}
    (hpin : LkEnvPinnedForLqb0 ns env)
    (hsound : LkKernelStd3Sound ns env gate)
    (B : JitWpBackend)
    {prog : Nat} {m : FlatMod0} {inBs : List UInt8} {scrLen fuel : Nat}
    {h : LkExpr} {img : CodeImage} {obs : NativeObs}
    (hdec : decodeMod0 prog = some m)
    (hcomp : B.compileMod m = .ok img)
    (hgate : gate h (lkMkCallSafeWithinType ns prog (encodeBytesU8 inBs) scrLen fuel))
    (hret : img.Returns B.sem jitWpEntrySym
      (jitWpAbi inBs.length m.outLen scrLen m.maxDepth) #[inBs] obs) :
    let res := decodeJitWpOk inBs.length m.outLen obs
    let e := lkMkRunSafeLqb0WpApp ns prog (encodeBytesU8 inBs) scrLen fuel h
    let e' := lkMkResOkPairExpr ns res.1 res.2
    LkWhnfRel env e e' ∧
    LkDefEqRel env e e' ∧
    lkExprIsGround e = true ∧
    lkExprIsGround e' = true := by
  dsimp only
  have hwithin := hsound.sound_within prog (encodeBytesU8 inBs) scrLen fuel h hgate
  have hSafe := callSafeWithin_to_callSafe hwithin
  have hrun0 : runSafeLqb0 prog (encodeBytesU8 inBs) scrLen fuel =
      .ok ((runSafeLqb0 prog (encodeBytesU8 inBs) scrLen fuel).getOk hwithin) :=
    Res.eq_ok_getOk _ hwithin
  have hpow := (callSafe_iff_exists_pow2_ok prog (encodeBytesU8 inBs) scrLen).mp hSafe
  have heq1 : decodeJitWpOk inBs.length m.outLen obs =
      evalFuelFree prog (encodeBytesU8 inBs) scrLen hpow :=
    B.returns_eq_evalFuelFree hdec hcomp hSafe hret
  have heq2 : (runSafeLqb0 prog (encodeBytesU8 inBs) scrLen fuel).getOk hwithin =
      evalFuelFree prog (encodeBytesU8 inBs) scrLen hpow :=
    evalFuelFree_eq_soundOutcome hpow (fun _ hQ => runSafeLqb0_sound hQ hrun0)
  have heq : (runSafeLqb0 prog (encodeBytesU8 inBs) scrLen fuel).getOk hwithin =
      decodeJitWpOk inBs.length m.outLen obs := heq2.trans heq1.symm
  rw [heq] at hrun0
  have hhg : lkExprIsGround h = true := (hsound.gate_closedStd3 _ _ hgate).1
  have hwhnf := hpin.runSafeLqb0Wp_reduces prog (encodeBytesU8 inBs) scrLen fuel
    (decodeJitWpOk inBs.length m.outLen obs).1 (decodeJitWpOk inBs.length m.outLen obs).2
    h hhg hrun0
  exact ⟨hwhnf, lkDefEqRel_of_whnf hwhnf,
    lkMkRunSafeLqb0WpApp_isGround ns prog (encodeBytesU8 inBs) scrLen fuel hhg,
    lkMkResOkPairExpr_isGround ns _ _⟩

/-- **Fuel-Free Mode-V `evalWpLqb0`/`evalFuelFree` Determinism & `LkDefEqRel` Bridge (`<= std3`):**
For ANY `JitWpBackend` `B` (zero SFI, zero fuel!) and ANY closed `std3`-only proof `h` of
`CallSafe prog (encodeBytesU8 inBs) scrLen`, native `byteSem` execution uniquely determines
`evalFuelFree` AND yields **`Env.Spec.LkDefEqRel env`** independent of ISA and `h`! -/
theorem lkWp_evalWp_det_sound {ns : LkAccelNames} {env : LkEnv}
    {gate : LkExpr → LkExpr → Prop}
    (hpin : LkEnvPinnedForLqb0 ns env)
    (hsound : LkKernelStd3Sound ns env gate)
    (B : JitWpBackend)
    {prog : Nat} {m : FlatMod0} {inBs : List UInt8} {scrLen : Nat}
    {h : LkExpr} {img : CodeImage} {obs : NativeObs}
    (hdec : decodeMod0 prog = some m)
    (hcomp : B.compileMod m = .ok img)
    (hgate : gate h (lkMkCallSafeType ns prog (encodeBytesU8 inBs) scrLen))
    (hret : img.Returns B.sem jitWpEntrySym
      (jitWpAbi inBs.length m.outLen scrLen m.maxDepth) #[inBs] obs) :
    let hSafe : CallSafe prog (encodeBytesU8 inBs) scrLen :=
      hsound.sound_safe prog (encodeBytesU8 inBs) scrLen h hgate
    let hPow : ∃ e, (runSafeLqb0 prog (encodeBytesU8 inBs) scrLen (2 ^ e)).isOk :=
      (callSafe_iff_exists_pow2_ok prog (encodeBytesU8 inBs) scrLen).mp hSafe
    let res := decodeJitWpOk inBs.length m.outLen obs
    let e := lkMkEvalWpLqb0App ns prog (encodeBytesU8 inBs) scrLen h
    let e' := lkMkPairNatExpr ns res.1 res.2
    res = evalFuelFree prog (encodeBytesU8 inBs) scrLen hPow ∧
    LkDefEqRel env e e' ∧
    lkExprIsGround e = true ∧
    lkExprIsGround e' = true := by
  dsimp only
  have hSafe := hsound.sound_safe prog (encodeBytesU8 inBs) scrLen h hgate
  have hPow := (callSafe_iff_exists_pow2_ok prog (encodeBytesU8 inBs) scrLen).mp hSafe
  have heq : decodeJitWpOk inBs.length m.outLen obs =
      evalFuelFree prog (encodeBytesU8 inBs) scrLen hPow :=
    B.returns_eq_evalFuelFree hdec hcomp hSafe hret
  have hhg : lkExprIsGround h = true := (hsound.gate_closedStd3 _ _ hgate).1
  have hdef := hpin.evalWpLqb0_defEq prog (encodeBytesU8 inBs) scrLen hPow h hhg
  rw [← heq] at hdef
  exact ⟨heq, hdef,
    lkMkEvalWpLqb0App_isGround ns prog (encodeBytesU8 inBs) scrLen hhg,
    lkMkPairNatExpr_isGround ns _ _⟩

theorem lkMkRunSafeLqb0WpApp_inj {ns : LkAccelNames}
    {p1 i1 s1 f1 p2 i2 s2 f2 : Nat} {h1 h2 : LkExpr}
    (heq : lkMkRunSafeLqb0WpApp ns p1 i1 s1 f1 h1 = lkMkRunSafeLqb0WpApp ns p2 i2 s2 f2 h2) :
    p1 = p2 ∧ i1 = i2 ∧ s1 = s2 ∧ f1 = f2 ∧ h1 = h2 := by
  unfold lkMkRunSafeLqb0WpApp lkMkAppSpine at heq
  dsimp only [List.foldl] at heq
  injection heq with h4 hh
  injection h4 with h3 hf
  injection h3 with h2' hs
  injection h2' with h1' hi
  injection h1' with _ hp
  injection hp with hp; injection hp with hp
  injection hi with hi; injection hi with hi
  injection hs with hs; injection hs with hs
  injection hf with hf; injection hf with hf
  exact ⟨hp, hi, hs, hf, hh⟩

/-- The verified three-gate accelerated kernel (`EnvPinned` + closed groundness / empty-`lctx`
typing + `std3` axiom hygiene + `delta = true` gating) plugged into ANY `SoundInterp` `I`
(e.g. `JitWpBackend.toSoundInterp` for Arm64 or x86-64). Notice it completely ignores the
caller's arbitrary `lctx` and NEVER fires when `delta = false` (`whnf_core`)! -/
@[expose] def lkVerifiedAccelKernel (ns : LkAccelNames)
    (gate : LkEnv → LkExpr → LkExpr → Prop) (I : SoundInterp) : LkAccelKernelModel where
  ns := ns
  dispatchesNative env _lctx delta e prog inBuf scrLen :=
    delta = true ∧
    ∃ (fuel : Nat) (h : LkExpr),
      e = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
      lkExprIsGround e = true ∧
      lkExprIsGround h = true ∧
      LkEnvPinnedForLqb0 ns env ∧
      LkExprClosedStd3 env h ∧
      gate env h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) ∧
      I.Dom prog inBuf scrLen
  reducesTo env _lctx delta e e' :=
    delta = true ∧
    ∃ (prog inBuf scrLen fuel : Nat) (h : LkExpr) (hSafe : CallSafe prog inBuf scrLen)
      (hDom : I.Dom prog inBuf scrLen),
      e = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
      lkExprIsGround e = true ∧
      lkExprIsGround h = true ∧
      LkEnvPinnedForLqb0 ns env ∧
      LkExprClosedStd3 env h ∧
      gate env h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel) ∧
      let res := I.run prog inBuf scrLen hSafe hDom
      e' = lkMkResOkPairExpr ns res.1 res.2

/-- **Top-Level Arbitrary-`lctx` Soundness Theorem (`<= std3`):**
For ANY `SoundInterp` `I` (including `JitWpBackend.toSoundInterp` for BOTH Arm64 and x86-64!),
the verified three-gate kernel satisfies our strengthened `LkWhnfAccelTopSpec` universally over
ALL `(env, lctx, delta)` (including contradictory `lctx = [(x, False)]` and δ-free `whnf_core`)! -/
theorem lkVerifiedAccelKernel_satisfies_topSpec (ns : LkAccelNames)
    (gate : LkEnv → LkExpr → LkExpr → Prop)
    (hsound : ∀ env, LkEnvPinnedForLqb0 ns env → LkKernelStd3Sound ns env (gate env))
    (I : SoundInterp) :
    LkWhnfAccelTopSpec (lkVerifiedAccelKernel ns gate I) where
  native_only_when_callSafe := by
    intro env _lctx delta e prog inBuf scrLen ⟨hdelta, fuel, h, _, heg, _, hpin, _, hgate, _⟩
    exact ⟨hdelta, heg,
      callSafeWithin_to_callSafe ((hsound env hpin).sound_within prog inBuf scrLen fuel h hgate)⟩
  whnf_core_no_dispatch := by
    intro _ _ _ _ _ _ ⟨hdelta, _⟩
    cases hdelta
  reduces_sound := by
    intro env _lctx delta e e'
      ⟨hdelta, prog, inBuf, scrLen, fuel, h, hSafe, hDom, he, _, _, hpin, _, hgate, he'⟩
    subst he he'
    have hres := lkWp_soundInterp_whnfRel hpin (hsound env hpin) I hgate hDom
    exact ⟨hdelta, hres⟩
  reduces_det := by
    intro env _lctx delta e e₁ e₂
      ⟨_, p1, i1, s1, f1, h1, hs1, hd1, he1, _, _, _, _, _, he'1⟩
      ⟨_, p2, i2, s2, f2, h2, hs2, hd2, he2, _, _, _, _, _, he'2⟩
    have ⟨hp, hi, hs, _, _⟩ := lkMkRunSafeLqb0WpApp_inj (he1.symm.trans he2)
    subst hp hi hs he'1 he'2
    have hdet : I.run p1 i1 s1 hs1 hd1 = I.run p1 i1 s1 hs2 hd2 :=
      soundInterp_det I I p1 i1 s1 hs1 hd1 hd2 hs1.toSingleton
    rw [hdet]
  reduces_evalFuelFree := by
    intro env _lctx delta prog inBuf scrLen fuel h e'
      ⟨_, p1, i1, s1, f1, h1, hSafe, hDom, he, _, _, _, _, _, he'⟩
    have ⟨hp, hi, hs, _, _⟩ := lkMkRunSafeLqb0WpApp_inj he
    subst hp hi hs he'
    refine ⟨hSafe, ?_⟩
    have heq : I.run prog inBuf scrLen hSafe hDom =
        evalFuelFree prog inBuf scrLen ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hSafe) :=
      evalFuelFree_eq_soundOutcome _ (fun _ hQ => I.sound prog inBuf scrLen hSafe hDom _ hQ)
    exact congrArg (fun r => lkMkResOkPairExpr ns r.1 r.2) heq

/-- Monotonicity of `Env.Spec.WhnfCacheInv` in the output heap `H_out`. -/
theorem whnfCacheInv_mono_out {env : LkEnv} {H_in H_out H_out' : LkHeapMap} {P : LkPersistMap}
    {slots : List LkWhnfEntryVal} (hm : LkHeapMono H_out H_out')
    (hinv : WhnfCacheInv env H_in H_out P slots) :
    WhnfCacheInv env H_in H_out' P slots := by
  intro ent hmem hst
  obtain ⟨e, e', hg, hr1, hr2, hrel⟩ := hinv ent hmem hst
  exact ⟨e, e', hg, hr1, lkExpr_realizes_mono hm hr2, hrel⟩

/-- Recording a ground Mode-V accelerated reduct `(e, e')` into `LkWhnfCache` preserves
**`Env.Spec.WhnfCacheInv env H_in H_out P`**! -/
theorem whnfCacheInv_insert_accel {env : LkEnv} {H_in H_out : LkHeapMap} {P : LkPersistMap}
    {slots : List LkWhnfEntryVal} (hinv : WhnfCacheInv env H_in H_out P slots)
    (idx : Nat) {key val : BitVec 64} {e e' : LkExpr}
    (hg : lkExprIsGround e = true)
    (hr1 : e.Realizes H_in P key) (hr2 : e'.Realizes H_out P val)
    (hrel : LkWhnfRel env e e') :
    WhnfCacheInv env H_in H_out P (slots.set idx ⟨key, val, 1#64⟩) :=
  whnfCacheInv_set_ground hinv idx hg hr1 hr2 hrel

/-! ## 4. Memory Layouts, Pure Cache-Put Model, & `wpRoInd` Function Contracts -/

/-- Exact 48-byte spatial layout of `lean::AccelHooks` matching `lk_tc_accel.hpp`. -/
@[expose] def lkAccelHooksMem (p cb cbCtx : BitVec 64) (inHook wpMode : BitVec 32)
    (hits misses rejected : BitVec 64) : Mem 64 → Prop :=
  cell64 p cb ⋆
  cell64 (p + 8#64) cbCtx ⋆
  cell (t := i32) (p + 16#64) inHook ⋆
  cell (t := i32) (p + 20#64) wpMode ⋆
  cell64 (p + 24#64) hits ⋆
  cell64 (p + 32#64) misses ⋆
  cell64 (p + 40#64) rejected

/-- Pure linear-probe ground cache insert matching `lk_cpp0_whnf_cache_put_ground`. -/
@[expose] def lkWhnfProbePut (slots : List LkWhnfEntryVal) (mask : Nat)
    (key val : BitVec 64) (idx : Nat) : Nat → List LkWhnfEntryVal × Bool
  | 0 => (slots, false)
  | fuel + 1 =>
    match slots[idx]? with
    | none => (slots, false)
    | some ent =>
      if ent.state = 0#64 then
        (slots.set idx ⟨key, val, 1#64⟩, true)
      else if ent.state = 1#64 ∧ ent.key = key then
        (slots, false)
      else
        lkWhnfProbePut slots mask key val ((idx + 1) &&& mask) fuel

theorem lkWhnfProbePut_length (slots : List LkWhnfEntryVal) (mask : Nat)
    (key val : BitVec 64) :
    ∀ idx fuel, (lkWhnfProbePut slots mask key val idx fuel).1.length = slots.length := by
  intro idx fuel
  induction fuel generalizing idx with
  | zero => rfl
  | succ f ih =>
    unfold lkWhnfProbePut
    cases slots[idx]? with
    | none => rfl
    | some ent =>
      dsimp only
      split
      · simp
      · split
        · rfl
        · exact ih ((idx + 1) &&& mask)

theorem lkWhnfProbePut_false_eq (slots : List LkWhnfEntryVal) (mask : Nat)
    (key val : BitVec 64) :
    ∀ idx fuel, (lkWhnfProbePut slots mask key val idx fuel).2 = false →
      (lkWhnfProbePut slots mask key val idx fuel).1 = slots := by
  intro idx fuel
  induction fuel generalizing idx with
  | zero => intro _; rfl
  | succ f ih =>
    unfold lkWhnfProbePut
    cases slots[idx]? with
    | none => intro _; rfl
    | some ent =>
      dsimp only
      split
      · intro hc; cases hc
      · split
        · intro _; rfl
        · exact ih ((idx + 1) &&& mask)

/-- Whenever `lkWhnfProbePut` succeeds (`res.2 = true`), it writes `⟨key, val, 1#64⟩` into a
unique empty slot `j < slots.length` (`slots[j].state = 0#64`) and leaves all other slots
unchanged. -/
theorem lkWhnfProbePut_writes_zero (slots : List LkWhnfEntryVal) (mask : Nat)
    (key val : BitVec 64) :
    ∀ idx fuel,
      (lkWhnfProbePut slots mask key val idx fuel).2 = true →
      ∃ j : Nat, ∃ hj : j < slots.length,
        slots[j].state = 0#64 ∧
        (lkWhnfProbePut slots mask key val idx fuel).1 = slots.set j ⟨key, val, 1#64⟩ := by
  intro idx fuel
  induction fuel generalizing idx with
  | zero => intro hc; cases hc
  | succ f ih =>
    intro hput
    unfold lkWhnfProbePut at hput ⊢
    cases hget : slots[idx]? with
    | none => simp [hget] at hput
    | some ent =>
      simp only [hget] at hput ⊢
      have hidx_lt : idx < slots.length := by
        have hsome := List.getElem?_eq_some_iff.mp hget
        exact hsome.1
      have hidx_eq : slots[idx] = ent := (List.getElem?_eq_some_iff.mp hget).2
      by_cases h0 : ent.state = 0#64
      · simp only [h0, ↓reduceIte]
        exact ⟨idx, hidx_lt, by rw [hidx_eq]; exact h0, rfl⟩
      · simp only [h0, ↓reduceIte] at hput ⊢
        by_cases hhit : ent.state = 1#64 ∧ ent.key = key
        · simp [hhit] at hput
        · simp only [hhit, ↓reduceIte] at hput ⊢
          exact ih ((idx + 1) &&& mask) hput

/-- `lkWhnfProbePut` unconditionally preserves `Env.Spec.WhnfCacheInv` whenever `(key, val)`
realize a ground `LkWhnfRel env e e'` pair! -/
theorem lkWhnfProbePut_preserves_inv {env : LkEnv} {H_in H_out : LkHeapMap} {P : LkPersistMap}
    {slots : List LkWhnfEntryVal} (hinv : WhnfCacheInv env H_in H_out P slots)
    {key val : BitVec 64} {e e' : LkExpr}
    (hg : lkExprIsGround e = true)
    (hr1 : e.Realizes H_in P key) (hr2 : e'.Realizes H_out P val)
    (hrel : LkWhnfRel env e e') :
    ∀ mask idx fuel,
      WhnfCacheInv env H_in H_out P (lkWhnfProbePut slots mask key val idx fuel).1 := by
  intro mask idx fuel
  induction fuel generalizing idx with
  | zero => exact hinv
  | succ f ih =>
    unfold lkWhnfProbePut
    cases slots[idx]? with
    | none => exact hinv
    | some ent =>
      dsimp only
      split
      · exact whnfCacheInv_insert_accel hinv idx hg hr1 hr2 hrel
      · split
        · exact hinv
        · exact ih ((idx + 1) &&& mask)

/-- **Exact Lookup-After-Put Theorem (`<= std3`, zero side conditions!):**
After ANY successful `lkWhnfProbePut`, `lkWhnfProbeLookup` from the same start index hits and
returns `val`! -/
theorem lkWhnfProbeLookup_after_put (slots : List LkWhnfEntryVal) (mask : Nat)
    (key val : BitVec 64) :
    ∀ idx fuel,
      (lkWhnfProbePut slots mask key val idx fuel).2 = true →
      lkWhnfProbeLookup (lkWhnfProbePut slots mask key val idx fuel).1 mask key idx fuel = val := by
  intro idx fuel
  induction fuel generalizing idx with
  | zero => intro hc; cases hc
  | succ f ih =>
    intro hput
    have hput0 := hput
    unfold lkWhnfProbePut at hput ⊢
    cases hget : slots[idx]? with
    | none => simp [hget] at hput
    | some ent =>
      simp only [hget] at hput ⊢
      have hidx_lt : idx < slots.length := (List.getElem?_eq_some_iff.mp hget).1
      have hidx_eq : slots[idx] = ent := (List.getElem?_eq_some_iff.mp hget).2
      by_cases h0 : ent.state = 0#64
      · simp only [h0, ↓reduceIte]
        unfold lkWhnfProbeLookup
        rw [List.getElem?_set_self hidx_lt]
        simp
      · simp only [h0, ↓reduceIte] at hput ⊢
        by_cases hhit : ent.state = 1#64 ∧ ent.key = key
        · simp [hhit] at hput
        · simp only [hhit, ↓reduceIte] at hput ⊢
          obtain ⟨j, hj, hj0, hset⟩ :=
            lkWhnfProbePut_writes_zero slots mask key val ((idx + 1) &&& mask) f hput
          have hne : j ≠ idx := by
            intro heq; subst heq; rw [hidx_eq] at hj0; exact h0 hj0
          unfold lkWhnfProbeLookup
          have hget' : (lkWhnfProbePut slots mask key val ((idx + 1) &&& mask) f).1[idx]? =
              some ent := by
            rw [hset, List.getElem?_set_ne hne, hget]
          rw [hget']
          simp only [h0, hhit, ↓reduceIte]
          exact ih ((idx + 1) &&& mask) hput

/-! ### Exact `Spec.XFree` Function Contracts for All 11 C++0 Functions -/

/-- Sync-state slice of `LkWhnfCtx` (`env`, `cached_env`, `cached_ver`). -/
@[expose] def lkWhnfCtxSyncCells (ctx env cachedEnv cachedVer : BitVec 64) : Mem 64 → Prop :=
  cell64 ctx env ⋆ cell64 (ctx + 80#64) cachedEnv ⋆ cell64 (ctx + 88#64) cachedVer

/-- Read-only view of `LkWhnfCtx` environment/version sync state in memory `m`:
`synced = true` iff `ctx ≠ 0`, `ctx->cached_env == ctx->env`, and
`ctx->cached_ver == (env == 0 ? 0 : env->version)`. -/
@[expose] def lkWhnfCtxSyncAt (ctx : BitVec 64) (synced : Bool) (m : Mem 64) : Prop :=
  if ctx = 0#64 then
    synced = false
  else
    ∃ (env cachedEnv cachedVer : BitVec 64) (Rs : Mem 64 → Prop),
      (lkWhnfCtxSyncCells ctx env cachedEnv cachedVer ⋆ Rs) m ∧
      if cachedEnv ≠ env then
        synced = false
      else if env = 0#64 then
        synced = (cachedVer == 0#64)
      else
        ∃ (envVer : BitVec 64) (Re : Mem 64 → Prop),
          (cell64 (env + 40#64) envVer ⋆ Re) m ∧
          synced = (cachedVer == envVer)

/-- `lk_cpp0_accel_hooks_init(hooks, cb, cb_ctx, wp_mode)` over raw 48-byte slot. -/
@[expose] def lkCpp0AccelHooksInitSpec : Spec [i64, i64, i64, i32] [] :=
  fun (hooks, cb, cbCtx, wpMode, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (region hooks 48 ⋆ R) m ∧
      ∀ m', (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode 0#64 0#64 0#64 ⋆ R) m' → Q () m'

/-- `lk_cpp0_whnf_ctx_is_synced(ctx)`: O(1) read-only check that `ctx->cached_env == ctx->env`
and `ctx->cached_ver == (env ? env->version : 0)`. -/
@[expose] def lkCpp0WhnfCtxIsSyncedSpec : Spec [i64] [i32] :=
  fun (ctx, ()) m Q _ =>
    ∃ synced : Bool,
      lkWhnfCtxSyncAt ctx synced m ∧
      Q (if synced then 1#32 else 0#32, ()) m

/-- `lk_cpp0_whnf_cache_put_ground(c, key, val)`: non-allocating ground-only linear-probe insert
into `LkWhnfCache` (`m' = m` on any fail-closed `0#64` return; bumps `lk_inc(key)` and
`lk_inc(val)` and writes `(key, val, 1#64)` into the first empty probe slot on `1#64`). -/
@[expose] def lkCpp0WhnfCachePutGroundSpec : Spec [i64, i64, i64] [i64] :=
  fun (c, key, val, ()) m Q _ =>
    if c = 0#64 ∨ key = 0#64 ∨ val = 0#64 ∨
        isTaggedScalar key = true ∨ isTaggedScalar val = true then
      Q (0#64, ()) m
    else
      ∃ (kHdr vHdr : LeanObjHdr) (kData vData : BitVec 64),
        lkExprObjDataAt key kHdr kData m ∧
        lkExprObjDataAt val vHdr vData m ∧
        if lkDataIsGround kData = false ∨ lkDataIsGround vData = false then
          Q (0#64, ()) m
        else
          ∃ (es cap len : BitVec 64) (R : Mem 64 → Prop),
            if cap = 0#64 ∨ es = 0#64 ∨ cap.ule len = true then
              (lkWhnfCacheMem c es cap len ⋆ R) m ∧ Q (0#64, ()) m
            else
              ∃ (slots : List LkWhnfEntryVal),
                cap.toNat = slots.length ∧
                0 < slots.length ∧
                slots.length < 2 ^ 64 ∧
                (lkWhnfCacheMem c es cap len ⋆ lkWhnfEntriesMem es slots ⋆ R) m ∧
                let startIdx := (lkHashU64 key &&& (cap - 1#64)).toNat
                let res := lkWhnfProbePut slots (cap - 1#64).toNat key val startIdx slots.length
                if res.2 = false then
                  Q (0#64, ()) m
                else
                  lkIncSpec (key, ()) m
                    (fun () m1 =>
                      lkIncSpec (val, ()) m1
                        (fun () m2 =>
                          ∃ R2 : Mem 64 → Prop,
                            (lkWhnfCacheMem c es cap len ⋆ lkWhnfEntriesMem es slots ⋆ R2) m2 ∧
                            ∀ m3,
                              (lkWhnfCacheMem c es cap (len + 1#64) ⋆
                               lkWhnfEntriesMem es res.1 ⋆ R2) m3 →
                              Q (1#64, ()) m3)
                        (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False)

/-- `lk_cpp0_whnf_cache_put_ground_alloc(rt, c, key, val)`: cold-cache-capable ground insert
allocating a fresh 16-slot table via `c0_mheap_malloc` when `cap == 0 && entries == nullptr`,
zero-initializing all 16 slots, and delegating to `lk_cpp0_whnf_cache_put_ground`. -/
@[expose] def lkCpp0WhnfCachePutGroundAllocSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, c, key, val, ()) m Q _ =>
    if c = 0#64 ∨ key = 0#64 ∨ val = 0#64 ∨
        isTaggedScalar key = true ∨ isTaggedScalar val = true then
      Q (0#64, ()) m
    else
      ∃ (kHdr vHdr : LeanObjHdr) (kData vData : BitVec 64),
        lkExprObjDataAt key kHdr kData m ∧
        lkExprObjDataAt val vHdr vData m ∧
        if lkDataIsGround kData = false ∨ lkDataIsGround vData = false then
          Q (0#64, ()) m
        else
          ∃ (es cap len : BitVec 64) (Rc : Mem 64 → Prop),
            (lkWhnfCacheMem c es cap len ⋆ Rc) m ∧
            if cap = 0#64 ∧ es = 0#64 then
              if rt = 0#64 then
                Q (0#64, ()) m
              else
                c0MheapMallocSpec (rt, 384#64, ()) m
                  (fun (raw, ()) m1 =>
                    if raw = 0#64 then
                      Q (0#64, ()) m1
                    else
                      ∃ (R1 : Mem 64 → Prop),
                        (lkWhnfCacheMem c es cap len ⋆ region raw 384 ⋆ R1) m1 ∧
                        ∀ m2,
                          (lkWhnfCacheMem c raw 16#64 0#64 ⋆
                           lkWhnfEntriesMem raw (List.replicate 16 ⟨0#64, 0#64, 0#64⟩) ⋆ R1) m2 →
                          lkCpp0WhnfCachePutGroundSpec (c, key, val, ()) m2 Q
                            (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False)
            else
              lkCpp0WhnfCachePutGroundSpec (c, key, val, ()) m Q (fun _ _ _ _ => False)

/-- `lk_cpp0_try_reduce_accel(rt, ctx, hooks, e)`:
Parameterized over ANY indirect-call `Ψ : CodeSpecEnv`, enforcing:
1. O(1) fast pass-through when `hooks == nullptr`, `accel_cb == nullptr`, `wp_mode_enabled == 0`,
   or `in_accel_hook != 0`.
2. Fail-closed rejection (with `hooks->rejected += 1`) on `e == 0`, scalar, non-`LK_EXPR_APP`,
   non-ground `e` (`lkDataIsGround eData = false`), OR non-ground final argument `h = e.arg`
   (blocking contradictory-`lctx` `fvar` proofs in defense-in-depth!).
3. Lexical C++0 RAII `ScopedAccelGuard` setting `hooks->in_accel_hook = 1#32` around `cb(...)`
   and restoring `hooks->in_accel_hook = 0#32` across EVERY exit path (miss, OOM, defensive
   reject, or hit).
4. `ctx->last_err` OOM separation: when `raw_r == 0`, only increments `hooks->misses` if
   `ctx == nullptr || ctx->last_err == LK_WHNF_ERR_OK` (OOM is not conflated with miss!).
5. `lean::scoped_obj_ref` RAII ownership + defensive groundness guard on `raw_r`, releasing
   rejected non-ground outputs via `lk_dec` with zero leaks! -/
@[expose] def lkCpp0TryReduceAccelSpecGen (Ψ : CodeSpecEnv)
    (decS : Spec [i64, i64] [i32]) : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, ctx, hooks, e, ()) m Q _ =>
    if hooks = 0#64 then
      Q (0#64, ()) m
    else
      ∃ (cb cbCtx : BitVec 64) (inHook wpMode : BitVec 32)
        (hits misses rej : BitVec 64) (R : Mem 64 → Prop),
        (lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆ R) m ∧
        if cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32 then
          Q (0#64, ()) m
        else if e = 0#64 ∨ isTaggedScalar e = true then
          ∀ m',
            (lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses (rej + 1#64) ⋆ R) m' →
            Q (0#64, ()) m'
        else
          ∃ (eHdr : LeanObjHdr) (Re : Mem 64 → Prop),
            (LeanObjHdr.bytesRep.atPtr e eHdr ⋆ Re) m ∧
            if eHdr.tag ≠ 5#8 then
              ∀ m',
                (lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses (rej + 1#64) ⋆ R) m' →
                Q (0#64, ()) m'
            else
              ∃ (eData : BitVec 64),
                lkExprObjDataAt e eHdr eData m ∧
                if lkDataIsGround eData = false then
                  ∀ m',
                    (lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses (rej + 1#64) ⋆ R) m' →
                    Q (0#64, ()) m'
                else
                  ∃ (argPtr : BitVec 64) (Ra : Mem 64 → Prop),
                    (cell64 (e + 16#64) argPtr ⋆ Ra) m ∧
                    if argPtr = 0#64 ∨ isTaggedScalar argPtr = true then
                      ∀ m',
                        (lkAccelHooksMem hooks cb cbCtx inHook wpMode
                          hits misses (rej + 1#64) ⋆ R) m' →
                        Q (0#64, ()) m'
                    else
                      ∃ (aHdr : LeanObjHdr) (aData : BitVec 64),
                        lkExprObjDataAt argPtr aHdr aData m ∧
                        if lkDataIsGround aData = false then
                          ∀ m',
                            (lkAccelHooksMem hooks cb cbCtx inHook wpMode
                              hits misses (rej + 1#64) ⋆ R) m' →
                            Q (0#64, ()) m'
                        else
                          ∀ m1,
                            (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆ R) m1 →
                            Ψ cb [i64, i64, i64, i64] [i64] (rt, ctx, e, cbCtx, ()) m1
                              (fun (rawR, ()) m2 =>
                                ∃ (cb' cbCtx' : BitVec 64) (inH' wpM' : BitVec 32)
                                  (hits' misses' rej' : BitVec 64) (R2 : Mem 64 → Prop),
                                  (lkAccelHooksMem hooks cb' cbCtx' inH' wpM'
                                    hits' misses' rej' ⋆ R2) m2 ∧
                                  if rawR = 0#64 then
                                    if ctx = 0#64 then
                                      ∀ m3,
                                        (lkAccelHooksMem hooks cb' cbCtx' 0#32 wpM'
                                          hits' (misses' + 1#64) rej' ⋆ R2) m3 →
                                        Q (0#64, ()) m3
                                    else
                                      ∃ (err2 : BitVec 32) (Re2 : Mem 64 → Prop),
                                        (cell (t := i32) (ctx + 64#64) err2 ⋆ Re2) m2 ∧
                                        if err2 = 0#32 then
                                          ∀ m3,
                                            (lkAccelHooksMem hooks cb' cbCtx' 0#32 wpM'
                                              hits' (misses' + 1#64) rej' ⋆ R2) m3 →
                                            Q (0#64, ()) m3
                                        else
                                          ∀ m3,
                                            (lkAccelHooksMem hooks cb' cbCtx' 0#32 wpM'
                                              hits' misses' rej' ⋆ R2) m3 →
                                            Q (0#64, ()) m3
                                  else if isTaggedScalar rawR = true then
                                    ∀ m3,
                                      (lkAccelHooksMem hooks cb' cbCtx' 0#32 wpM'
                                        hits' misses' (rej' + 1#64) ⋆ R2) m3 →
                                      Q (0#64, ()) m3
                                  else
                                    ∃ (rHdr : LeanObjHdr) (rData : BitVec 64),
                                      lkExprObjDataAt rawR rHdr rData m2 ∧
                                      if lkDataIsGround rData = false then
                                        ∀ m3,
                                          (lkAccelHooksMem hooks cb' cbCtx' inH' wpM'
                                            hits' misses' (rej' + 1#64) ⋆ R2) m3 →
                                          decS (rt, rawR, ()) m3
                                            (fun _ m4 =>
                                              ∃ (inH4 : BitVec 32) (R4 : Mem 64 → Prop),
                                                (cell (t := i32) (hooks + 16#64) inH4 ⋆ R4) m4 ∧
                                                ∀ m5,
                                                  (cell (t := i32) (hooks + 16#64) 0#32 ⋆ R4) m5 →
                                                  Q (0#64, ()) m5)
                                            (fun _ _ _ _ => False)
                                      else
                                        ∀ m3,
                                          (lkAccelHooksMem hooks cb' cbCtx' 0#32 wpM'
                                            (hits' + 1#64) misses' rej' ⋆ R2) m3 →
                                          Q (rawR, ()) m3)
                              (fun _ _ _ _ => False)

/-- `lk_cpp0_try_reduce_accel` CPS spec over the standard `lkDecCoreSpec`. -/
@[expose] def lkCpp0TryReduceAccelSpec (Ψ : CodeSpecEnv) : Spec [i64, i64, i64, i64] [i64] :=
  lkCpp0TryReduceAccelSpecGen Ψ lkDecCoreSpec

/-- `lk_cpp0_try_reduce_accel_gated(rt, ctx, hooks, e, flags)`:
Keeps `whnf_core` δ-free whenever `LK_WHNF_FLAG_DELTA` (`1`) is unset OR
`LK_WHNF_FLAG_CHEAP_REC` (`2`) / `LK_WHNF_FLAG_CHEAP_PROJ` (`4`) is set. -/
@[expose] def lkCpp0TryReduceAccelGatedSpecGen (Ψ : CodeSpecEnv)
    (decS : Spec [i64, i64] [i32]) : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, ctx, hooks, e, flags, ()) m Q X =>
    if (flags &&& 1#32) = 0#32 ∨ (flags &&& 6#32) ≠ 0#32 then
      Q (0#64, ()) m
    else
      lkCpp0TryReduceAccelSpecGen Ψ decS (rt, ctx, hooks, e, ()) m Q X

/-- `lk_cpp0_try_reduce_accel_gated` CPS spec over `lkDecCoreSpec`. -/
@[expose] def lkCpp0TryReduceAccelGatedSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i32] [i64] :=
  lkCpp0TryReduceAccelGatedSpecGen Ψ lkDecCoreSpec

/-- Shared CPS skeleton for `lk_cpp0_whnf_core_accel` and `lk_cpp0_whnf_accel`, parameterized by
the cache-put contract `putS` (`lkCpp0WhnfCachePutGroundSpec` vs
`lkCpp0WhnfCachePutGroundAllocSpec`). Enforces:
1. Env/version sync check (`lkWhnfCtxSyncAt ctx synced m`) BEFORE `lk_whnf_cache_lookup`,
   failing safe to `fallback_cb` on mismatch so stale cache hits cannot occur!
2. `ctx->last_err != LK_WHNF_ERR_OK` fail-closed abort checked BEFORE `accel_r != 0#64`
   (releasing any non-null `accel_r` via `decS` with zero RC leak). -/
@[expose] def lkCpp0WhnfAccelSpecCore (Ψ : CodeSpecEnv)
    (decS : Spec [i64, i64] [i32])
    (putS : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Post [i64] → Prop) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, ctx, hooks, e, fbCb, fbCtx, ()) m Q _ =>
    if e = 0#64 then
      Q (0#64, ()) m
    else
      let runFallback (mF : Mem 64) : Prop :=
        if fbCb = 0#64 then
          Q (0#64, ()) mF
        else
          Ψ fbCb [i64, i64, i64, i64] [i64] (rt, ctx, e, fbCtx, ()) mF Q
            (fun _ _ _ _ => False)
      let afterLookup (mA : Mem 64) : Prop :=
        lkCpp0TryReduceAccelSpecGen Ψ decS (rt, ctx, hooks, e, ()) mA
          (fun (accelR, ()) mB =>
            let afterErr : Prop :=
              if accelR ≠ 0#64 then
                if ctx = 0#64 then
                  Q (accelR, ()) mB
                else
                  ∃ (ucB : BitVec 32) (RcB : Mem 64 → Prop),
                    (cell (t := i32) (ctx + 68#64) ucB ⋆ RcB) mB ∧
                    if ucB = 0#32 then
                      Q (accelR, ()) mB
                    else
                      putS rt (ctx + 8#64) e accelR mB (fun _ mC => Q (accelR, ()) mC)
              else
                runFallback mB
            if ctx = 0#64 then
              afterErr
            else
              ∃ (errB : BitVec 32) (ReB : Mem 64 → Prop),
                (cell (t := i32) (ctx + 64#64) errB ⋆ ReB) mB ∧
                if errB ≠ 0#32 then
                  if accelR ≠ 0#64 then
                    decS (rt, accelR, ()) mB (fun _ mC => Q (0#64, ()) mC)
                      (fun _ _ _ _ => False)
                  else
                    Q (0#64, ()) mB
                else
                  afterErr)
          (fun _ _ _ _ => False)
      if ctx = 0#64 then
        afterLookup m
      else
        ∃ (uc : BitVec 32) (Rc : Mem 64 → Prop),
          (cell (t := i32) (ctx + 68#64) uc ⋆ Rc) m ∧
          if uc = 0#32 then
            afterLookup m
          else
            ∃ (synced : Bool),
              lkWhnfCtxSyncAt ctx synced m ∧
              if synced = false then
                runFallback m
              else
                lkWhnfCacheLookupSpec (ctx + 8#64, e, ()) m
                  (fun (hit, ()) m1 =>
                    if hit ≠ 0#64 then
                      lkIncSpec (hit, ()) m1 (fun () m2 => Q (hit, ()) m2) (fun _ _ _ _ => False)
                    else
                      afterLookup m1)
                  (fun _ _ _ _ => False)

/-- `lk_cpp0_whnf_core_accel(rt, ctx, hooks, e, fallback_cb, fallback_ctx)`:
Backward-compatible 6-arg wrapper with env/version sync guard, ground cache lookup/put,
`ctx->last_err` OOM abort, and fallback delegation (polymorphic in `decS`)! -/
@[expose] def lkCpp0WhnfCoreAccelSpecGen (Ψ : CodeSpecEnv)
    (decS : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  lkCpp0WhnfAccelSpecCore Ψ decS
    (fun _ c k v m' P => lkCpp0WhnfCachePutGroundSpec (c, k, v, ()) m' P (fun _ _ _ _ => False))

/-- `lk_cpp0_whnf_core_accel` CPS spec over the standard `lkDecCoreSpec`. -/
@[expose] def lkCpp0WhnfCoreAccelSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  lkCpp0WhnfCoreAccelSpecGen Ψ lkDecCoreSpec

/-- `lk_cpp0_whnf_accel(rt, ctx, hooks, e, fallback_cb, fallback_ctx)`:
`type_checker::whnf` entry wrapper with env/version sync guard, `LK_WHNF_FLAG_DELTA` gate,
cold-cache-capable `lk_cpp0_whnf_cache_put_ground_alloc`, and `ctx->last_err` OOM abort! -/
@[expose] def lkCpp0WhnfAccelSpecGen (Ψ : CodeSpecEnv)
    (decS : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  lkCpp0WhnfAccelSpecCore Ψ decS
    (fun rt c k v m' P =>
      lkCpp0WhnfCachePutGroundAllocSpec (rt, c, k, v, ()) m' P (fun _ _ _ _ => False))

/-- `lk_cpp0_whnf_accel` CPS spec over the standard `lkDecCoreSpec`. -/
@[expose] def lkCpp0WhnfAccelSpec (Ψ : CodeSpecEnv) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  lkCpp0WhnfAccelSpecGen Ψ lkDecCoreSpec

/-- `lk_cpp0_mk_nat_lit_expr(rt, nat_obj)`: CPS spec composing `lk_lit_mk_nat` + `lk_expr_mk_lit`.
-/
@[expose] def lkCpp0MkNatLitExprSpec (lkLitMkNatS lkExprMkLitS : Spec [i64, i64] [i64]) :
    Spec [i64, i64] [i64] :=
  fun (rt, natObj, ()) m Q _ =>
    lkLitMkNatS (rt, natObj, ()) m
      (fun (lit, ()) m1 =>
        if lit = 0#64 then Q (0#64, ()) m1
        else lkExprMkLitS (rt, lit, ()) m1 Q (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

/-- `lk_cpp0_mk_prod_nat_nat_expr(rt, prod_mk_head, rc_nat, out_nat)`:
CPS spec for bare `Prod.mk.{0, 0} Nat Nat (lit rc) (lit out)` builder (used for `evalWpLqb0`),
proving exact `lean::scoped_obj_ref` RAII zero-leak OOM cleanup on every failure path! -/
@[expose] def lkCpp0MkProdNatNatExprSpec (mkNatLitS : Spec [i64, i64] [i64]) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, prodMkHead, rcNat, outNat, ()) m Q _ =>
    mkNatLitS (rt, rcNat, ()) m
      (fun (rcE, ()) m1 =>
        if rcE = 0#64 then
          lkDecCoreSpec (rt, outNat, ()) m1
            (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)
        else
          mkNatLitS (rt, outNat, ()) m1
            (fun (outE, ()) m2 =>
              if outE = 0#64 then
                lkDecCoreSpec (rt, rcE, ()) m2
                  (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False)
              else
                lkIncSpec (prodMkHead, ()) m2
                  (fun () m3 =>
                    lkExprMkAppSpec (rt, prodMkHead, rcE, ()) m3
                      (fun (p1, ()) m4 =>
                        if p1 = 0#64 then
                          lkDecCoreSpec (rt, outE, ()) m4
                            (fun _ m5 => Q (0#64, ()) m5) (fun _ _ _ _ => False)
                        else
                          lkExprMkAppSpec (rt, p1, outE, ()) m4 Q (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

/-- `lk_cpp0_mk_res_ok_pair_expr(rt, res_ok_head, prod_mk_head, rc_nat, out_nat)`:
CPS spec composing `lk_cpp0_mk_prod_nat_nat_expr` + `Res.ok` application with zero-leak OOM
cleanup on every allocation failure! -/
@[expose] def lkCpp0MkResOkPairExprSpec (mkProdS : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, resOkHead, prodMkHead, rcNat, outNat, ()) m Q _ =>
    mkProdS (rt, prodMkHead, rcNat, outNat, ()) m
      (fun (pairE, ()) m1 =>
        if pairE = 0#64 then
          Q (0#64, ()) m1
        else
          lkIncSpec (resOkHead, ()) m1
            (fun () m2 =>
              lkExprMkAppSpec (rt, resOkHead, pairE, ()) m2 Q (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False)

/-! ### High-Fidelity Semantic Soundness Contracts for Plugged-In Callbacks -/

/-- Exact high-fidelity soundness contract for a plugged-in Mode-V native-acceleration callback
`cb : AccelReduceCb` in `Ψ` (explicitly parameterized by the callback's heap/context memory
invariant `CbMem rt ctx H`, and valid under ANY caller local context `lctx`, including
contradictory `lctx`!):
When invoked on a ground `LkExpr.app` `e` realized at `ePtr` under `(H_in, P)` with
`hooks->in_accel_hook = 1#32` and `CbMem rt ctx H_in ⋆ F`, `cb` terminates (`XPost := False`),
preserves `hooks` and outer frame `F`, and returns EITHER:
- `0#64` (fail-closed miss, preserving `CbMem rt ctx H_in ⋆ F`), OR
- a non-null non-scalar `rawR` realizing a ground reduct **`e' : LkExpr`** under some monotone
  extension `H_out` (`LkHeapMono H_in H_out`) with `CbMem rt ctx H_out ⋆ F`,
  **`Env.Spec.LkWhnfRel env e e'`**, **`Env.Spec.LkDefEqRel env e e'`**, and cached
  `lkDataIsGround rData = true`! -/
@[expose] def LkWpAccelCallbackSound (env : LkEnv) (P : LkPersistMap) (Ψ : CodeSpecEnv)
    (cb cbCtx : BitVec 64) (CbMem : BitVec 64 → BitVec 64 → LkHeapMap → Mem 64 → Prop) : Prop :=
  ∀ (rt ctx hooks ePtr : BitVec 64) (H_in : LkHeapMap) (e : LkExpr)
    (wpMode : BitVec 32) (hits misses rej : BitVec 64)
    (F : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]),
    lkExprIsGround e = true →
    e.Realizes H_in P ePtr →
    (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆ CbMem rt ctx H_in ⋆ F) m →
    (∀ rawR m',
      ((rawR = 0#64 ∧
        (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆ CbMem rt ctx H_in ⋆ F) m') ∨
       (rawR ≠ 0#64 ∧ isTaggedScalar rawR = false ∧
        ∃ (H_out : LkHeapMap) (e' : LkExpr) (rHdr : LeanObjHdr) (rData : BitVec 64),
          LkHeapMono H_in H_out ∧
          (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆
            CbMem rt ctx H_out ⋆ F) m' ∧
          lkExprIsGround e' = true ∧
          e'.Realizes H_out P rawR ∧
          lkExprObjDataAt rawR rHdr rData m' ∧
          lkDataIsGround rData = true ∧
          LkWhnfRel env e e' ∧
          LkDefEqRel env e e')) →
      Q (rawR, ()) m') →
    Ψ cb [i64, i64, i64, i64] [i64] (rt, ctx, ePtr, cbCtx, ()) m Q (fun _ _ _ _ => False)

/-- High-fidelity soundness contract for the fallback `whnf_core` callback `fb : FallbackWhnfCb`,
explicitly parameterized by its heap/context invariant `FbMem rt ctx H` and preserving any outer
frame `F` (including `hooks` and `whnf_cache`): any non-null return `r` realizes a reduct `e'`
under a monotone extension `H_out` with **`Env.Spec.LkWhnfRel env e e'`** and
**`Env.Spec.LkDefEqRel env e e'`**. -/
@[expose] def LkFallbackWhnfSound (env : LkEnv) (P : LkPersistMap) (Ψ : CodeSpecEnv)
    (fb fbCtx : BitVec 64) (FbMem : BitVec 64 → BitVec 64 → LkHeapMap → Mem 64 → Prop) : Prop :=
  ∀ (rt ctx ePtr : BitVec 64) (H_in : LkHeapMap) (e : LkExpr)
    (F : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]),
    e.Realizes H_in P ePtr →
    (FbMem rt ctx H_in ⋆ F) m →
    (∀ r m',
      ((r = 0#64 ∧ (FbMem rt ctx H_in ⋆ F) m') ∨
       ∃ (H_out : LkHeapMap) (e' : LkExpr),
         LkHeapMono H_in H_out ∧
         (FbMem rt ctx H_out ⋆ F) m' ∧
         e'.Realizes H_out P r ∧
         LkWhnfRel env e e' ∧
         LkDefEqRel env e e') →
      Q (r, ()) m') →
    Ψ fb [i64, i64, i64, i64] [i64] (rt, ctx, ePtr, fbCtx, ()) m Q (fun _ _ _ _ => False)

/-! ### `Spec.XFree` Proofs -/

theorem lkCpp0AccelHooksInitSpec_xfree : lkCpp0AccelHooksInitSpec.XFree := by xfree
theorem lkCpp0WhnfCtxIsSyncedSpec_xfree : lkCpp0WhnfCtxIsSyncedSpec.XFree := by xfree
theorem lkCpp0WhnfCachePutGroundSpec_xfree : lkCpp0WhnfCachePutGroundSpec.XFree := by xfree
theorem lkCpp0WhnfCachePutGroundAllocSpec_xfree :
    lkCpp0WhnfCachePutGroundAllocSpec.XFree := by xfree
theorem lkCpp0TryReduceAccelSpec_xfree (Ψ : CodeSpecEnv) :
    (lkCpp0TryReduceAccelSpec Ψ).XFree := by xfree
theorem lkCpp0TryReduceAccelGatedSpec_xfree (Ψ : CodeSpecEnv) :
    (lkCpp0TryReduceAccelGatedSpec Ψ).XFree := by xfree
theorem lkCpp0WhnfCoreAccelSpec_xfree (Ψ : CodeSpecEnv) :
    (lkCpp0WhnfCoreAccelSpec Ψ).XFree := by xfree
theorem lkCpp0WhnfAccelSpec_xfree (Ψ : CodeSpecEnv) :
    (lkCpp0WhnfAccelSpec Ψ).XFree := by xfree
theorem lkCpp0MkNatLitExprSpec_xfree (s1 s2 : Spec [i64, i64] [i64]) :
    (lkCpp0MkNatLitExprSpec s1 s2).XFree := by xfree
theorem lkCpp0MkProdNatNatExprSpec_xfree (s : Spec [i64, i64] [i64]) :
    (lkCpp0MkProdNatNatExprSpec s).XFree := by xfree
theorem lkCpp0MkResOkPairExprSpec_xfree (s : Spec [i64, i64, i64, i64] [i64]) :
    (lkCpp0MkResOkPairExprSpec s).XFree := by xfree

end

end LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
