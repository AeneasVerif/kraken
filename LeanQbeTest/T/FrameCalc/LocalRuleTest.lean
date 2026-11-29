module

import LeanQbe.T.Logic.FrameCalc.Std
meta import LeanQbe.T.Logic.FrameCalc.Std

/-!
# framecalc: local hypothesis rules (`framecalc [h]`, `fframe [→ h]`, `framecalc [← h]`)

Covers local equations (ground, quantified, partially quantified with E-graph equalities, guarded,
`emp`-valued, shadowed `have`), local forward rules (simple, E-graph, implicit heap binder,
existential with and without pure conjunct, guarded), local backward rules (ground, E-graph,
quantified with target unknowns, `Later` obligation), `sym => framecalc` / `sym => fframe`,
mixing local rules with global rules and `-global_rule`, repack via `ruleFold`, negative
diagnostics, and `<= std3` axiom checks.
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

namespace FCLocalRuleTest

opaque pt : BitVec 64 → Nat → Mem 64 → Prop
opaque bundle : BitVec 64 → Nat → Nat → Mem 64 → Prop
opaque box : BitVec 64 → Nat → Mem 64 → Prop
opaque secret : BitVec 64 → Mem 64 → Prop
opaque pair : BitVec 64 → Nat → Nat → Mem 64 → Prop
opaque optPt : BitVec 64 → Mem 64 → Prop
opaque alpha : BitVec 64 → Mem 64 → Prop
opaque gamma : BitVec 64 → Mem 64 → Prop
opaque decoy : BitVec 64 → Mem 64 → Prop

/-! ## 1. Local equations (`framecalc [h]`) -/

theorem local_eqn_ground_src (m : Mem 64) (a : BitVec 64) (x y : Nat) (R : Mem 64 → Prop)
    (h : bundle a x y = (pt a x ⋆ pt (a + 8) y)) (hm : (bundle a x y ⋆ R) m) :
    ∃ F, (pt (a + 8) y ⋆ F) m := by
  framecalc [h]

theorem local_eqn_ground_tgt (m : Mem 64) (a : BitVec 64) (x y : Nat) (R : Mem 64 → Prop)
    (h : bundle a x y = (pt a x ⋆ pt (a + 8) y)) (hm : (pt a x ⋆ pt (a + 8) y ⋆ R) m) :
    (bundle a x y ⋆ R) m := by
  framecalc [h]

theorem local_eqn_ground_egraph_src (m : Mem 64) (a b : BitVec 64) (x y : Nat) (R : Mem 64 → Prop)
    (hab : a = b) (h : bundle a x y = (pt a x ⋆ pt (a + 8) y)) (hm : (bundle b x y ⋆ R) m) :
    ∃ F, (pt (b + 8) y ⋆ F) m := by
  framecalc [h]

theorem local_eqn_ground_egraph_tgt (m : Mem 64) (a b : BitVec 64) (x y : Nat) (R : Mem 64 → Prop)
    (hab : a = b) (h : bundle a x y = (pt a x ⋆ pt (a + 8) y))
    (hm : (pt b x ⋆ pt (b + 8) y ⋆ R) m) :
    ∃ v F, (bundle b x v ⋆ F) m ∧ v = y := by
  framecalc [h]

theorem local_eqn_quantified (m : Mem 64) (a b : BitVec 64) (R : Mem 64 → Prop)
    (h : ∀ p u v, bundle p u v = (pt p u ⋆ pt (p + 8) v))
    (hm : (bundle a 1 2 ⋆ bundle b 3 4 ⋆ R) m) :
    ∃ F, (pt a 1 ⋆ pt (b + 8) 4 ⋆ F) m := by
  framecalc [h]

theorem local_eqn_partial_quant_egraph_tgt (m : Mem 64) (a b : BitVec 64) (R : Mem 64 → Prop)
    (hab : a = b) (h : ∀ u v, bundle a u v = (pt a u ⋆ pt (a + 8) v))
    (hm : (pt b 1 ⋆ pt (b + 8) 2 ⋆ R) m) :
    ∃ v F, (bundle b 1 v ⋆ F) m ∧ v = 2 := by
  framecalc [h]

theorem local_eqn_guarded (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (ha : a ≠ 0) (h : ∀ p, p ≠ 0 → optPt p = pt p 1) (hm : (optPt a ⋆ R) m) :
    (pt a 1 ⋆ R) m := by
  framecalc [h]

theorem local_eqn_emp_drop (m : Mem 64) (a b : BitVec 64)
    (h : optPt a = emp) (hm : (optPt a ⋆ pt b 1) m) :
    pt b 1 m := by
  framecalc [h]

theorem local_eqn_have_shadow (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h : decoy a = pt a 99) (hreal : bundle a 1 2 = (pt a 1 ⋆ pt (a + 8) 2))
    (hm : (bundle a 1 2 ⋆ R) m) :
    ∃ F, (pt a 1 ⋆ F) m := by
  have _ := h
  have h : bundle a 1 2 = (pt a 1 ⋆ pt (a + 8) 2) := hreal
  framecalc [h]

/-! ## 2. Local forward rules (`framecalc [→ h]`) -/

theorem local_fwd_simple_ground (m : Mem 64) (a : BitVec 64) (x : Nat) (R : Mem 64 → Prop)
    (h : ∀ m', box a x m' → pt a x m') (hm : (box a x ⋆ R) m) :
    (pt a x ⋆ R) m := by
  framecalc [→ h]

theorem local_fwd_simple_egraph (m : Mem 64) (a b : BitVec 64) (x : Nat) (R : Mem 64 → Prop)
    (hab : a = b) (h : ∀ m', box a x m' → pt a x m') (hm : (box b x ⋆ R) m) :
    (pt b x ⋆ R) m := by
  framecalc [→ h]

theorem local_fwd_partial_quant_egraph (m : Mem 64) (a b : BitVec 64) (R : Mem 64 → Prop)
    (hab : a = b) (h : ∀ v m', box a v m' → pt a v m') (hm : (box b 5 ⋆ R) m) :
    (pt b 5 ⋆ R) m := by
  framecalc [→ h]

theorem local_fwd_quantified_implicit_mem (m : Mem 64) (a b : BitVec 64) (R : Mem 64 → Prop)
    (h : ∀ {p : BitVec 64} {v : Nat} {m' : Mem 64}, box p v m' → pt p v m')
    (hm : (box a 3 ⋆ box b 4 ⋆ R) m) :
    ∃ F, (pt a 3 ⋆ pt b 4 ⋆ F) m := by
  framecalc [→ h]

theorem local_fwd_exists_pure (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h : ∀ m', secret a m' → ∃ v : Nat, v = 7 ∧ pt a v m') (hm : (secret a ⋆ R) m) :
    ∃ v F, (pt a v ⋆ F) m ∧ v = 7 := by
  framecalc [→ h]

theorem local_fwd_exists_no_pure (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h : ∀ m', secret a m' → ∃ v : Nat, pt a v m') (hm : (secret a ⋆ R) m) :
    ∃ v F, (pt a v ⋆ F) m := by
  framecalc [→ h]

theorem local_fwd_guarded (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (ha : a ≠ 0) (h : ∀ p, p ≠ 0 → ∀ m', optPt p m' → pt p 1 m') (hm : (optPt a ⋆ R) m) :
    (pt a 1 ⋆ R) m := by
  framecalc [→ h]

/-! ## 3. Local backward rules (`framecalc [← h]`) -/

theorem local_bwd_ground (m : Mem 64) (a : BitVec 64) (x y : Nat) (R : Mem 64 → Prop)
    (h : ∀ m', (pt a x ⋆ pt (a + 8) y) m' → pair a x y m')
    (hm : (pt a x ⋆ pt (a + 8) y ⋆ R) m) :
    (pair a x y ⋆ R) m := by
  framecalc [← h]

theorem local_bwd_ground_egraph (m : Mem 64) (a b : BitVec 64) (x y : Nat) (R : Mem 64 → Prop)
    (hab : a = b) (h : ∀ m', (pt a x ⋆ pt (a + 8) y) m' → pair a x y m')
    (hm : (pt b x ⋆ pt (b + 8) y ⋆ R) m) :
    (pair b x y ⋆ R) m := by
  framecalc [← h]

theorem local_bwd_partial_quant_egraph (m : Mem 64) (a b : BitVec 64) (R : Mem 64 → Prop)
    (hab : a = b) (h : ∀ u v m', (pt a u ⋆ pt (a + 8) v) m' → pair a u v m')
    (hm : (pt b 10 ⋆ pt (b + 8) 20 ⋆ R) m) :
    ∃ v F, (pair b 10 v ⋆ F) m ∧ v = 20 := by
  framecalc [← h]

theorem local_bwd_quantified_unknown (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h : ∀ p u v m', (pt p u ⋆ pt (p + 8) v) m' → pair p u v m')
    (hm : (pt a 10 ⋆ pt (a + 8) 20 ⋆ R) m) :
    ∃ u v F, (pair a u v ⋆ F) m ∧ u = 10 ∧ v = 20 := by
  framecalc [← h]

theorem local_bwd_later (m : Mem 64) (a : BitVec 64) (x : Nat) (R : Mem 64 → Prop)
    (hx : x = 5) (h : ∀ p v, Later (v = 5) → ∀ m', pt p v m' → box p v m')
    (hm : (pt a x ⋆ R) m) :
    (box a x ⋆ R) m := by
  framecalc [← h]

/-! ## 4. `sym =>` mode (`framecalc [...]` and `fframe [...]`) -/

theorem sym_framecalc_local_eqn (m : Mem 64) (a b : BitVec 64) (x y : Nat) (R : Mem 64 → Prop)
    (hab : a = b) (h : bundle a x y = (pt a x ⋆ pt (a + 8) y)) (hm : (bundle b x y ⋆ R) m) :
    ∃ F, (pt (b + 8) y ⋆ F) m := by
  sym => framecalc [h]

theorem sym_framecalc_local_eqn_quant (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h : ∀ p u v, bundle p u v = (pt p u ⋆ pt (p + 8) v)) (hm : (bundle a 5 6 ⋆ R) m) :
    ∃ F, (pt a 5 ⋆ pt (a + 8) 6 ⋆ F) m := by
  sym => framecalc [h]

theorem sym_fframe_local_fwd (m : Mem 64) (a : BitVec 64) (x : Nat) (R : Mem 64 → Prop)
    (h : ∀ m', box a x m' → pt a x m') (hm : (box a x ⋆ R) m) :
    (pt a x ⋆ R) m := by
  sym => fframe [→ h]

theorem sym_fframe_local_fwd_exists (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h : ∀ m', secret a m' → ∃ v : Nat, v = 9 ∧ pt a v m') (hm : (secret a ⋆ R) m) :
    ∃ v F, (pt a v ⋆ F) m ∧ v = 9 := by
  sym => fframe [→ h]

theorem sym_fframe_local_bwd (m : Mem 64) (a : BitVec 64) (x y : Nat) (R : Mem 64 → Prop)
    (h : ∀ m', (pt a x ⋆ pt (a + 8) y) m' → pair a x y m')
    (hm : (pt a x ⋆ pt (a + 8) y ⋆ R) m) :
    (pair a x y ⋆ R) m := by
  sym => fframe [← h]

theorem sym_fframe_using_and_local (m : Mem 64) (a : BitVec 64) (P Q : Mem 64 → Prop)
    (h : box a 1 = pt a 1) (_h1 : (box a 1 ⋆ P) m) (h2 : (Q ⋆ box a 1) m) :
    ∃ F, (pt a 1 ⋆ F) m := by
  sym => fframe using h2 [h]

theorem by_framecalc_using_type_and_local (m : Mem 64) (a : BitVec 64) (P Q : Mem 64 → Prop)
    (h : box a 1 = pt a 1) (_h1 : (box a 1 ⋆ P) m) (_h2 : (Q ⋆ box a 1) m) :
    ∃ F, (pt a 1 ⋆ F) m := by
  framecalc using ‹(Q ⋆ box a 1) m› [h]

abbrev FwdAlias (a : BitVec 64) (x : Nat) : Prop :=
  ∀ m' : Mem 64, box a x m' → pt a x m'

theorem local_fwd_abbrev_type (m : Mem 64) (a : BitVec 64) (x : Nat) (R : Mem 64 → Prop)
    (h : FwdAlias a x) (hm : (box a x ⋆ R) m) :
    (pt a x ⋆ R) m := by
  framecalc [→ h]

abbrev FwdImp (a : BitVec 64) (x : Nat) (m' : Mem 64) : Prop :=
  box a x m' → pt a x m'

theorem local_fwd_inner_abbrev (m : Mem 64) (a : BitVec 64) (x : Nat) (R : Mem 64 → Prop)
    (h : ∀ m', FwdImp a x m') (hm : (box a x ⋆ R) m) :
    (pt a x ⋆ R) m := by
  framecalc [→ h]

/-! ## 5. Mixing local rules, global rules, and `-global_rule` -/

def betaDef (p : BitVec 64) : Mem 64 → Prop := gamma p ⋆ pt p 0

theorem glob_beta_to_gamma (p : BitVec 64) (m : Mem 64) (h : betaDef p m) :
    (gamma p ⋆ pt p 0) m := h

def wrapDef (p : BitVec 64) : Mem 64 → Prop := decoy p

@[local framecalc]
theorem glob_wrap_eq (p : BitVec 64) : wrapDef p = decoy p := rfl

theorem mix_local_global_disable (m : Mem 64) (a b : BitVec 64) (R : Mem 64 → Prop)
    (h_ab : alpha a = betaDef a) (hm : (alpha a ⋆ region b 8 ⋆ R) m) :
    ∃ F, (gamma a ⋆ region b 8 ⋆ F) m := by
  framecalc [h_ab, → glob_beta_to_gamma, -FC.region_open]

theorem sym_mix_local_global_disable (m : Mem 64) (a b : BitVec 64) (R : Mem 64 → Prop)
    (h_ab : alpha a = betaDef a) (hm : (alpha a ⋆ region b 8 ⋆ R) m) :
    ∃ F, (gamma a ⋆ region b 8 ⋆ F) m := by
  sym => fframe [h_ab, → glob_beta_to_gamma, -FC.region_open]

theorem local_override_disabled_global (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h_wrap : wrapDef a = pt a 42) (hm : (wrapDef a ⋆ R) m) :
    (pt a 42 ⋆ R) m := by
  framecalc [-glob_wrap_eq, h_wrap]

theorem local_shadows_global_same_name (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (glob_wrap_eq : wrapDef a = pt a 77) (hm : (wrapDef a ⋆ R) m) :
    (pt a 77 ⋆ R) m := by
  framecalc [-FCLocalRuleTest.glob_wrap_eq, glob_wrap_eq]

theorem mix_local_with_std_cell (m : Mem 64) (a : BitVec 64) (v : BitVec 64) (R : Mem 64 → Prop)
    (h_cell : alpha a = cell64 a v) (hm : (alpha a ⋆ R) m) :
    ∃ bs F, (bytes a bs ⋆ F) m ∧ bs.length = 8 := by
  framecalc [h_cell]

/-! ## 6. Repack through `ruleFold` with a local equation rule -/

local syntax (name := localRepackTerm) "local_repack" : term

open Lean Meta Elab Term in
@[local term_elab localRepackTerm] meta def elabLocalRepack : TermElab := fun _ _ => do
  let lctx ← getLCtx
  let some m := lctx.findFromUserName? `m | throwError "no m"
  let some a := lctx.findFromUserName? `a | throwError "no a"
  let some h := lctx.findFromUserName? `h | throwError "no h"
  let some hm := lctx.findFromUserName? `hm | throwError "no hm"
  let rule ← FC.analyzeRuleExpr h.userName h.toExpr .eqn none
  let goalTy ← mkAppM ``bundle #[a.toExpr, mkNatLit 1, mkNatLit 2, m.toExpr]
  let root ← mkFreshExprSyntheticOpaqueMVar goalTy
  let residual ← FC.runSession root.mvarId! { extra := #[rule] } do
    let RTy ← FC.withCtx do mkArrow (← inferType m.toExpr) (mkSort .zero)
    let F ← FC.newUnknown RTy `F
    let tgt ← FC.withCtx do
      let a8 ← mkAppM ``HAdd.hAdd #[a.toExpr, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit 8]]
      mkAppM ``Std.ExtHashMap.sep #[← mkAppM ``pt #[a8, mkNatLit 2], F]
    let sub ← FC.newUnknown (mkApp tgt m.toExpr) `h_sub (kind := .syntheticOpaque)
    let steps ← FC.frameTaskGoal sub.mvarId! (some hm.toExpr)
    FC.repackIn steps sub
  unless residual.isEmpty do throwError "unexpected residual goals"
  instantiateMVars root

theorem local_eqn_repack (m : Mem 64) (a : BitVec 64)
    (h : bundle a 1 2 = (pt a 1 ⋆ pt (a + 8) 2)) (hm : bundle a 1 2 m) :
    bundle a 1 2 m := local_repack

/-! ## 7. Negative diagnostics -/

-- Fixed-heap forward rule is rejected with a clear message.
/-- error: @[framecalc →]: forward rules must be quantified over the heap -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (x : Nat) (R : Mem 64 → Prop)
    (h : box a x m → pt a x m) (hm : (box a x ⋆ R) m) : (pt a x ⋆ R) m := by
  framecalc [→ h]

-- Fixed-heap backward rule is rejected with a clear message.
/-- error: @[framecalc ←]: backward rules must be quantified over the heap -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (x : Nat) (R : Mem 64 → Prop)
    (h : pt a x m → box a x m) (hm : (pt a x ⋆ R) m) : (box a x ⋆ R) m := by
  framecalc [← h]

-- Heap binder not immediately preceding the heap premise is rejected accurately.
/-- must immediately precede the heap premise -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h : ∀ (m' : Mem 64) (p : BitVec 64), box p 1 m' → pt p 1 m')
    (hm : (box a 1 ⋆ R) m) : (pt a 1 ⋆ R) m := by
  framecalc [→ h]

-- Fixed/different conclusion heap in a forward rule is rejected at analysis time.
/-- error: @[framecalc →]: conclusion heap `m0` must be the quantified heap -/
#guard_msgs (substring := true) in
example (m m0 : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h : ∀ m', box a 1 m' → pt a 1 m0) (hm : (box a 1 ⋆ R) m) : (pt a 1 ⋆ R) m := by
  framecalc [→ h]

-- Pure (non-heap) conclusion in a forward rule is rejected at analysis time.
/-- is not a heap predicate application on -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a b : BitVec 64) (R : Mem 64 → Prop)
    (h : ∀ m', box a 1 m' → a = b) (hm : (box a 1 ⋆ R) m) : (pt a 1 ⋆ R) m := by
  framecalc [→ h]

-- Forward conclusion predicate capturing the quantified heap is rejected at analysis time.
opaque badHeapPred : Mem 64 → Mem 64 → Prop

/-- cannot capture heap -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h : ∀ m', box a 1 m' → badHeapPred m' m') (hm : (box a 1 ⋆ R) m) : (pt a 1 ⋆ R) m := by
  framecalc [→ h]

-- Backward premise predicate capturing the quantified heap is rejected at analysis time.
/-- cannot capture heap -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (R : Mem 64 → Prop)
    (h : ∀ m', badHeapPred m' m' → box a 1 m') (hm : (pt a 1 ⋆ R) m) : (box a 1 ⋆ R) m := by
  framecalc [← h]

-- Non-heap-predicate local equation is rejected.
/-- error: @[framecalc]: expected an equation between heap predicates -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a b : BitVec 64) (h : a = b) (hm : pt a 1 m) : pt b 1 m := by
  framecalc [h]

-- Without passing `[h]`, the local equation is NOT used.
/-- error: framecalc: no hypothesis frames -/
#guard_msgs (substring := true) in
example (m : Mem 64) (a : BitVec 64) (x y : Nat) (R : Mem 64 → Prop)
    (h : bundle a x y = (pt a x ⋆ pt (a + 8) y)) (hm : (bundle a x y ⋆ R) m) :
    ∃ F, (pt a x ⋆ F) m := by
  framecalc

/-! ## 8. Axiom audit (`<= std3`) -/

open Lean in
#eval show MetaM Unit from do
  let std3 : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let thms : Array Name := #[
    ``local_eqn_ground_src, ``local_eqn_ground_tgt, ``local_eqn_ground_egraph_src,
    ``local_eqn_ground_egraph_tgt, ``local_eqn_quantified, ``local_eqn_partial_quant_egraph_tgt,
    ``local_eqn_guarded, ``local_eqn_emp_drop, ``local_eqn_have_shadow,
    ``local_fwd_simple_ground, ``local_fwd_simple_egraph, ``local_fwd_partial_quant_egraph,
    ``local_fwd_quantified_implicit_mem, ``local_fwd_exists_pure, ``local_fwd_exists_no_pure,
    ``local_fwd_guarded, ``local_bwd_ground, ``local_bwd_ground_egraph,
    ``local_bwd_partial_quant_egraph, ``local_bwd_quantified_unknown, ``local_bwd_later,
    ``sym_framecalc_local_eqn, ``sym_framecalc_local_eqn_quant, ``sym_fframe_local_fwd,
    ``sym_fframe_local_fwd_exists, ``sym_fframe_local_bwd, ``sym_fframe_using_and_local,
    ``by_framecalc_using_type_and_local, ``local_fwd_abbrev_type, ``local_fwd_inner_abbrev,
    ``mix_local_global_disable, ``sym_mix_local_global_disable, ``local_override_disabled_global,
    ``local_shadows_global_same_name, ``mix_local_with_std_cell, ``local_eqn_repack
  ]
  for n in thms do
    let axs ← collectAxioms n
    for ax in axs do
      unless std3.contains ax do
        throwError "non-std3 axiom {ax} in {n}"

end FCLocalRuleTest
