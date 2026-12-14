/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Query.Ref.Syntax
public import LeanQbe.T.Examples.BRep.Query.Ref.Semantics
public import LeanQbe.T.Examples.BRep.Query.Ref.Demos
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Tier-1 Pure Lean `wp` / `Wp` Proofs for B-Rep Query (`BRep/Query/Proofs/QueryExamples.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `[M4]`-clean) metatheory and demo verification theorems
for the first-order PHOAS geometry query language:
* `wp_mono` & `wp_iff_Wp`: monotonicity of `wp` and exact equivalence `wp e Q ↔ Wp e Q`.
* Positive & negative `thePoint2D` soundness (`thePoint2D_unique_sound`,
  `thePoint2D_ambiguous_unsat`, `thePoint2D_inconsistent_unsat`) and v0.2 general 0-D
  semi-algebraic `theSolve` / `forEachSolve` soundness & fail-closed theorems
  (`theSolve_unique_sound`, `theSolve_ambiguous_unsat`, `theSolve_inconsistent_unsat`,
  `forEachSolve_sound`, `theSolve_linear_2d_unique`, `theSolve_posdim_line_unsat`).
* `forEachPoint2D` 2-point circle-line soundness (`forEachPoint2D_circle_line_two_pts`).
* Subspace topology separation (`emptyInterior3_planeZ0`, `regularize_planeZ0_empty`,
  `regularizeIn_planeZ0_square_preserved`, `touchSet_stacked_boxes_planeZ0`).
* Parameterized `#validRange` interval invariance (`validRange_interval_iff`,
  `validRange_interval_invariant`).
* Bracket demo exact algebraic valid domain (`bracket_valid_domain_open_0_20`,
  `bracket_barrier_ok`, `bracket_valid_at_10`, `bracket_invalid_at_0`, `bracket_invalid_at_20`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Query.Ref

/-! ## 1. Weakest-Precondition Monotonicity & `wp ↔ Wp` Equivalence -/

private theorem setEq3_eq {S T : Set3} (h : SetEq3 S T) : S = T :=
  funext fun p => propext (h p)

private theorem seqWp_mono {α β : Type}
    {step : α → (β → Prop) → Prop}
    (hstep : ∀ x {R1 R2 : β → Prop}, (∀ y, R1 y → R2 y) → step x R1 → step x R2) :
    ∀ (xs : List α) {Q1 Q2 : List β → Prop},
      (∀ ys, Q1 ys → Q2 ys) → seqWp step xs Q1 → seqWp step xs Q2
  | [], _, _, himpl, h => himpl [] h
  | x :: xs, _, _, himpl, h =>
    hstep x (fun y hy => seqWp_mono hstep xs (fun ys hys => himpl (y :: ys) hys) hy) h

mutual
  private theorem wp_mono_aux {t : GTy} :
      ∀ (e : GExpr GTy.denote t) {Q1 Q2 : t.denote → Prop},
        (∀ v, Q1 v → Q2 v) → wp e Q1 → wp e Q2
    | .var _, _, _, himpl, h => himpl _ h
    | .litRat _, _, _, himpl, h => himpl _ h
    | .unitVal, _, _, himpl, h => himpl _ h
    | .mkPair e1 e2, _, _, himpl, h =>
      wp_mono_aux e1 (fun v1 h1 => wp_mono_aux e2 (fun v2 h2 => himpl (v1, v2) h2) h1) h
    | .fst e, _, _, himpl, h =>
      wp_mono_aux e (fun p hp => himpl p.1 hp) h
    | .snd e, _, _, himpl, h =>
      wp_mono_aux e (fun p hp => himpl p.2 hp) h
    | .addR a b, _, _, himpl, h =>
      wp_mono_aux a (fun x hx => wp_mono_aux b (fun y hy => himpl (x + y) hy) hx) h
    | .subR a b, _, _, himpl, h =>
      wp_mono_aux a (fun x hx => wp_mono_aux b (fun y hy => himpl (x - y) hy) hx) h
    | .mulR a b, _, _, himpl, h =>
      wp_mono_aux a (fun x hx => wp_mono_aux b (fun y hy => himpl (x * y) hy) hx) h
    | .negR a, _, _, himpl, h =>
      wp_mono_aux a (fun x hx => himpl (-x) hx) h
    | .letIn e1 k, _, _, himpl, h =>
      wp_mono_aux e1 (fun v hv => wp_mono_aux (k v) himpl hv) h
    | .box3 _ _ _ _ _ _, _, _, himpl, h => by
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hQ⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, himpl _ hQ⟩
    | .cylZ _ _ _ _ _, _, _, himpl, h => by
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, hQ⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, himpl _ hQ⟩
    | .coneZ _ _ _ _ _ _, _, _, himpl, h => by
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hQ⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, himpl _ hQ⟩
    | .sphere _ _ _ _, _, _, himpl, h => by
      rcases h with ⟨h1, h2, h3, h4, h5, hQ⟩
      exact ⟨h1, h2, h3, h4, h5, himpl _ hQ⟩
    | .extrudePolyZ _ _ _, _, _, himpl, h => by
      rcases h with ⟨h1, h2, h3, h4, h5, hQ⟩
      exact ⟨h1, h2, h3, h4, h5, himpl _ hQ⟩
    | .csg op a b, _, _, himpl, h =>
      wp_mono_aux a (fun A hA => wp_mono_aux b (fun B hB => himpl (RegOp op A B) hB) hA) h
    | .unionAll xs, _, _, himpl, h =>
      wpSetList_mono_aux xs (fun sets hs => himpl (regUnionList sets) hs) h
    | .thePoint2D _ k, _, _, himpl, h => by
      rcases h with ⟨p, hp, huniq, hk⟩
      exact ⟨p, hp, huniq, wp_mono_aux (k p) himpl hk⟩
    | .forEachPoint2D _ body, _, _, himpl, h => by
      rcases h with ⟨pts, hnd, hmem, hseq⟩
      exact ⟨pts, hnd, hmem,
        seqWp_mono (fun p _ _ hi hs => wp_mono_aux (body p) hi hs) pts
          (fun sets hs => himpl (regUnionList sets) hs) hseq⟩
    | .theSolve _ kCont, _, _, himpl, h => by
      rcases h with ⟨xs, hxs, huniq, hk⟩
      exact ⟨xs, hxs, huniq, wp_mono_aux (kCont xs) himpl hk⟩
    | .forEachSolve _ body, _, _, himpl, h => by
      rcases h with ⟨sols, hnd, hmem, hseq⟩
      exact ⟨sols, hnd, hmem,
        seqWp_mono (fun xs _ _ hi hs => wp_mono_aux (body xs) hi hs) sols
          (fun sets hs => himpl (regUnionList sets) hs) hseq⟩
    | .theTouchLine a b k, _, _, himpl, h =>
      wp_mono_aux a (fun A hA => wp_mono_aux b (fun B hB =>
        let ⟨seg, htl, huniq, hk⟩ := hB
        ⟨seg, htl, huniq, wp_mono_aux (k seg) himpl hk⟩) hA) h
    | .theTouchFace a b k, _, _, himpl, h =>
      wp_mono_aux a (fun A hA => wp_mono_aux b (fun B hB =>
        let ⟨F, htf, huniq, hk⟩ := hB
        ⟨F, htf, huniq, wp_mono_aux (k F) himpl hk⟩) hA) h
    | .topFace _ s k, _, _, himpl, h =>
      wp_mono_aux s (fun S hS =>
        let ⟨F, htf, huniq, hk⟩ := hS
        ⟨F, htf, huniq, wp_mono_aux (k F) himpl hk⟩) h

  private theorem wpSetList_mono_aux :
      ∀ (xs : List (GExpr GTy.denote .set)) {Q1 Q2 : List Set3 → Prop},
        (∀ ys, Q1 ys → Q2 ys) → wpSetList xs Q1 → wpSetList xs Q2
    | [], _, _, himpl, h => himpl [] h
    | e :: rest, _, _, himpl, h =>
      wp_mono_aux e
        (fun S hS => wpSetList_mono_aux rest (fun Ss hSs => himpl (S :: Ss) hSs) hS) h
end

/-- Monotonicity of the recursive weakest precondition `wp`. -/
public theorem wp_mono {t : GTy} (e : GExpr GTy.denote t)
    {Q1 Q2 : t.denote → Prop} (himpl : ∀ v, Q1 v → Q2 v)
    (h : wp e Q1) : wp e Q2 :=
  wp_mono_aux e himpl h

private theorem seqWp_to_WpForEach
    {body : CReal × CReal → GExpr GTy.denote .set}
    (hbody : ∀ p R, wp (body p) R → Wp (body p) R) :
    ∀ (pts : List (CReal × CReal)) (Q : List Set3 → Prop),
      seqWp (fun p R => wp (body p) R) pts Q → WpForEach pts body Q
  | [], _, h => .nil h
  | p :: ps, Q, h =>
    .cons (hbody p _ h) fun S hS =>
      seqWp_to_WpForEach hbody ps (fun Ss => Q (S :: Ss)) hS

private theorem seqWp_to_WpForEachSolve {k : Nat}
    {body : (gVecR k).denote → GExpr GTy.denote .set}
    (hbody : ∀ xs R, wp (body xs) R → Wp (body xs) R) :
    ∀ (sols : List (gVecR k).denote) (Q : List Set3 → Prop),
      seqWp (fun xs R => wp (body xs) R) sols Q → WpForEachSolve sols body Q
  | [], _, h => .nil h
  | xs :: xss, Q, h =>
    .cons (hbody xs _ h) fun S hS =>
      seqWp_to_WpForEachSolve hbody xss (fun Ss => Q (S :: Ss)) hS

mutual
  private theorem wp_to_Wp {t : GTy} :
      ∀ (e : GExpr GTy.denote t) (Q : t.denote → Prop), wp e Q → Wp e Q
    | .var _, _, h => .var h
    | .litRat _, _, h => .litRat h
    | .unitVal, _, h => .unitVal h
    | .mkPair e1 e2, _, h =>
      .mkPair (wp_to_Wp e1 _ h) (fun _ hv1 => wp_to_Wp e2 _ hv1)
    | .fst e, _, h => .fst (wp_to_Wp e _ h)
    | .snd e, _, h => .snd (wp_to_Wp e _ h)
    | .addR a b, _, h => .addR (wp_to_Wp a _ h) (fun _ hx => wp_to_Wp b _ hx)
    | .subR a b, _, h => .subR (wp_to_Wp a _ h) (fun _ hx => wp_to_Wp b _ hx)
    | .mulR a b, _, h => .mulR (wp_to_Wp a _ h) (fun _ hx => wp_to_Wp b _ hx)
    | .negR a, _, h => .negR (wp_to_Wp a _ h)
    | .letIn e1 k, _, h =>
      .letIn (wp_to_Wp e1 _ h) (fun v hv => wp_to_Wp (k v) _ hv)
    | .box3 _ _ _ _ _ _, _, h => by
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hQ⟩
      exact .box3 h1 h2 h3 h4 h5 h6 h7 h8 h9 hQ
    | .cylZ _ _ _ _ _, _, h => by
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, hQ⟩
      exact .cylZ h1 h2 h3 h4 h5 h6 h7 hQ
    | .coneZ _ _ _ _ _ _, _, h => by
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hQ⟩
      exact .coneZ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hQ
    | .sphere _ _ _ _, _, h => by
      rcases h with ⟨h1, h2, h3, h4, h5, hQ⟩
      exact .sphere h1 h2 h3 h4 h5 hQ
    | .extrudePolyZ _ _ _, _, h => by
      rcases h with ⟨h1, h2, h3, h4, h5, hQ⟩
      exact .extrudePolyZ h1 h2 h3 h4 h5 hQ
    | .csg _ a b, _, h =>
      .csg (wp_to_Wp a _ h) (fun _ hA => wp_to_Wp b _ hA)
    | .unionAll xs, _, h =>
      .unionAll (wpSetList_to_WpSetList xs _ h)
    | .thePoint2D _ k, _, h => by
      rcases h with ⟨p, hp, huniq, hk⟩
      exact .thePoint2D p hp huniq (wp_to_Wp (k p) _ hk)
    | .forEachPoint2D _ body, _, h => by
      rcases h with ⟨pts, hnd, hmem, hseq⟩
      exact .forEachPoint2D pts hnd hmem
        (seqWp_to_WpForEach (fun p R hr => wp_to_Wp (body p) R hr) pts _ hseq)
    | .theSolve _ kCont, _, h => by
      rcases h with ⟨xs, hxs, huniq, hk⟩
      exact .theSolve xs hxs huniq (wp_to_Wp (kCont xs) _ hk)
    | .forEachSolve _ body, _, h => by
      rcases h with ⟨sols, hnd, hmem, hseq⟩
      exact .forEachSolve sols hnd hmem
        (seqWp_to_WpForEachSolve (fun xs R hr => wp_to_Wp (body xs) R hr) sols _ hseq)
    | .theTouchLine a b k, _, h =>
      .theTouchLine (wp_to_Wp a _ h) (fun _ hA => wp_to_Wp b _ hA)
        (fun _ _ _ ⟨seg, htl, huniq, _⟩ => ⟨seg, htl, huniq⟩)
        (fun _ _ seg' _ ⟨seg, _, huniq, hk⟩ htl' => by
          have heq : seg' = seg := huniq seg' htl'
          rw [heq]
          exact wp_to_Wp (k seg) _ hk)
    | .theTouchFace a b k, _, h =>
      .theTouchFace (wp_to_Wp a _ h) (fun _ hA => wp_to_Wp b _ hA)
        (fun _ _ _ ⟨F, htf, huniq, _⟩ => ⟨F, htf, huniq⟩)
        (fun _ _ F' _ ⟨F, _, huniq, hk⟩ htf' => by
          have heq : F' = F := setEq3_eq (huniq F' htf')
          rw [heq]
          exact wp_to_Wp (k F) _ hk)
    | .topFace _ s k, _, h =>
      .topFace (wp_to_Wp s _ h)
        (fun _ ⟨F, htf, huniq, _⟩ => ⟨F, htf, huniq⟩)
        (fun _ F' ⟨F, _, huniq, hk⟩ htf' => by
          have heq : F' = F := setEq3_eq (huniq F' htf')
          rw [heq]
          exact wp_to_Wp (k F) _ hk)

  private theorem wpSetList_to_WpSetList :
      ∀ (xs : List (GExpr GTy.denote .set)) (Q : List Set3 → Prop),
        wpSetList xs Q → WpSetList xs Q
    | [], _, h => .nil h
    | e :: rest, Q, h =>
      .cons (wp_to_Wp e _ h) fun S hS =>
        wpSetList_to_WpSetList rest (fun Ss => Q (S :: Ss)) hS
end

mutual
  private theorem Wp_to_wp :
      ∀ {t : GTy} {e : GExpr GTy.denote t} {Q : t.denote → Prop},
        Wp e Q → wp e Q
    | _, _, _, .var h => h
    | _, _, _, .litRat h => h
    | _, _, _, .unitVal h => h
    | _, _, _, @Wp.mkPair _ _ e1 _ _ _ h1 h2 =>
      wp_mono e1 (fun v1 hv1 => Wp_to_wp (h2 v1 hv1)) (Wp_to_wp h1)
    | _, _, _, @Wp.fst _ _ e _ h => @Wp_to_wp _ e _ h
    | _, _, _, @Wp.snd _ _ e _ h => @Wp_to_wp _ e _ h
    | _, _, _, @Wp.addR a _ _ _ h1 h2 =>
      wp_mono a (fun x hx => Wp_to_wp (h2 x hx)) (Wp_to_wp h1)
    | _, _, _, @Wp.subR a _ _ _ h1 h2 =>
      wp_mono a (fun x hx => Wp_to_wp (h2 x hx)) (Wp_to_wp h1)
    | _, _, _, @Wp.mulR a _ _ _ h1 h2 =>
      wp_mono a (fun x hx => Wp_to_wp (h2 x hx)) (Wp_to_wp h1)
    | _, _, _, @Wp.negR a _ h => @Wp_to_wp _ a _ h
    | _, _, _, @Wp.letIn _ _ e1 _ _ _ h1 h2 =>
      wp_mono e1 (fun v hv => Wp_to_wp (h2 v hv)) (Wp_to_wp h1)
    | _, _, _, .box3 h1 h2 h3 h4 h5 h6 h7 h8 h9 hQ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hQ⟩
    | _, _, _, .cylZ h1 h2 h3 h4 h5 h6 h7 hQ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, hQ⟩
    | _, _, _, .coneZ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hQ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hQ⟩
    | _, _, _, .sphere h1 h2 h3 h4 h5 hQ =>
      ⟨h1, h2, h3, h4, h5, hQ⟩
    | _, _, _, .extrudePolyZ h1 h2 h3 h4 h5 hQ =>
      ⟨h1, h2, h3, h4, h5, hQ⟩
    | _, _, _, @Wp.csg _ a _ _ _ h1 h2 =>
      wp_mono a (fun A hA => Wp_to_wp (h2 A hA)) (Wp_to_wp h1)
    | _, _, _, .unionAll hxs => WpSetList_to_wpSetList hxs
    | _, _, _, .thePoint2D p hp huniq hk => ⟨p, hp, huniq, Wp_to_wp hk⟩
    | _, _, _, .forEachPoint2D pts hnd hmem hfe =>
      ⟨pts, hnd, hmem, WpForEach_to_seqWp hfe⟩
    | _, _, _, .theSolve xs hxs huniq hk => ⟨xs, hxs, huniq, Wp_to_wp hk⟩
    | _, _, _, .forEachSolve sols hnd hmem hfe =>
      ⟨sols, hnd, hmem, WpForEachSolve_to_seqWp hfe⟩
    | _, _, _, @Wp.theTouchLine a b _ _ _ _ _ ha hb hex hk =>
      wp_mono a (fun A hA =>
        wp_mono b (fun B hB =>
          let ⟨seg, htl, huniq⟩ := hex A B hA hB
          ⟨seg, htl, huniq, Wp_to_wp (hk A B seg hA hB htl)⟩)
          (Wp_to_wp (hb A hA)))
        (Wp_to_wp ha)
    | _, _, _, @Wp.theTouchFace a b _ _ _ _ _ ha hb hex hk =>
      wp_mono a (fun A hA =>
        wp_mono b (fun B hB =>
          let ⟨F, htf, huniq⟩ := hex A B hA hB
          ⟨F, htf, huniq, Wp_to_wp (hk A B F hA hB htf)⟩)
          (Wp_to_wp (hb A hA)))
        (Wp_to_wp ha)
    | _, _, _, @Wp.topFace _ s _ _ _ _ hs hex hk =>
      wp_mono s (fun S hS =>
        let ⟨F, htf, huniq⟩ := hex S hS
        ⟨F, htf, huniq, Wp_to_wp (hk S F hS htf)⟩)
        (Wp_to_wp hs)

  private theorem WpSetList_to_wpSetList :
      ∀ {xs : List (GExpr GTy.denote .set)} {Q : List Set3 → Prop},
        WpSetList xs Q → wpSetList xs Q
    | _, _, .nil h => h
    | _, _, @WpSetList.cons e _ _ _ he hrest =>
      wp_mono e (fun S hS => WpSetList_to_wpSetList (hrest S hS)) (Wp_to_wp he)

  private theorem WpForEach_to_seqWp :
      ∀ {pts : List (CReal × CReal)}
        {body : CReal × CReal → GExpr GTy.denote .set}
        {Q : List Set3 → Prop},
        WpForEach pts body Q → seqWp (fun p R => wp (body p) R) pts Q
    | _, _, _, .nil h => h
    | _, _, _, @WpForEach.cons p _ body _ _ hp hps =>
      wp_mono (body p) (fun S hS => WpForEach_to_seqWp (hps S hS)) (Wp_to_wp hp)

  private theorem WpForEachSolve_to_seqWp :
      ∀ {k : Nat} {sols : List (gVecR k).denote}
        {body : (gVecR k).denote → GExpr GTy.denote .set}
        {Q : List Set3 → Prop},
        WpForEachSolve sols body Q → seqWp (fun xs R => wp (body xs) R) sols Q
    | _, _, _, _, .nil h => h
    | _, _, _, _, @WpForEachSolve.cons _ xs _ body _ _ hxs hxss =>
      wp_mono (body xs) (fun S hS => WpForEachSolve_to_seqWp (hxss S hS)) (Wp_to_wp hxs)
end

/-- Exact equivalence between recursive `wp` and strictly-positive inductive `Wp`. -/
public theorem wp_iff_Wp {t : GTy} (e : GExpr GTy.denote t) (Q : t.denote → Prop) :
    wp e Q ↔ Wp e Q :=
  ⟨wp_to_Wp e Q, Wp_to_wp⟩

/-! ## 2. Positive & Negative `thePoint2D` Soundness & `forEachPoint2D` -/

/-- Positive `thePoint2D` test: `x = 10 ∧ y = 10` succeeds uniquely at `(10, 10)`. -/
public theorem thePoint2D_unique_sound {b : GTy}
    (k : CReal × CReal → GExpr GTy.denote b) (Q : b.denote → Prop) :
    wp (.thePoint2D
      [.lineEq (.rat 1) (.rat 0) (.rat (-10)),
       .lineEq (.rat 0) (.rat 1) (.rat (-10))] k) Q ↔
    wp (k (CReal.ofRat 10, CReal.ofRat 10)) Q := by
  let cs : List (Pred2D GTy.denote) :=
    [.lineEq (.rat 1) (.rat 0) (.rat (-10)),
     .lineEq (.rat 0) (.rat 1) (.rat (-10))]
  have hchar : ∀ q : CReal × CReal,
      Pred2D.allHolds cs q ↔ q = (CReal.ofRat 10, CReal.ofRat 10) := by
    intro q
    constructor
    · intro hq
      have h1 := (hq (.lineEq (.rat 1) (.rat 0) (.rat (-10))) (by simp [cs])).2
      have h2 := (hq (.lineEq (.rat 0) (.rat 1) (.rat (-10))) (by simp [cs])).2
      dsimp only [RealExpr.eval] at h1 h2
      have hx : q.1 = CReal.ofRat 10 := by grind
      have hy : q.2 = CReal.ofRat 10 := by grind
      rcases q with ⟨qx, qy⟩
      simp only at hx hy
      rw [hx, hy]
    · intro heq
      rw [heq]
      intro c hc
      simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
        dsimp only [RealExpr.eval]; grind
      · refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
        dsimp only [RealExpr.eval]; grind
  constructor
  · rintro ⟨p, hp, _, hk⟩
    have hpeq : p = (CReal.ofRat 10, CReal.ofRat 10) := (hchar p).mp hp
    rwa [hpeq] at hk
  · intro hk
    exact ⟨(CReal.ofRat 10, CReal.ofRat 10), (hchar _).mpr rfl,
      fun q hq => (hchar q).mp hq, hk⟩

/-- Helper characterizing the two exact intersections of `x^2 + y^2 = 20^2` and `y = 0`. -/
private theorem circle20_lineY0_char (q : CReal × CReal) :
    Pred2D.allHolds
      [.circleEq (.rat 0) (.rat 0) (.rat 20),
       .lineEq (.rat 0) (.rat 1) (.rat 0)] q ↔
    q = (CReal.ofRat 20, (0 : CReal)) ∨ q = (CReal.ofRat (-20), (0 : CReal)) := by
  let cs : List (Pred2D GTy.denote) :=
    [.circleEq (.rat 0) (.rat 0) (.rat 20),
     .lineEq (.rat 0) (.rat 1) (.rat 0)]
  constructor
  · intro hq
    have hc := (hq (.circleEq (.rat 0) (.rat 0) (.rat 20)) (by simp)).2
    have hl := (hq (.lineEq (.rat 0) (.rat 1) (.rat 0)) (by simp)).2
    dsimp only [RealExpr.eval] at hc hl
    have hy : q.2 = (0 : CReal) := by grind
    have hfac : (q.1 - CReal.ofRat 20) * (q.1 - CReal.ofRat (-20)) = 0 := by grind
    rcases CReal.mul_eq_zero_iff.mp hfac with h1 | h2
    · left
      have hx : q.1 = CReal.ofRat 20 := by grind
      rcases q with ⟨qx, qy⟩; simp only at hx hy; rw [hx, hy]
    · right
      have hx : q.1 = CReal.ofRat (-20) := by grind
      rcases q with ⟨qx, qy⟩; simp only at hx hy; rw [hx, hy]
  · intro hdisj c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hdisj with rfl | rfl <;> rcases hc with rfl | rfl
    · refine ⟨⟨trivial, trivial, trivial, (CReal.ofRat_le_iff 0 20).mpr (by decide)⟩, ?_⟩
      dsimp only [RealExpr.eval]; grind
    · refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
      dsimp only [RealExpr.eval]; grind
    · refine ⟨⟨trivial, trivial, trivial, (CReal.ofRat_le_iff 0 20).mpr (by decide)⟩, ?_⟩
      dsimp only [RealExpr.eval]; grind
    · refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
      dsimp only [RealExpr.eval]; grind

/-- Negative `thePoint2D` test: `x^2 + y^2 = 400 ∧ y = 0` has two distinct solutions
`(20, 0)` and `(-20, 0)`, so `thePoint2D` fails closed (`¬ wp ... Q`). -/
public theorem thePoint2D_ambiguous_unsat {b : GTy}
    (k : CReal × CReal → GExpr GTy.denote b) (Q : b.denote → Prop) :
    ¬ wp (.thePoint2D
      [.circleEq (.rat 0) (.rat 0) (.rat 20),
       .lineEq (.rat 0) (.rat 1) (.rat 0)] k) Q := by
  rintro ⟨p, _, huniq, _⟩
  have h1 : (CReal.ofRat 20, (0 : CReal)) = p :=
    huniq _ ((circle20_lineY0_char _).mpr (Or.inl rfl))
  have h2 : (CReal.ofRat (-20), (0 : CReal)) = p :=
    huniq _ ((circle20_lineY0_char _).mpr (Or.inr rfl))
  have heq : CReal.ofRat 20 = CReal.ofRat (-20) :=
    congrArg Prod.fst (h1.trans h2.symm)
  have hrat : (20 : Rat) = (-20 : Rat) := CReal.ofRat_inj.mp heq
  exact absurd hrat (by decide)

/-- Negative `thePoint2D` test: `x = 0 ∧ x - 1 = 0` is inconsistent, so `thePoint2D`
fails closed (`¬ wp ... Q`). -/
public theorem thePoint2D_inconsistent_unsat {b : GTy}
    (k : CReal × CReal → GExpr GTy.denote b) (Q : b.denote → Prop) :
    ¬ wp (.thePoint2D
      [.lineEq (.rat 1) (.rat 0) (.rat 0),
       .lineEq (.rat 1) (.rat 0) (.rat (-1))] k) Q := by
  rintro ⟨p, hp, _, _⟩
  have h1 := (hp (.lineEq (.rat 1) (.rat 0) (.rat 0)) (by simp)).2
  have h2 := (hp (.lineEq (.rat 1) (.rat 0) (.rat (-1))) (by simp)).2
  dsimp only [RealExpr.eval] at h1 h2
  have h01 : (0 : CReal) = (1 : CReal) := by grind
  exact CReal.one_ne_zero h01.symm

/-- `forEachPoint2D` soundness on `x^2 + y^2 = 400 ∧ y = 0`: exact 2-element `Nodup`
witness list `[(20, 0), (-20, 0)]`, lifting body postconditions to `forEachPoint2D`. -/
public theorem forEachPoint2D_circle_line_two_pts
    (body : CReal × CReal → GExpr GTy.denote .set) (Q : Set3 → Prop)
    (hbody : wp (body (CReal.ofRat 20, (0 : CReal))) (fun S1 =>
      wp (body (CReal.ofRat (-20), (0 : CReal))) (fun S2 =>
        Q (RegUnion S1 (RegUnion S2 (fun _ => False)))))) :
    wp (.forEachPoint2D
      [.circleEq (.rat 0) (.rat 0) (.rat 20),
       .lineEq (.rat 0) (.rat 1) (.rat 0)] body) Q := by
  let p1 : CReal × CReal := (CReal.ofRat 20, (0 : CReal))
  let p2 : CReal × CReal := (CReal.ofRat (-20), (0 : CReal))
  have hne : p1 ≠ p2 := by
    intro h
    have hrat : (20 : Rat) = (-20 : Rat) := CReal.ofRat_inj.mp (congrArg Prod.fst h)
    exact absurd hrat (by decide)
  refine ⟨[p1, p2], ?_, ?_, hbody⟩
  · simp [List.nodup_cons, hne]
  · intro q
    rw [circle20_lineY0_char q]
    simp [p1, p2]

/-! ## 2b. General 0-D Polynomial System (`theSolve` / `forEachSolve`) Soundness -/

/-- Positive `theSolve` soundness: when `sys` holds uniquely at `xs0`,
`wp (.theSolve sys kCont) Q` is equivalent to `wp (kCont xs0) Q`. -/
public theorem theSolve_unique_sound {k : Nat} {b : GTy}
    (sys : PolySystem GTy.denote k) (xs0 : (gVecR k).denote)
    (huniq : ∀ ys : (gVecR k).denote, sys.holds ys ↔ ys = xs0)
    (kCont : (gVecR k).denote → GExpr GTy.denote b) (Q : b.denote → Prop) :
    wp (.theSolve sys kCont) Q ↔ wp (kCont xs0) Q := by
  constructor
  · rintro ⟨xs, hxs, _, hk⟩
    have heq : xs = xs0 := (huniq xs).mp hxs
    rwa [heq] at hk
  · intro hk
    exact ⟨xs0, (huniq xs0).mpr rfl, fun ys hys => (huniq ys).mp hys, hk⟩

/-- Fail-closed ambiguity for `theSolve`: if `sys` admits two distinct solutions `xs1 ≠ xs2`,
then `theSolve sys kCont` fails closed (`¬ wp (.theSolve sys kCont) Q`). -/
public theorem theSolve_ambiguous_unsat {k : Nat} {b : GTy}
    (sys : PolySystem GTy.denote k) (xs1 xs2 : (gVecR k).denote)
    (h1 : sys.holds xs1) (h2 : sys.holds xs2) (hne : xs1 ≠ xs2)
    (kCont : (gVecR k).denote → GExpr GTy.denote b) (Q : b.denote → Prop) :
    ¬ wp (.theSolve sys kCont) Q := by
  rintro ⟨xs, _, huniq, _⟩
  exact hne ((huniq xs1 h1).trans (huniq xs2 h2).symm)

/-- Fail-closed inconsistency for `theSolve`: if `sys` has no solution, then `theSolve`
fails closed (`¬ wp (.theSolve sys kCont) Q`). -/
public theorem theSolve_inconsistent_unsat {k : Nat} {b : GTy}
    (sys : PolySystem GTy.denote k)
    (hunsat : ∀ xs : (gVecR k).denote, ¬ sys.holds xs)
    (kCont : (gVecR k).denote → GExpr GTy.denote b) (Q : b.denote → Prop) :
    ¬ wp (.theSolve sys kCont) Q := by
  rintro ⟨xs, hxs, _, _⟩
  exact hunsat xs hxs

/-- General `forEachSolve` soundness: any `Nodup` complete enumeration `sols` of
`sys.holds` lifts body `wp` sequencing directly to `wp (.forEachSolve sys body) Q`. -/
public theorem forEachSolve_sound {k : Nat}
    (sys : PolySystem GTy.denote k) (sols : List (gVecR k).denote)
    (hnd : sols.Nodup)
    (hmem : ∀ xs : (gVecR k).denote, xs ∈ sols ↔ sys.holds xs)
    (body : (gVecR k).denote → GExpr GTy.denote .set) (Q : Set3 → Prop)
    (hseq : seqWp (fun xs R => wp (body xs) R) sols
      (fun sets => Q (regUnionList sets))) :
    wp (.forEachSolve sys body) Q :=
  ⟨sols, hnd, hmem, hseq⟩

/-- Concrete v0.2 `theSolve` witness: `x_0 - 3 = 0 ∧ x_1 - 4 = 0 ∧ x_0 > 0` holds uniquely
at `(3, (4, ()))`. -/
public theorem theSolve_linear_2d_unique {b : GTy}
    (kCont : (gVecR 2).denote → GExpr GTy.denote b) (Q : b.denote → Prop) :
    let ix : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
    let iy : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
    let sys : PolySystem GTy.denote 2 :=
      { eqs := [polySub (polyVar ix) (polyRat 3), polySub (polyVar iy) (polyRat 4)]
        ineqs := [⟨polyVar ix, .gt⟩] }
    wp (.theSolve sys kCont) Q ↔
      wp (kCont (CReal.ofRat 3, (CReal.ofRat 4, PUnit.unit))) Q := by
  intro ix iy sys
  have h1 : CReal.ofRat 1 = (1 : CReal) := rfl
  apply theSolve_unique_sound sys (CReal.ofRat 3, (CReal.ofRat 4, PUnit.unit))
  intro ys
  rcases ys with ⟨y0, y1, u⟩
  cases u
  constructor
  · rintro ⟨_, heqs, _⟩
    have h0 := heqs (polySub (polyVar ix) (polyRat 3)) (by simp [sys])
    have h1' := heqs (polySub (polyVar iy) (polyRat 4)) (by simp [sys])
    simp only [ix, iy, polySub, polyNeg, polyVar, polyRat, polyConst, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, PolyExpr.eval, PolyTerm.eval,
      monomialEval, cRealPow, vecRGet, RealExpr.eval, h1] at h0 h1'
    have hy0 : y0 = CReal.ofRat 3 := by grind
    have hy1 : y1 = CReal.ofRat 4 := by grind
    rw [hy0, hy1]
  · intro heq
    rw [heq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro eq heq'
      simp only [sys, List.mem_cons, List.not_mem_nil, or_false] at heq'
      rcases heq' with rfl | rfl <;>
        · intro t ht
          simp only [polySub, polyNeg, polyVar, polyRat, polyConst, List.map_cons,
            List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> trivial
    · intro iq hiq
      simp only [sys, List.mem_cons, List.not_mem_nil, or_false] at hiq
      rcases hiq with rfl
      intro t ht
      simp only [polyVar, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl
      trivial
    · intro eq heq'
      simp only [sys, List.mem_cons, List.not_mem_nil, or_false] at heq'
      rcases heq' with rfl | rfl <;>
        · simp only [ix, iy, polySub, polyNeg, polyVar, polyRat, polyConst, List.map_cons,
            List.map_nil, List.cons_append, List.nil_append, PolyExpr.eval, PolyTerm.eval,
            monomialEval, cRealPow, vecRGet, RealExpr.eval, h1]
          grind
    · intro iq hiq
      simp only [sys, List.mem_cons, List.not_mem_nil, or_false] at hiq
      rcases hiq with rfl
      refine ⟨?_, ?_⟩
      · intro t ht
        simp only [polyVar, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl
        trivial
      · simp only [ix, IneqKind.holds, polyVar, PolyExpr.eval, PolyTerm.eval,
          monomialEval, cRealPow, vecRGet, RealExpr.eval, h1]
        grind

/-- Concrete fail-closed test for underconstrained / positive-dimensional systems:
`x_0 - x_1 = 0` in 2 unknowns admits both `(0, 0)` and `(1, 1)`, so `theSolve` fails closed. -/
public theorem theSolve_posdim_line_unsat {b : GTy}
    (kCont : (gVecR 2).denote → GExpr GTy.denote b) (Q : b.denote → Prop) :
    let ix : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
    let iy : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
    let sys : PolySystem GTy.denote 2 :=
      { eqs := [polySub (polyVar ix) (polyVar iy)], ineqs := [] }
    ¬ wp (.theSolve sys kCont) Q := by
  intro ix iy sys
  have h1 : CReal.ofRat 1 = (1 : CReal) := rfl
  have hwd : sys.WellDefined := by
    refine ⟨?_, by simp [sys]⟩
    intro eq heq
    simp only [sys, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl
    intro t ht
    simp only [polySub, polyNeg, polyVar, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> trivial
  have h0 : sys.holds ((0 : CReal), ((0 : CReal), PUnit.unit)) := by
    refine ⟨hwd, ?_, by simp [sys]⟩
    intro eq heq
    simp only [sys, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl
    simp only [ix, iy, polySub, polyNeg, polyVar, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, PolyExpr.eval, PolyTerm.eval,
      monomialEval, cRealPow, vecRGet, RealExpr.eval, h1]
    grind
  have h1' : sys.holds ((1 : CReal), ((1 : CReal), PUnit.unit)) := by
    refine ⟨hwd, ?_, by simp [sys]⟩
    intro eq heq
    simp only [sys, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl
    simp only [ix, iy, polySub, polyNeg, polyVar, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, PolyExpr.eval, PolyTerm.eval,
      monomialEval, cRealPow, vecRGet, RealExpr.eval, h1]
    grind
  have hne : ((0 : CReal), ((0 : CReal), PUnit.unit)) ≠
      ((1 : CReal), ((1 : CReal), PUnit.unit)) := by
    intro h
    exact CReal.one_ne_zero (congrArg Prod.fst h).symm
  exact theSolve_ambiguous_unsat sys _ _ h0 h1' hne kCont Q

/-! ## 3. Subspace Topology (`RegularizeIn` & `TouchSet`) vs. 3D `Regularize` -/

/-- 3D interior of the plane `z = 0` is everywhere empty (`EmptyInterior3 (PlaneSet 0 0 1 0)`). -/
public theorem emptyInterior3_planeZ0 : EmptyInterior3 (PlaneSet 0 0 1 0) := by
  intro p ⟨r, hr, hball⟩
  have hpz : p.2.2 = (0 : CReal) := by
    have h := hball p (cReal_ball_self hr)
    unfold PlaneSet at h; grind
  let q : Pt3 := (p.1, p.2.1, r / (2 : CReal))
  have hr2 : (0 : CReal) < r / (2 : CReal) := cReal_half_pos hr
  have hqball : Ball p r q := by
    unfold Ball distSq
    dsimp only [q]
    rw [hpz]
    have h2ne : (2 : CReal) ≠ 0 := by grind
    have hcan : (2 : CReal) * (2 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel h2ne
    have hrr : (0 : CReal) < r * r := cReal_mul_pos hr hr
    have hsq : (r / (2 : CReal)) * (r / (2 : CReal)) * (4 : CReal) = r * r := by
      rw [CReal.div_eq_mul_inv]
      calc
        r * (2 : CReal)⁻¹ * (r * (2 : CReal)⁻¹) * (4 : CReal)
            = (r * r) * (((2 : CReal) * (2 : CReal)⁻¹) * ((2 : CReal) * (2 : CReal)⁻¹)) := by
              grind
        _ = r * r := by rw [hcan]; grind
    have h4lt : (r / (2 : CReal)) * (r / (2 : CReal)) < r * r := by grind
    grind
  have hqz := hball q hqball
  unfold PlaneSet at hqz
  dsimp only [q] at hqz
  have hzero : r / (2 : CReal) = 0 := by grind
  exact hr2.2 hzero.symm

/-- 3D `Regularize` completely wipes out the 2D plane `z = 0`. -/
public theorem regularize_planeZ0_empty : ∀ p : Pt3, ¬ Regularize (PlaneSet 0 0 1 0) p := by
  intro p hp
  obtain ⟨q, _, hInt⟩ := hp 1 CReal.zero_lt_one
  exact emptyInterior3_planeZ0 q hInt

/-- Helper: coordinate difference bound from open ball membership. -/
private theorem ball_coord_bounds {p q : Pt3} {r : CReal}
    (hr : (0 : CReal) < r) (hq : Ball p r q) :
    (p.1 - q.1) * (p.1 - q.1) < r * r ∧
    (p.2.1 - q.2.1) * (p.2.1 - q.2.1) < r * r ∧
    (p.2.2 - q.2.2) * (p.2.2 - q.2.2) < r * r := by
  unfold Ball distSq at hq
  have hx := CReal.sq_nonneg (p.1 - q.1)
  have hy := CReal.sq_nonneg (p.2.1 - q.2.1)
  have hz := CReal.sq_nonneg (p.2.2 - q.2.2)
  have _ := hr
  exact ⟨by grind, by grind, by grind⟩

/-- Helper: strict square inequality `x * x < r * r` with `r > 0` implies `-r < x ∧ x < r`. -/
private theorem sq_lt_sq_bounds {x r : CReal} (hr : (0 : CReal) < r) (h : x * x < r * r) :
    -r < x ∧ x < r := by
  constructor
  · apply Classical.byContradiction; intro hle
    have hge : r ≤ -x := by grind
    have hmul := CReal.mul_le_mul_of_nonneg_left hge hr.1
    have hmul2 := CReal.mul_le_mul_of_nonneg_right hge (CReal.le_trans hr.1 hge)
    have hsq : r * r ≤ (-x) * (-x) := CReal.le_trans hmul hmul2
    grind
  · apply Classical.byContradiction; intro hle
    have hge : r ≤ x := by grind
    have hmul := CReal.mul_le_mul_of_nonneg_left hge hr.1
    have hmul2 := CReal.mul_le_mul_of_nonneg_right hge (CReal.le_trans hr.1 hge)
    have hsq : r * r ≤ x * x := CReal.le_trans hmul hmul2
    grind

/-- Subspace `RegularizeIn (PlaneSet 0 0 1 0)` preserves the 2D square `[0, 10]² × {0}`
identically (in contrast to 3D `Regularize`, which annihilates every 2D plane). -/
public theorem regularizeIn_planeZ0_square_preserved :
    let U := PlaneSet 0 0 1 0
    let Sq : Set3 := fun p =>
      p.2.2 = (0 : CReal) ∧
      (0 : CReal) ≤ p.1 ∧ p.1 ≤ CReal.ofRat 10 ∧
      (0 : CReal) ≤ p.2.1 ∧ p.2.1 ≤ CReal.ofRat 10
    SetEq3 (RegularizeIn U Sq) Sq := by
  intro U Sq p
  constructor
  · rintro ⟨hUp, hcl⟩
    have hpz : p.2.2 = (0 : CReal) := by unfold U PlaneSet at hUp; grind
    have hx0 : (0 : CReal) ≤ p.1 := by
      apply Classical.byContradiction; intro hlt
      have hr : (0 : CReal) < -p.1 := by grind
      obtain ⟨q, hqball, hUq, _, δ, hδ, hsub⟩ := hcl (-p.1) hr
      have hSq : Sq q := hsub q (cReal_ball_self hδ) hUq
      have hxb := (sq_lt_sq_bounds hr (ball_coord_bounds hr hqball).1).1
      have := hSq.2.1
      grind
    have hx10 : p.1 ≤ CReal.ofRat 10 := by
      apply Classical.byContradiction; intro hgt
      have hr : (0 : CReal) < p.1 - CReal.ofRat 10 := by grind
      obtain ⟨q, hqball, hUq, _, δ, hδ, hsub⟩ := hcl (p.1 - CReal.ofRat 10) hr
      have hSq : Sq q := hsub q (cReal_ball_self hδ) hUq
      have hxb := (sq_lt_sq_bounds hr (ball_coord_bounds hr hqball).1).2
      have := hSq.2.2.1
      grind
    have hy0 : (0 : CReal) ≤ p.2.1 := by
      apply Classical.byContradiction; intro hlt
      have hr : (0 : CReal) < -p.2.1 := by grind
      obtain ⟨q, hqball, hUq, _, δ, hδ, hsub⟩ := hcl (-p.2.1) hr
      have hSq : Sq q := hsub q (cReal_ball_self hδ) hUq
      have hyb := (sq_lt_sq_bounds hr (ball_coord_bounds hr hqball).2.1).1
      have := hSq.2.2.2.1
      grind
    have hy10 : p.2.1 ≤ CReal.ofRat 10 := by
      apply Classical.byContradiction; intro hgt
      have hr : (0 : CReal) < p.2.1 - CReal.ofRat 10 := by grind
      obtain ⟨q, hqball, hUq, _, δ, hδ, hsub⟩ := hcl (p.2.1 - CReal.ofRat 10) hr
      have hSq : Sq q := hsub q (cReal_ball_self hδ) hUq
      have hyb := (sq_lt_sq_bounds hr (ball_coord_bounds hr hqball).2.1).2
      have := hSq.2.2.2.2
      grind
    exact ⟨hpz, hx0, hx10, hy0, hy10⟩
  · rintro ⟨hpz, hx0, hx10, hy0, hy10⟩
    refine ⟨by unfold U PlaneSet; grind, fun r hr => ?_⟩
    have hr20 : (0 : CReal) < r / (20 : CReal) :=
      cReal_div_pos hr (by grind)
    have hhalf : (0 : CReal) < (1 : CReal) / (2 : CReal) :=
      cReal_half_pos CReal.zero_lt_one
    have hex_t : ∃ t : CReal, (0 : CReal) < t ∧
        t ≤ (1 : CReal) / (2 : CReal) ∧ t ≤ r / (20 : CReal) := by
      rcases CReal.le_total ((1 : CReal) / (2 : CReal)) (r / (20 : CReal)) with h | h
      · exact ⟨(1 : CReal) / (2 : CReal), hhalf, CReal.le_refl _, h⟩
      · exact ⟨r / (20 : CReal), hr20, h, CReal.le_refl _⟩
    obtain ⟨t, htpos, hthalf, htr20⟩ := hex_t
    let q : Pt3 := (p.1 + t * ((5 : CReal) - p.1), p.2.1 + t * ((5 : CReal) - p.2.1), 0)
    have hUq : U q := by unfold U PlaneSet; dsimp only [q]; grind
    have hqball : Ball p r q := by
      unfold Ball distSq
      dsimp only [q]
      rw [hpz]
      have hdx : ((5 : CReal) - p.1) * ((5 : CReal) - p.1) ≤ (25 : CReal) := by
        have h1 : (0 : CReal) ≤ (5 : CReal) + ((5 : CReal) - p.1) := by grind
        have h2 : (0 : CReal) ≤ (5 : CReal) - ((5 : CReal) - p.1) := by grind
        have hm := CReal.mul_nonneg h1 h2
        grind
      have hdy : ((5 : CReal) - p.2.1) * ((5 : CReal) - p.2.1) ≤ (25 : CReal) := by
        have h1 : (0 : CReal) ≤ (5 : CReal) + ((5 : CReal) - p.2.1) := by grind
        have h2 : (0 : CReal) ≤ (5 : CReal) - ((5 : CReal) - p.2.1) := by grind
        have hm := CReal.mul_nonneg h1 h2
        grind
      have ht2 : (0 : CReal) ≤ t * t := CReal.sq_nonneg t
      have h20 : (0 : CReal) < (20 : CReal) := by grind
      have ht20 : t * (20 : CReal) ≤ r := (cReal_le_div_iff h20).mp htr20
      have ht20sq : (t * (20 : CReal)) * (t * (20 : CReal)) ≤ r * r :=
        CReal.le_trans
          (CReal.mul_le_mul_of_nonneg_left ht20 (CReal.mul_nonneg htpos.1 h20.1))
          (CReal.mul_le_mul_of_nonneg_right ht20 hr.1)
      have hrr : (0 : CReal) < r * r := cReal_mul_pos hr hr
      have hsum :
          (p.1 - (p.1 + t * ((5 : CReal) - p.1))) * (p.1 - (p.1 + t * ((5 : CReal) - p.1))) +
          (p.2.1 - (p.2.1 + t * ((5 : CReal) - p.2.1))) *
            (p.2.1 - (p.2.1 + t * ((5 : CReal) - p.2.1))) +
          ((0 : CReal) - 0) * (0 - 0)
            ≤ (50 : CReal) * (t * t) := by
        have hsum50 := CReal.mul_le_mul_of_nonneg_left
          (show ((5 : CReal) - p.1) * ((5 : CReal) - p.1) +
            ((5 : CReal) - p.2.1) * ((5 : CReal) - p.2.1) ≤ (50 : CReal) by grind) ht2
        grind
      grind
    refine ⟨q, hqball, hUq, hUq, (5 : CReal) * t, cReal_mul_pos (by grind) htpos, ?_⟩
    intro w hw hUw
    have hwz : w.2.2 = (0 : CReal) := by unfold U PlaneSet at hUw; grind
    have hδ : (0 : CReal) < (5 : CReal) * t := cReal_mul_pos (by grind) htpos
    have hxb := sq_lt_sq_bounds hδ (ball_coord_bounds hδ hw).1
    have hyb := sq_lt_sq_bounds hδ (ball_coord_bounds hδ hw).2.1
    have h1mt : (0 : CReal) ≤ (1 : CReal) - t := by grind
    have hqx_lo : (5 : CReal) * t ≤ q.1 := by
      dsimp only [q]
      have hm := CReal.mul_nonneg h1mt hx0
      grind
    have hqx_hi : q.1 ≤ CReal.ofRat 10 - (5 : CReal) * t := by
      dsimp only [q]
      have h10 : CReal.ofRat 10 = (10 : CReal) := rfl
      have hm := CReal.mul_nonneg h1mt (show (0 : CReal) ≤ (10 : CReal) - p.1 by rw [← h10]; grind)
      rw [h10]; grind
    have hqy_lo : (5 : CReal) * t ≤ q.2.1 := by
      dsimp only [q]
      have hm := CReal.mul_nonneg h1mt hy0
      grind
    have hqy_hi : q.2.1 ≤ CReal.ofRat 10 - (5 : CReal) * t := by
      dsimp only [q]
      have h10 : CReal.ofRat 10 = (10 : CReal) := rfl
      have hsub : (0 : CReal) ≤ (10 : CReal) - p.2.1 := by rw [← h10]; grind
      have hm := CReal.mul_nonneg h1mt hsub
      rw [h10]; grind
    exact ⟨hwz, by grind, by grind, by grind, by grind⟩

/-- Helper: boundary characterization of the top/bottom square of a box on `z = 0`. -/
private theorem box_z0_face_in_boundary
    {z0 z1 : CReal} (hz : z0 < z1)
    (hface : z0 = (0 : CReal) ∨ z1 = (0 : CReal))
    {p : Pt3} (hpz : p.2.2 = (0 : CReal))
    (hx0 : (0 : CReal) ≤ p.1) (hx10 : p.1 ≤ CReal.ofRat 10)
    (hy0 : (0 : CReal) ≤ p.2.1) (hy10 : p.2.1 ≤ CReal.ofRat 10) :
    Boundary (BoxSet3Real 0 0 z0 (CReal.ofRat 10) (CReal.ofRat 10) z1) p := by
  constructor
  · intro r hr
    refine ⟨p, cReal_ball_self hr, ?_⟩
    rcases hface with rfl | rfl
    · exact ⟨hx0, hx10, hy0, hy10, by grind, by grind⟩
    · exact ⟨hx0, hx10, hy0, hy10, by grind, by grind⟩
  · intro r hr
    have hr2 : (0 : CReal) < r / (2 : CReal) := cReal_half_pos hr
    have h2ne : (2 : CReal) ≠ 0 := by grind
    have hcan : (2 : CReal) * (2 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel h2ne
    have hrr : (0 : CReal) < r * r := cReal_mul_pos hr hr
    have hsq : (r / (2 : CReal)) * (r / (2 : CReal)) * (4 : CReal) = r * r := by
      rw [CReal.div_eq_mul_inv]
      calc
        r * (2 : CReal)⁻¹ * (r * (2 : CReal)⁻¹) * (4 : CReal)
            = (r * r) * (((2 : CReal) * (2 : CReal)⁻¹) * ((2 : CReal) * (2 : CReal)⁻¹)) := by
              grind
        _ = r * r := by rw [hcan]; grind
    rcases hface with rfl | rfl
    · refine ⟨(p.1, p.2.1, -(r / (2 : CReal))), ?_, ?_⟩
      · unfold Ball distSq; rw [hpz]; grind
      · intro hmem; have := hmem.2.2.2.2.1; grind
    · refine ⟨(p.1, p.2.1, r / (2 : CReal)), ?_, ?_⟩
      · unfold Ball distSq; rw [hpz]; grind
      · intro hmem; have := hmem.2.2.2.2.2; grind

/-- `TouchSet` on two stacked boxes `[0,10]²×[-6,0]` and `[0,10]²×[0,6]` along `z = 0`
preserves the 2D contact square `[0, 10]² × {0}` (specifically containing `(5, 5, 0)`). -/
public theorem touchSet_stacked_boxes_planeZ0 :
    let A := BoxSet3Real 0 0 (CReal.ofRat (-6)) (CReal.ofRat 10) (CReal.ofRat 10) 0
    let B := BoxSet3Real 0 0 0 (CReal.ofRat 10) (CReal.ofRat 10) (CReal.ofRat 6)
    TouchSet (PlaneSet 0 0 1 0) A B (CReal.ofRat 5, CReal.ofRat 5, 0) := by
  intro A B
  let U := PlaneSet 0 0 1 0
  let Sq : Set3 := fun p =>
    p.2.2 = (0 : CReal) ∧
    (0 : CReal) ≤ p.1 ∧ p.1 ≤ CReal.ofRat 10 ∧
    (0 : CReal) ≤ p.2.1 ∧ p.2.1 ≤ CReal.ofRat 10
  have h55 : Sq (CReal.ofRat 5, CReal.ofRat 5, 0) :=
    ⟨rfl, by grind, by grind, by grind, by grind⟩
  have hreg : RegularizeIn U Sq (CReal.ofRat 5, CReal.ofRat 5, 0) :=
    (regularizeIn_planeZ0_square_preserved (CReal.ofRat 5, CReal.ofRat 5, 0)).mpr h55
  refine ⟨hreg.1, fun r hr => ?_⟩
  obtain ⟨q, hqball, hUq, _, δ, hδ, hsub⟩ := hreg.2 r hr
  refine ⟨q, hqball, hUq, hUq, δ, hδ, fun w hw hUw => ?_⟩
  have hSqw := hsub w hw hUw
  exact ⟨box_z0_face_in_boundary (by grind) (Or.inr rfl) hSqw.1 hSqw.2.1 hSqw.2.2.1
      hSqw.2.2.2.1 hSqw.2.2.2.2,
    box_z0_face_in_boundary (by grind) (Or.inl rfl) hSqw.1 hSqw.2.1 hSqw.2.2.1
      hSqw.2.2.2.1 hSqw.2.2.2.2⟩

/-! ## 4. Parameterized `#validRange` Interval-Invariance Theorems -/

/-- Bidirectional `#validRange` interval invariance: if `BarrierOk B prog` holds and the open
interval `(a, b)` contains no zero of `B`, then every `p ∈ (a, b)` has the exact same validity
status as any rational sample point `q ∈ (a, b)`. -/
public theorem validRange_interval_iff
    (B : List (List Int)) (prog : CReal → GExpr GTy.denote .set)
    (hB : BarrierOk B prog)
    {a b : CReal} (_hab : a < b)
    (hNoZero : ∀ x : CReal, a < x → x < b → ¬ PolyZeros B x)
    (q : Rat) (hqa : a < CReal.ofRat q) (hqb : CReal.ofRat q < b) :
    ∀ p : CReal, a < p → p < b → (ValidAt prog p ↔ ValidAt prog (CReal.ofRat q)) := by
  intro p hpa hpb
  let qR := CReal.ofRat q
  rcases CReal.le_total p qR with hle | hge
  · by_cases heq : p = qR
    · rw [heq]
    · have hlt : p < qR := ⟨hle, heq⟩
      exact hB p qR hlt fun x hpx hxq =>
        hNoZero x (by grind) (by grind)
  · by_cases heq : qR = p
    · rw [← heq]
    · have hlt : qR < p := ⟨hge, heq⟩
      exact (hB qR p hlt fun x hqx hxp =>
        hNoZero x (by grind) (by grind)).symm

/-- Positive `#validRange` interval invariance: if `BarrierOk B prog`, `(a, b)` is disjoint
from `PolyZeros B`, and a rational sample point `q ∈ (a, b)` satisfies `ValidAt prog q`, then
every real parameter `p ∈ (a, b)` satisfies `ValidAt prog p`. -/
public theorem validRange_interval_invariant
    (B : List (List Int)) (prog : CReal → GExpr GTy.denote .set)
    (hB : BarrierOk B prog)
    {a b : CReal} (hab : a < b)
    (hNoZero : ∀ x : CReal, a < x → x < b → ¬ PolyZeros B x)
    (q : Rat) (hqa : a < CReal.ofRat q) (hqb : CReal.ofRat q < b)
    (hqValid : ValidAt prog (CReal.ofRat q)) :
    ∀ p : CReal, a < p → p < b → ValidAt prog p :=
  fun p hpa hpb => (validRange_interval_iff B prog hB hab hNoZero q hqa hqb p hpa hpb).mpr hqValid

/-! ## 5. Bracket Demo Exact Algebraic Valid Domain `(0, 20)` -/

/-- Helper: `Interior S ⊆ Interior (Regularize S)` for every `S : Set3`. -/
private theorem interior_subset_interior_regularize {S : Set3} {x : Pt3} (h : Interior S x) :
    Interior (Regularize S) x := by
  obtain ⟨r, hr, hball⟩ := h
  refine ⟨r, hr, fun q hq => ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := cReal_ball_sub_ball hr hq
  intro ε hε
  exact ⟨q, cReal_ball_self hε, ⟨δ, hδ, fun w hw => hball w (hsub w hw)⟩⟩

/-- Helper: the plate `[0, 40] × [0, 20] × [0, 6]` has a unique `+Z` supporting top face
at `z = 6`. -/
private theorem bracket_plate_topFace_unique :
    let plate := BoxSet3Real 0 0 0 (CReal.ofRat 40) (CReal.ofRat 20) (CReal.ofRat 6)
    ∃ F : Set3, TopFaceOf .posZ plate F ∧
      ∀ F' : Set3, TopFaceOf .posZ plate F' → SetEq3 F' F := by
  intro plate
  let U6 := PlaneSet 0 0 1 (CReal.ofRat 6)
  let F0 := RegularizeIn U6 (Boundary plate)
  have hF0 : TopFaceOf .posZ plate F0 := by
    refine ⟨CReal.ofRat 6, ?_, setEq3_refl F0, ?_⟩
    · intro p hp
      unfold Dir3.proj Dir3.vec
      have := hp.2.2.2.2.2
      grind
    · refine ⟨(CReal.ofRat 20, CReal.ofRat 10, CReal.ofRat 6),
        by unfold PlaneSet Dir3.vec; grind, (1 : CReal), CReal.zero_lt_one, ?_⟩
      intro q hqball hUq
      have hqz : q.2.2 = CReal.ofRat 6 := by unfold PlaneSet Dir3.vec at hUq; grind
      have hxb := sq_lt_sq_bounds CReal.zero_lt_one (ball_coord_bounds CReal.zero_lt_one hqball).1
      have hyb := sq_lt_sq_bounds CReal.zero_lt_one (ball_coord_bounds CReal.zero_lt_one hqball).2.1
      constructor
      · intro r hr
        exact ⟨q, cReal_ball_self hr, by grind, by grind, by grind, by grind, by grind, by grind⟩
      · intro r hr
        have hr2 : (0 : CReal) < r / (2 : CReal) := cReal_half_pos hr
        have h2ne : (2 : CReal) ≠ 0 := by grind
        have hcan : (2 : CReal) * (2 : CReal)⁻¹ = 1 := CReal.mul_inv_cancel h2ne
        have hrr : (0 : CReal) < r * r := cReal_mul_pos hr hr
        have hsq : (r / (2 : CReal)) * (r / (2 : CReal)) * (4 : CReal) = r * r := by
          rw [CReal.div_eq_mul_inv]
          calc
            r * (2 : CReal)⁻¹ * (r * (2 : CReal)⁻¹) * (4 : CReal)
                = (r * r) * (((2 : CReal) * (2 : CReal)⁻¹) * ((2 : CReal) * (2 : CReal)⁻¹)) := by
                  grind
            _ = r * r := by rw [hcan]; grind
        refine ⟨(q.1, q.2.1, CReal.ofRat 6 + r / (2 : CReal)), ?_, ?_⟩
        · unfold Ball distSq; rw [hqz]; grind
        · intro hmem; have := hmem.2.2.2.2.2; grind
  refine ⟨F0, hF0, ?_⟩
  intro F' ⟨d', hle', hEq', ⟨q, hUq, r, hr, hsub⟩⟩
  have hd_ge : CReal.ofRat 6 ≤ d' := by
    have h6 := hle' (CReal.ofRat 20, CReal.ofRat 10, CReal.ofRat 6)
      ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
    unfold Dir3.proj Dir3.vec at h6
    grind
  have hqz : q.2.2 = d' := by unfold PlaneSet Dir3.vec at hUq; grind
  have hbd : Boundary plate q := hsub q (cReal_ball_self hr) hUq
  have hd_le : d' ≤ CReal.ofRat 6 := by
    apply Classical.byContradiction; intro hgt
    have hgap : (0 : CReal) < d' - CReal.ofRat 6 := by grind
    obtain ⟨w, hwball, hwmem⟩ := hbd.1 (d' - CReal.ofRat 6) hgap
    have hzb := (sq_lt_sq_bounds hgap (ball_coord_bounds hgap hwball).2.2).2
    have hwz := hwmem.2.2.2.2.2
    grind
  have hdeq : d' = CReal.ofRat 6 := CReal.le_antisymm hd_le hd_ge
  rw [hdeq] at hEq'
  exact hEq'

/-- Helper: exact solution characterization of `bracketHoleConstraints p`. -/
private theorem bracket_constraints_char (p : CReal) (q : CReal × CReal) :
    Pred2D.allHolds (bracketHoleConstraints (V := GTy.denote) p) q ↔
      q = (p, CReal.ofRat 10) ∧ (0 : CReal) < p ∧ p < CReal.ofRat 20 := by
  constructor
  · intro hq
    have h1 := (hq (.lineEq (.rat 1) (.rat 0) (.neg (.var p))) (by simp [bracketHoleConstraints])).2
    have h2 := (hq (.lineEq (.rat 0) (.rat 1) (.rat (-10))) (by simp [bracketHoleConstraints])).2
    have h3 := (hq (.halfspaceGt (.rat 1) (.rat 0) (.rat 0)) (by simp [bracketHoleConstraints])).2
    have h4 := (hq (.halfspaceLt (.rat 1) (.rat 0) (.rat (-20)))
      (by simp [bracketHoleConstraints])).2
    dsimp only [RealExpr.eval] at h1 h2 h3 h4
    have hx : q.1 = p := by grind
    have hy : q.2 = CReal.ofRat 10 := by grind
    have hqeq : q = (p, CReal.ofRat 10) := by
      rcases q with ⟨qx, qy⟩; simp only at hx hy; rw [hx, hy]
    exact ⟨hqeq, by grind, by grind⟩
  · rintro ⟨rfl, hp0, hp20⟩ c hc
    simp only [bracketHoleConstraints, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
      dsimp only [RealExpr.eval]; grind
    · refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
      dsimp only [RealExpr.eval]; grind
    · refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
      dsimp only [RealExpr.eval]; grind
    · refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
      dsimp only [RealExpr.eval]
      have h1 : CReal.ofRat 1 = (1 : CReal) := rfl
      have h0 : CReal.ofRat 0 = (0 : CReal) := rfl
      have hm20 : CReal.ofRat (-20) = -CReal.ofRat 20 := CReal.ofRat_neg 20
      rw [h1, h0, hm20]; grind

/-- **Bracket Demo Exact Valid Domain**: `bracketParamProg` produces a non-empty valid solid
with no failed queries if and only if `0 < p < 20`. -/
public theorem bracket_valid_domain_open_0_20 (p : CReal) :
    ValidAt (bracketParamProg GTy.denote) p ↔
      (0 : CReal) < p ∧ p < CReal.ofRat 20 := by
  constructor
  · rintro ⟨pt, hpt, _, _⟩
    exact ((bracket_constraints_char p pt).mp hpt).2
  · rintro ⟨hp0, hp20⟩
    refine ⟨(p, CReal.ofRat 10), (bracket_constraints_char p _).mpr ⟨rfl, hp0, hp20⟩,
      fun q hq => ((bracket_constraints_char p q).mp hq).1, ?_⟩
    refine ⟨trivial, trivial, trivial, trivial, trivial, trivial,
      by dsimp only [RealExpr.eval]; grind,
      by dsimp only [RealExpr.eval]; grind,
      by dsimp only [RealExpr.eval]; grind, ?_⟩
    obtain ⟨F, hF, hFuniq⟩ := bracket_plate_topFace_unique
    refine ⟨F, hF, hFuniq, ?_⟩
    refine ⟨trivial, trivial, trivial, trivial, trivial,
      by dsimp only [RealExpr.eval]; grind,
      by dsimp only [RealExpr.eval]; grind, ?_⟩
    refine ⟨trivial, trivial, trivial, trivial, trivial,
      by dsimp only [RealExpr.eval]; grind,
      by dsimp only [RealExpr.eval]; grind, ?_⟩
    refine ⟨(CReal.ofRat 30, CReal.ofRat 10, CReal.ofRat 3), ?_⟩
    apply interior_subset_interior_regularize
    refine ⟨(1 : CReal), CReal.zero_lt_one, fun q hq => ?_⟩
    have hxb := sq_lt_sq_bounds CReal.zero_lt_one (ball_coord_bounds CReal.zero_lt_one hq).1
    have hyb := sq_lt_sq_bounds CReal.zero_lt_one (ball_coord_bounds CReal.zero_lt_one hq).2.1
    have hzb := sq_lt_sq_bounds CReal.zero_lt_one (ball_coord_bounds CReal.zero_lt_one hq).2.2
    constructor
    · intro r hr
      refine ⟨q, cReal_ball_self hr, ?_⟩
      obtain ⟨δ, hδ, hsub⟩ := cReal_ball_sub_ball CReal.zero_lt_one hq
      refine ⟨δ, hδ, fun w hw => Or.inl ?_⟩
      have hwb := hsub w hw
      have hwxb := sq_lt_sq_bounds CReal.zero_lt_one (ball_coord_bounds CReal.zero_lt_one hwb).1
      have hwyb := sq_lt_sq_bounds CReal.zero_lt_one (ball_coord_bounds CReal.zero_lt_one hwb).2.1
      have hwzb := sq_lt_sq_bounds CReal.zero_lt_one (ball_coord_bounds CReal.zero_lt_one hwb).2.2
      dsimp only [BoxSet3Real, RealExpr.eval]
      exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
    · intro hhole
      dsimp only [CylZSet3, RealExpr.eval] at hhole
      have hdx : (9 : CReal) < q.1 - p := by grind
      have hdx2 : (81 : CReal) < (q.1 - p) * (q.1 - p) := by
        have hm1 := CReal.mul_lt_mul_of_pos_right hdx (show (0 : CReal) < (9 : CReal) by grind)
        have hm2 := CReal.mul_lt_mul_of_pos_left hdx (show (0 : CReal) < q.1 - p by grind)
        grind
      have hdy2 := CReal.sq_nonneg (q.2.1 - CReal.ofRat 10)
      have hbound := hhole.1
      have h3 : CReal.ofRat 3 = (3 : CReal) := rfl
      rw [h3] at hbound
      grind

/-- Exact barrier soundness `BarrierOk` for `bracketValidRange.barriers = [[0, 1], [-20, 1]]`. -/
public theorem bracket_barrier_ok :
    BarrierOk bracketValidRange.barriers (bracketParamProg GTy.denote) := by
  intro a b hab hno
  have hzero_iff : ∀ x : CReal,
      PolyZeros bracketValidRange.barriers x ↔ x = (0 : CReal) ∨ x = CReal.ofRat 20 := by
    intro x
    constructor
    · rintro ⟨f, hf, hev⟩
      simp only [bracketValidRange, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · left
        simp only [Query.Ref.evalZPolyReal] at hev
        have h0 : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
        have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
        rw [h0, h1] at hev; grind
      · right
        simp only [Query.Ref.evalZPolyReal] at hev
        have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
        have hm20 : CReal.ofRat ((-20 : Int) : Rat) = -CReal.ofRat 20 := by
          rw [Rat.intCast_neg, CReal.ofRat_neg]; rfl
        rw [h1, hm20] at hev; grind
    · rintro (rfl | rfl)
      · refine ⟨[0, 1], by simp [bracketValidRange], ?_⟩
        simp only [Query.Ref.evalZPolyReal]
        have h0 : CReal.ofRat ((0 : Int) : Rat) = (0 : CReal) := rfl
        have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
        rw [h0, h1]; grind
      · refine ⟨[-20, 1], by simp [bracketValidRange], ?_⟩
        simp only [Query.Ref.evalZPolyReal]
        have h1 : CReal.ofRat ((1 : Int) : Rat) = (1 : CReal) := rfl
        have hm20 : CReal.ofRat ((-20 : Int) : Rat) = -CReal.ofRat 20 := by
          rw [Rat.intCast_neg, CReal.ofRat_neg]; rfl
        rw [h1, hm20]; grind
  have hno0 : ∀ x : CReal, a ≤ x → x ≤ b → x ≠ (0 : CReal) :=
    fun x hax hxb hx => hno x hax hxb ((hzero_iff x).mpr (Or.inl hx))
  have hno20 : ∀ x : CReal, a ≤ x → x ≤ b → x ≠ CReal.ofRat 20 :=
    fun x hax hxb hx => hno x hax hxb ((hzero_iff x).mpr (Or.inr hx))
  rw [bracket_valid_domain_open_0_20 a, bracket_valid_domain_open_0_20 b]
  constructor
  · rintro ⟨ha0, ha20⟩
    refine ⟨by grind, ?_⟩
    apply Classical.byContradiction; intro hbge
    have h20a : a ≤ CReal.ofRat 20 := ha20.1
    have h20b : CReal.ofRat 20 ≤ b := by grind
    exact hno20 (CReal.ofRat 20) h20a h20b rfl
  · rintro ⟨hb0, hb20⟩
    refine ⟨?_, by grind⟩
    apply Classical.byContradiction; intro hale
    have h0a : a ≤ (0 : CReal) := by grind
    have h0b : (0 : CReal) ≤ b := hb0.1
    exact hno0 (0 : CReal) h0a h0b rfl

/-- Positive Bracket sanity witness: `p = 10` is in `ValidDomain`. -/
public theorem bracket_valid_at_10 :
    ValidAt (bracketParamProg GTy.denote) (CReal.ofRat 10) :=
  (bracket_valid_domain_open_0_20 (CReal.ofRat 10)).mpr ⟨by grind, by grind⟩

/-- Negative Bracket boundary witness: `p = 0` is NOT in `ValidDomain`. -/
public theorem bracket_invalid_at_0 :
    ¬ ValidAt (bracketParamProg GTy.denote) (0 : CReal) := by
  rw [bracket_valid_domain_open_0_20]
  rintro ⟨h0, _⟩
  exact h0.2 rfl

/-- Negative Bracket boundary witness: `p = 20` is NOT in `ValidDomain`. -/
public theorem bracket_invalid_at_20 :
    ¬ ValidAt (bracketParamProg GTy.denote) (CReal.ofRat 20) := by
  rw [bracket_valid_domain_open_0_20]
  rintro ⟨_, h20⟩
  exact h20.2 rfl

/-! ## 6. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 wp_mono
#assert_std3 wp_iff_Wp
#assert_std3 thePoint2D_unique_sound
#assert_std3 thePoint2D_ambiguous_unsat
#assert_std3 thePoint2D_inconsistent_unsat
#assert_std3 forEachPoint2D_circle_line_two_pts
#assert_std3 theSolve_unique_sound
#assert_std3 theSolve_ambiguous_unsat
#assert_std3 theSolve_inconsistent_unsat
#assert_std3 forEachSolve_sound
#assert_std3 theSolve_linear_2d_unique
#assert_std3 theSolve_posdim_line_unsat
#assert_std3 emptyInterior3_planeZ0
#assert_std3 regularize_planeZ0_empty
#assert_std3 regularizeIn_planeZ0_square_preserved
#assert_std3 touchSet_stacked_boxes_planeZ0
#assert_std3 validRange_interval_iff
#assert_std3 validRange_interval_invariant
#assert_std3 bracket_valid_domain_open_0_20
#assert_std3 bracket_barrier_ok
#assert_std3 bracket_valid_at_10
#assert_std3 bracket_invalid_at_0
#assert_std3 bracket_invalid_at_20

end LeanQbe.T.Examples.BRep.Query.Proofs
