/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa2Helpers
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_solve
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Modular FrameCalc Phases & Framed Contracts for `kissat_def_kitten_solve`
(`Proofs.Definition.Fa2SolvePhases`)

Provides:
1. Frame-parametric callee contracts (`defKitten{Backtrack,Assign,Propagate,Analyze,Solve}SpecWith`)
   allowing both the canonical `defKittenSolveSpec` theorem and legacy `ShimFa2` instantiation
   cleanly without legacy heap assumptions.
2. Call-site helpers and modular sub-WPs (`solve_unit_loop_wp`, `solve_scan_heap_wp`,
   `solve_pick_wp`) for `kissat_def_kitten_solve`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Frame-Parametric Contracts & Canonical Bridges -/

/-- Abstract frame invariant parameterized over header pointer, header record, scratch length,
and untouched heap frame `Fr`. -/
public abbrev SolveFrame :=
  BitVec 64 → FullHdr → Nat → (Mem 64 → Prop) → Prop

@[expose] public def defKittenBacktrackSpecWith (P : SolveFrame) : Spec [i64, i32] [] :=
  fun (hp, _target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (Fr R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      P hp h scr.length Fr ∧ FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Fr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
            (4224 + 2 * mv ≤ idx ∧ idx < 4224 + 9 * mv) ∨ 4224 + 11 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ Fr ⋆ R) m' → Q () m'

@[expose] public def defKittenAssignSpecWith (P : SolveFrame) : Spec [i64, i32, i32] [] :=
  fun (hp, _lit, _rsn_cid, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (Fr R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      P hp h scr.length Fr ∧ FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Fr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length, idx ≠ fkhTrlEnd → idx ≠ fkhUnass →
          (idx < 4224 ∨ 4224 + 2 * mv ≤ idx) →
          (idx < 4224 + 5 * mv ∨ 4224 + 7 * mv ≤ idx) →
          (idx < 4224 + 9 * mv ∨ 4224 + 11 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ Fr ⋆ R) m' → Q () m'

@[expose] public def defKittenPropagateSpecWith (P : SolveFrame) : Spec [i64] [i32] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (Fr R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      P hp h scr.length Fr ∧ FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Fr ⋆ R) m ∧
      ∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < 4195, scr'[i]? = scr[i]?) →
        (∀ i, 4199 ≤ i → i < 4204 → scr'[i]? = scr[i]?) →
        (∀ i, 4205 ≤ i → i < 4224 → scr'[i]? = scr[i]?) →
        (∀ i, 4224 + 2 * mv ≤ i → i < 4224 + 5 * mv → scr'[i]? = scr[i]?) →
        (∀ i, 4224 + 7 * mv ≤ i → i < 4224 + 9 * mv → scr'[i]? = scr[i]?) →
        (∀ i, 4224 + 29 * mv ≤ i → i < 4224 + 45 * mv → scr'[i]? = scr[i]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ Fr ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def defKittenAnalyzeSpecWith (P : SolveFrame) : Spec [i64, i32] [.bool] :=
  fun (hp, _confl_cid, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (Fr R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      P hp h scr.length Fr ∧ FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Fr ⋆ R) m ∧
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < 4193, scr'[i]? = scr[i]?) →
        scr'[fkhOrigNc]? = scr[fkhOrigNc]? →
        (scr[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
        (∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
          scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) →
        scr'[fkhIncons]? = scr[fkhIncons]? → scr'[fkhTickLim]? = scr[fkhTickLim]? →
        scr'[fkhAcap]? = scr[fkhAcap]? → scr'[fkhNunits]? = scr[fkhNunits]? →
        scr'[fkhPhase]? = scr[fkhPhase]? → scr'[fkhMaxV]? = scr[fkhMaxV]? →
        scr'[fkhMaxCl]? = scr[fkhMaxCl]? → scr'[fkhMaxOrig]? = scr[fkhMaxOrig]? →
        (∀ i, 4224 + 41 * mv ≤ i → i < 4224 + 43 * mv → scr'[i]? = scr[i]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ Fr ⋆ R) m' →
        Q (ok, ()) m'

@[expose] public def defKittenSolveSpecWith (P : SolveFrame) : Spec [i64, i32] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (Fr R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      P hp h scr.length Fr ∧ FidK6BufOk scr ∧
      (scr[fkhOrigNc]?.getD 0#32).toNat ≤ (scr[fkhNc]?.getD 0#32).toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Fr ⋆ R) m ∧
      ∀ (r : BitVec 64) (scr' : List (BitVec 32)) (fuel' : BitVec 64) (m' : Mem 64),
        let h' : FullHdr := h.set_fuel fuel'
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < fidK6Base, scr'[i]? = scr[i]?) →
        scr'[fkhOrigNc]? = scr[fkhOrigNc]? → scr'[fkhMaxV]? = scr[fkhMaxV]? →
        (scr[fkhOrigNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
        (∀ cid < (scr[fkhOrigNc]?.getD 0#32).toNat,
          scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) →
        scr'[fkhNv]? = scr[fkhNv]? →
        fuel'.toNat ≤ h.fuel.toNat →
        (Eq (h'.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ Fr ⋆ R) m' →
        Q (r, ()) m'

public theorem backtrack_with_le_canon :
    (defKittenBacktrackSpecWith (fun _ _ _ _ => True)).Le defKittenBacktrackSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨h, scr, Fr, R, _, hok, hm, hQ⟩
  refine ⟨h, scr, Fr ⋆ R, hok, by simpa only [sep_assoc] using hm, fun scr' m' h1 h2 hm' =>
    hQ scr' m' h1 h2 (by simpa only [sep_assoc] using hm')⟩

public theorem assign_with_le_canon :
    (defKittenAssignSpecWith (fun _ _ _ _ => True)).Le defKittenAssignSpec := by
  rintro ⟨hp, lit, rsn, ⟨⟩⟩ m Q X ⟨h, scr, Fr, R, _, hok, hm, hQ⟩
  refine ⟨h, scr, Fr ⋆ R, hok, by simpa only [sep_assoc] using hm, fun scr' m' h1 h2 hm' =>
    hQ scr' m' h1 h2 (by simpa only [sep_assoc] using hm')⟩

public theorem propagate_with_le_canon :
    (defKittenPropagateSpecWith (fun _ _ _ _ => True)).Le defKittenPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, scr, Fr, R, _, hok, hm, hQ⟩
  refine ⟨h, scr, Fr ⋆ R, hok, by simpa only [sep_assoc] using hm,
    fun r scr' m' h1 h2 h3 h4 h5 h6 h7 h8 hm' =>
      hQ r scr' m' h1 h2 h3 h4 h5 h6 h7 h8 (by simpa only [sep_assoc] using hm')⟩

public theorem analyze_with_le_canon :
    (defKittenAnalyzeSpecWith (fun _ _ _ _ => True)).Le defKittenAnalyzeSpec := by
  rintro ⟨hp, cid, ⟨⟩⟩ m Q X ⟨h, scr, Fr, R, _, hok, hm, hQ⟩
  refine ⟨h, scr, Fr ⋆ R, hok, by simpa only [sep_assoc] using hm,
    fun ok scr' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hm' =>
      hQ ok scr' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
        (by simpa only [sep_assoc] using hm')⟩

public theorem solve_canon_le_with :
    defKittenSolveSpec.Le (defKittenSolveSpecWith (fun _ _ _ _ => True)) := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hnc, hm, hQ⟩
  refine ⟨h, scr, emp, R, trivial, hok, hnc, by simpa only [sep_emp, sep_assoc] using hm,
    fun r scr' fl' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 hm' =>
      hQ r scr' fl' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 (by simpa only [sep_emp, sep_assoc] using hm')⟩

/-! ## 2. Call-Site & Store-Step Helpers -/

public theorem solve_step_set {h : FullHdr} {hp : BitVec 64} {Fr R : Mem 64 → Prop}
    {scr0 scr pk : List (BitVec 32)} {mv nc0 idx : Nat} {val : BitVec 32} {m : Mem 64}
    (hk : FidSolveInv scr0 mv nc0 scr)
    (hlo : 4195 ≤ idx) (hhi : idx < 4224)
    (h4206 : idx ≠ fkhAlen) (h4207 : idx ≠ fkhAcap) (h4214 : idx ≠ fkhMaxV)
    (hpk : pk = scr.set idx val)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf pk ⋆ (Fr ⋆ R))) m) :
    FidSolveInv scr0 mv nc0 pk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk ⋆ Fr ⋆ R) m :=
  ⟨hpk ▸ fidSolveInv_set hk idx val hlo hhi h4206 h4207 h4214, by simpa only [sep_assoc] using hm⟩

public theorem solve_call_backtrack {Γ : Env} {P : SolveFrame} {hp : BitVec 64} {h : FullHdr}
    {Fr R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {scr0 scra : List (BitVec 32)}
    {ma : Mem 64} {lvl : BitVec 32} {k : Tup Val [] → Expr Val Cont [i64]}
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (defKittenBacktrackSpecWith P))
    (hP : P hp h scr0.length Fr)
    (hka : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scra)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ Fr ⋆ R) ma)
    (hk : ∀ scrb mb,
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ Fr ⋆ R) mb →
      wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_def_kitten_backtrack"
      (Arg.var hp, Arg.var lvl, ()) k) ma := by
  refine wp_call_of_spec _ _ (hBt _ ma _ X ?_)
  dsimp only [defKittenBacktrackSpecWith, vals, Arg.val]
  refine ⟨h, scra, Fr, R, hka.2.1.symm ▸ hP, hka.1, hma, fun scrb mb hlen hpres hmb => ?_⟩
  exact hk scrb mb (fidSolveInv_of_backtrack hka hlen hpres) hmb

public theorem solve_call_assign {Γ : Env} {P : SolveFrame} {hp : BitVec 64} {h : FullHdr}
    {Fr R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {scr0 scra : List (BitVec 32)}
    {ma : Mem 64} {lit rsn : BitVec 32} {k : Tup Val [] → Expr Val Cont [i64]}
    (hAsgn : Γ.Has "kissat_def_kitten_assign" (defKittenAssignSpecWith P))
    (hP : P hp h scr0.length Fr)
    (hka : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scra)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ Fr ⋆ R) ma)
    (hk : ∀ scrb mb,
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrb →
      (∀ i < 4224, i ≠ fkhTrlEnd → i ≠ fkhUnass → scrb[i]? = scra[i]?) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ Fr ⋆ R) mb →
      wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
      (Arg.var hp, Arg.var lit, Arg.var rsn, ()) k) ma := by
  refine wp_call_of_spec _ _ (hAsgn _ ma _ X ?_)
  dsimp only [defKittenAssignSpecWith, vals, Arg.val]
  refine ⟨h, scra, Fr, R, hka.2.1.symm ▸ hP, hka.1, hma, fun scrb mb hlen hpres hmb => ?_⟩
  have hmin := fidK6BufOk_min_len hka.1
  have hlo : ∀ i < 4224, i ≠ fkhTrlEnd → i ≠ fkhUnass → scrb[i]? = scra[i]? :=
    fun i hi h97 h98 => hpres i (by unfold fidK6MinLen at hmin; omega) h97 h98
      (Or.inl hi) (Or.inl (by omega)) (Or.inl (by omega))
  exact hk scrb mb (fidSolveInv_of_assign hka hlen hpres) hlo hmb

public theorem solve_call_propagate {Γ : Env} {P : SolveFrame} {hp : BitVec 64} {h : FullHdr}
    {Fr R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {scr0 scra : List (BitVec 32)}
    {ma : Mem 64} {k : Tup Val [i32] → Expr Val Cont [i64]}
    (hProp : Γ.Has "kissat_def_kitten_propagate" (defKittenPropagateSpecWith P))
    (hP : P hp h scr0.length Fr)
    (hka : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scra)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ Fr ⋆ R) ma)
    (hk : ∀ confl scrb mb,
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ Fr ⋆ R) mb →
      wp Γ Q X (k (confl, ())) mb) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i32]) "kissat_def_kitten_propagate"
      (Arg.var hp, ()) k) ma := by
  refine wp_call_of_spec _ _ (hProp _ ma _ X ?_)
  dsimp only [defKittenPropagateSpecWith, vals, Arg.val]
  refine ⟨h, scra, Fr, R, hka.2.1.symm ▸ hP, hka.1, hma,
    fun confl scrb mb hokb hlen h1 _ h3 _ _ h6 hmb => ?_⟩
  exact hk confl scrb mb (fidSolveInv_of_propagate hka hokb hlen h1 h3 h6) hmb

public theorem solve_call_analyze {Γ : Env} {P : SolveFrame} {hp : BitVec 64} {h : FullHdr}
    {Fr R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {scr0 scra : List (BitVec 32)}
    {ma : Mem 64} {confl : BitVec 32} {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (hAna : Γ.Has "kissat_def_kitten_analyze" (defKittenAnalyzeSpecWith P))
    (hP : P hp h scr0.length Fr)
    (hka : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scra)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ Fr ⋆ R) ma)
    (hk : ∀ ok scrb mb,
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ Fr ⋆ R) mb →
      wp Γ Q X (k (ok, ())) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_def_kitten_analyze"
      (Arg.var hp, Arg.var confl, ()) k) ma := by
  refine wp_call_of_spec _ _ (hAna _ ma _ X ?_)
  dsimp only [defKittenAnalyzeSpecWith, vals, Arg.val]
  refine ⟨h, scra, Fr, R, hka.2.1.symm ▸ hP, hka.1, hma,
    fun ok scrb mb hokb hlen h1 h2 h3 h4 _ _ _ _ _ h10 _ _ _ hmb => ?_⟩
  exact hk ok scrb mb (fidSolveInv_of_analyze hka hokb hlen h1 h2 h3 h4 h10) hmb

/-! ## 3. Sub-AST Combinators & Initial Unit-Scan Loop -/

@[reducible, expose] public def solveScrPtr {ts : List Ty} (pScr : Val i64) (idx : Val i32)
    (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var idx, ()) } fun p1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p1.fst, Arg.imm 4, ()) } fun p2 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pScr, Arg.var p2.fst, ()) } fun p3 => k p3.fst

@[reducible, expose] public def solveScrOffPtr {ts : List Ty} (pScr : Val i64)
    (base idx : Val i32) (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
              args := (Arg.var base, Arg.var idx, ()) } fun p =>
  solveScrPtr pScr p.fst k

@[reducible, expose] public def solveScrImmPtr {ts : List Ty} (pScr : Val i64) (idx : BitVec 32)
    (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm idx, ()) } fun p1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p1.fst, Arg.imm 4, ()) } fun p2 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pScr, Arg.var p2.fst, ()) } fun p3 => k p3.fst

@[expose] public def solveUnitLoopExpr (pScr hp : BitVec 64)
    (mv nv nc acap nuni : BitVec 32) (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let o_vals2 : BitVec 32 := 4224 + 9 * mv; let o_off : BitVec 32 := 4224 + 29 * mv
  let o_uni : BitVec 32 := 4224 + 41 * mv; let o_ar : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_47 =>
   Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
               args := (Arg.var p_47.fst, Arg.var nuni, ()) } fun p_48 =>
   Expr.jnz (Arg.var p_48.fst)
    (solveScrOffPtr pScr o_uni p_47.fst fun p_52 => Expr.load i32 (Arg.var p_52) fun ld_7 =>
     Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var p_47.fst, Arg.imm 1, ()) } fun p =>
      Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
     Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                 args := (Arg.var ld_7, Arg.var nc, ()) } fun p_53 =>
     Expr.jnz (Arg.var p_53.fst)
      (solveScrOffPtr pScr o_off ld_7 fun p_57 => Expr.load i32 (Arg.var p_57) fun ld_8 =>
       Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ())
        Blocks.nil) fun Js =>
       Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                   args := (Arg.var ld_8, Arg.var acap, ()) } fun p_58 =>
       Expr.jnz (Arg.var p_58.fst)
        (solveScrOffPtr pScr o_ar ld_8 fun p_62 => Expr.load i32 (Arg.var p_62) fun ld_9 =>
         Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ())
          Blocks.nil) fun Js =>
         Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                     args := (Arg.var nv, Arg.imm 1, ()) } fun p_63 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var ld_9, Arg.var p_63.fst, ()) } fun p_64 =>
         Expr.jnz (Arg.var p_64.fst)
          (solveScrOffPtr pScr o_vals2 ld_9 fun p_68 => Expr.load i32 (Arg.var p_68) fun ld_10 =>
           Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                       args := (Arg.var ld_10, Arg.imm 2, ()) } fun p_69 =>
           Expr.jnz (Arg.var p_69.fst)
            (solveScrImmPtr pScr 4199 fun p => Expr.store (Arg.var ld_7) (Arg.var p)
              (Expr.ret (rs := [i64]) (Arg.imm 20, ())))
            (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ())
              Blocks.nil) fun Js =>
             Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                         args := (Arg.var ld_10, Arg.imm 0, ()) } fun p_70 =>
             Expr.jnz (Arg.var p_70.fst)
              (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
                (Arg.var hp, Arg.var ld_9, Arg.var ld_7, PUnit.unit) fun _ =>
               Expr.jump Js.fst ())
              (Expr.jump Js.fst ())))
          (Expr.jump Js.fst ()))
        (Expr.jump Js.fst ()))
      (Expr.jump Js.fst ()))
    cont) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public theorem solve_unit_loop_wp {Γ : Env} {P : SolveFrame} {hp : BitVec 64} {h : FullHdr}
    {Fr R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {scr0 scr_in : List (BitVec 32)}
    {mv nv nc acap nuni : BitVec 32} {m_in : Mem 64} {cont : Expr Val Cont [i64]}
    (hAsgn : Γ.Has "kissat_def_kitten_assign" (defKittenAssignSpecWith P))
    (hP : P hp h scr0.length Fr)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat) (hnc_le : nc.toNat ≤ 4 * mv.toNat)
    (hnuni_le : nuni.toNat ≤ 2 * mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length)
    (hlt_cap : scr0.length < 2 ^ 30)
    (hnc_in : scr_in[fkhNc]? = some nc) (hac_in : scr_in[fkhAcap]? = some acap)
    (hk_in : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scr_in)
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ Fr ⋆ R) m_in)
    (hQret : ∀ (r : BitVec 64) (scrf : List (BitVec 32)) (mf : Mem 64),
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrf →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ Fr ⋆ R) mf → Q (r, ()) mf)
    (hCont : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ Fr ⋆ R) mb → wp Γ Q X cont mb) :
    wp Γ Q X (solveUnitLoopExpr h.scratch_buf hp mv nv nc acap nuni cont) m_in := by
  let UMem : List (BitVec 32) → Mem 64 → Prop := fun scr m =>
    FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scr ∧
    scr[fkhNc]? = some nc ∧ scr[fkhAcap]? = some acap ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Fr ⋆ R) m
  dsimp only [solveUnitLoopExpr, solveScrOffPtr, solveScrImmPtr, solveScrPtr]
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
    (fun st => st.1) (fun st => nuni.toNat - st.1.toNat)
    (fun st ma => st.1.toNat ≤ nuni.toNat ∧ UMem st.2 ma) ?_ ?_
  · intro _ hL1
    sym =>
      fsteps_nogrp
      ftactic => exact hL1 (0#32, scr_in) m_in ⟨Nat.zero_le _, hk_in, hnc_in, hac_in, hm_in⟩
  · rintro _ ⟨idx, scra⟩ ma ⟨hidx_le, hka, hnca, haca, hma⟩ hL1
    dsimp only at hidx_le hka hnca haca hma hL1
    rw [Blocks.get_here]
    have hla : scra.length = scr0.length := hka.2.1
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hidx_lt : idx.toNat < nuni.toNat := hc
        have hidx1 : (idx + 1#32).toNat = idx.toNat + 1 := fa2_bv32_add1_toNat (by omega)
        refine wp_join0 (fun mb => ∃ scrb, UMem scrb mb) ?_ ?_
        · rintro _ mb ⟨scrb, hkb, hncb, hacb, hmb⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hL1 (idx + 1#32, scrb) mb (by dsimp only; rw [hidx1]; omega)
                ⟨by dsimp only; rw [hidx1]; omega, hkb, hncb, hacb, hmb⟩
        · intro _ hJ1
          sym =>
            fsteps_nogrp
            · ftactic =>
              refine wp_join0 (fun mb => ∃ scrb, UMem scrb mb) ?_ ?_
              · rintro _ mb h_pack; rw [Blocks.get_here]; exact hJ1 mb h_pack
              · intro _ hJ2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    refine wp_join0 (fun mb => ∃ scrb, UMem scrb mb) ?_ ?_
                    · rintro _ mb h_pack; rw [Blocks.get_here]; exact hJ2 mb h_pack
                    · intro _ hJ3
                      have h2nv : (nv <<< 1#32).toNat = 2 * nv.toNat :=
                        fa2_bv32_shl1_toNat (by omega)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hstep := solve_step_set hka (idx := 4199) (by decide) (by decide)
                            (by decide) (by decide) (by decide) (by assumption) (by assumption)
                          exact hQret 20#64 _ _ hstep.1 hstep.2
                        · ftactic =>
                          refine wp_join0 (fun mb => ∃ scrb, UMem scrb mb) ?_ ?_
                          · rintro _ mb h_pack; rw [Blocks.get_here]; exact hJ3 mb h_pack
                          · intro _ hJ4
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                refine solve_call_assign hAsgn hP hka hma ?_
                                intro scrb mb hkb hlo hmb
                                have hncb : scrb[fkhNc]? = some nc := by
                                  rw [hlo fkhNc (by decide) (by decide) (by decide)]; exact hnca
                                have hacb : scrb[fkhAcap]? = some acap := by
                                  rw [hlo fkhAcap (by decide) (by decide) (by decide)]; exact haca
                                exact hJ4 mb ⟨scrb, hkb, hncb, hacb, hmb⟩
                              · ftactic => exact ⟨scra, hka, hnca, haca, hma⟩
                        · ftactic => exact ⟨scra, hka, hnca, haca, hma⟩
                  · ftactic => exact ⟨scra, hka, hnca, haca, hma⟩
            · ftactic => exact ⟨scra, hka, hnca, haca, hma⟩
      · ftactic => exact hCont scra ma hka hma

/-! ## 4. Decision-Variable Picker (`solve_scan_heap_wp` & `solve_pick_wp`) -/

@[expose] public def solveScanHeapExpr (J_exit : Cont [i32, i32, i32])
    (pScr : BitVec 64) (mv nv miss start : BitVec 32) : Expr Val Cont [i64] :=
  let o_vals : BitVec 32 := 4224 + 2 * mv; let o_vals2 : BitVec 32 := 4224 + 9 * mv
  Expr.group (sig := [[i32, i32]]) (fun Js_h => Blocks.cons (fun p =>
   Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
               args := (Arg.var p.fst, Arg.var nv, ()) } fun p_a =>
   Expr.jnz (Arg.var p_a.fst)
    (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                 args := (Arg.var p.snd.fst, Arg.var nv, ()) } fun p_b =>
     Expr.jnz (Arg.var p_b.fst)
      (Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                   args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_c =>
       solveScrOffPtr pScr o_vals2 p_c.fst fun p_d => Expr.load i32 (Arg.var p_d) fun ld_v =>
       Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                   args := (Arg.var ld_v, Arg.imm 0, ()) } fun p_e =>
       Expr.jnz (Arg.var p_e.fst)
        (Expr.jump J_exit (Arg.var p.fst, Arg.var p.fst, Arg.var p.snd.fst, ()))
        (solveScrOffPtr pScr o_vals p.fst fun p_f => Expr.load i32 (Arg.var p_f) fun ld_nxt =>
         Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var p.snd.fst, Arg.imm 1, ()) } fun p_g =>
         Expr.jump Js_h.fst (Arg.var ld_nxt, Arg.var p_g.fst, ())))
      (Expr.jump J_exit (Arg.var p.fst, Arg.var miss, Arg.var p.snd.fst, ())))
    (Expr.jump J_exit (Arg.var p.fst, Arg.var miss, Arg.var p.snd.fst, ())))
   Blocks.nil) fun Js => Expr.jump Js.fst (Arg.var start, Arg.imm 0, ())

@[expose] public def solvePickExpr (J_main : Cont [i32]) (pScr hp : BitVec 64)
    (mv nv cur0 : BitVec 32) : Expr Val Cont [i64] :=
  let o_ph : BitVec 32 := 4224 + 6 * mv; let o_vals2 : BitVec 32 := 4224 + 9 * mv
  Expr.group (sig := [[i32, i32, i32]]) (fun _ => Blocks.cons (fun p_72 =>
   Expr.group (sig := [[i32, i32, i32]]) (fun _ => Blocks.cons (fun p_73 =>
    Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun p_74 =>
     Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                 args := (Arg.var p_74.snd.fst, Arg.imm 4294967295, ()) } fun p_75 =>
     Expr.jnz (Arg.var p_75.fst) (Expr.ret (rs := [i64]) (Arg.imm 10, ()))
      (solveScrImmPtr pScr 4202 fun p_78 => Expr.store (Arg.var p_74.snd.fst) (Arg.var p_78)
       (solveScrOffPtr pScr o_ph p_74.snd.fst fun p_82 => Expr.load i32 (Arg.var p_82) fun ld_13 =>
        solveScrImmPtr pScr 4213 fun p_85 => Expr.load i32 (Arg.var p_85) fun ld_14 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.xor i32,
                    args := (Arg.var ld_13, Arg.var ld_14, ()) } fun p_86 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                    args := (Arg.var p_86.fst, Arg.imm 1, ()) } fun p_87 =>
        solveScrImmPtr pScr 4195 fun p_90 =>
        solveScrImmPtr pScr 4195 fun p_93 => Expr.load i32 (Arg.var p_93) fun ld =>
        Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var ld, Arg.imm 1, ()) } fun p_94 =>
        Expr.store (Arg.var p_94.fst) (Arg.var p_90)
         (Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                      args := (Arg.var p_74.snd.fst, Arg.imm 1, ()) } fun p_95 =>
          Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                      args := (Arg.var p_95.fst, Arg.var p_87.fst, ()) } fun p_96 =>
          Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
            (Arg.var hp, Arg.var p_96.fst, Arg.imm 4294967295, PUnit.unit) fun _ =>
          Expr.call (as := [i64]) (bs := [i32]) "kissat_def_kitten_propagate"
            (Arg.var hp, PUnit.unit) fun p => Expr.jump J_main (Arg.var p.fst, ())))))
    Blocks.nil) fun Js =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                args := (Arg.var p_73.snd.fst, Arg.imm 4294967295, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
     (Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun p =>
       Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil) fun Js =>
      Expr.group (sig := [[i32]]) (fun Js_3 => Blocks.cons (fun p =>
       Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                   args := (Arg.var p.fst, Arg.var nv, ()) } fun p_74 =>
       Expr.jnz (Arg.var p_74.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                     args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_75 =>
         solveScrOffPtr pScr o_vals2 p_75.fst fun p_79 => Expr.load i32 (Arg.var p_79) fun ld =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                     args := (Arg.var ld, Arg.imm 0, ()) } fun p_80 =>
         Expr.jnz (Arg.var p_80.fst)
          (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.fst, ()))
          (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
           Expr.jump Js_3.fst (Arg.var p.fst, ())))
        (Expr.jump Js.fst (Arg.var p.fst, Arg.var p_73.snd.fst, ()))) Blocks.nil) fun Js =>
      Expr.jump Js.fst (Arg.imm 0, ()))
     (Expr.jump Js.fst (Arg.var p_73.fst, Arg.var p_73.snd.fst, ())))
   Blocks.nil) fun Js =>
   Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
               args := (Arg.var p_72.snd.fst, Arg.imm 4294967295, ()) } fun p =>
   Expr.jnz (Arg.var p.fst)
    (solveScrImmPtr pScr 4201 fun p => Expr.load i32 (Arg.var p) fun ld_13 =>
     Expr.group (sig := [[i32, i32, i32]]) (fun _ => Blocks.cons (fun p =>
      Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ()))
      Blocks.nil) fun Js => solveScanHeapExpr Js.fst pScr mv nv p_72.snd.fst ld_13)
    (Expr.jump Js.fst (Arg.var p_72.fst, Arg.var p_72.snd.fst, Arg.var p_72.snd.snd.fst, ())))
  Blocks.nil) fun Js => solveScanHeapExpr Js.fst pScr mv nv 4294967295 cur0

private theorem solve_scan_heap_wp {Γ : Env} {hp : BitVec 64} {h : FullHdr}
    {Fr R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {J_exit : Cont [i32, i32, i32]}
    {scr : List (BitVec 32)} {mv nv miss start : BitVec 32} {m_in : Mem 64}
    (hmv_hi : mv.toNat ≤ 8192) (hnv_le : nv.toNat ≤ mv.toNat)
    (hlen : 4224 + 47 * mv.toNat ≤ scr.length)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Fr ⋆ R) m_in)
    (hmiss : miss = 4294967295#32)
    (hJ : ∀ cur best cnt, (best ≠ 4294967295#32 → best.toNat < nv.toNat) →
      J_exit (cur, best, cnt, ()) m_in) :
    wp Γ Q X (solveScanHeapExpr J_exit h.scratch_buf mv nv miss start) m_in := by
  dsimp only [solveScanHeapExpr, solveScrOffPtr, solveScrPtr]
  refine wp_while_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
    (fun st => (st.1, st.2, ())) (fun st => nv.toNat - st.2.toNat)
    (fun st => st.2.toNat ≤ nv.toNat) ?_ ?_
  · intro _ hLh
    sym =>
      fsteps_nogrp
      ftactic => exact hLh (start, 0#32) (Nat.zero_le _)
  · rintro _ ⟨cur, cnt⟩ hcnt_le hLh
    dsimp only at hcnt_le hLh
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic => exact fun _ => by assumption
      · ftactic =>
        have hcnt_lt : cnt.toNat < nv.toNat := by assumption
        have hcnt1 : (cnt + 1#32).toNat = cnt.toNat + 1 := fa2_bv32_add1_toNat (by omega)
        exact hLh (_, cnt + 1#32) (by dsimp only; rw [hcnt1]; omega)
          (by dsimp only; rw [hcnt1]; omega)
      · ftactic => exact fun hn => (hn hmiss).elim
      · ftactic => exact fun hn => (hn hmiss).elim

public theorem solve_pick_wp {Γ : Env} {P : SolveFrame} {hp : BitVec 64} {h : FullHdr}
    {Fr R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {J_main : Cont [i32]}
    {scr0 scra : List (BitVec 32)} {mv nv cur0 : BitVec 32} {ma : Mem 64}
    (hAsgn : Γ.Has "kissat_def_kitten_assign" (defKittenAssignSpecWith P))
    (hProp : Γ.Has "kissat_def_kitten_propagate" (defKittenPropagateSpecWith P))
    (hP : P hp h scr0.length Fr)
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat)
    (hka : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scra)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ Fr ⋆ R) ma)
    (hQret : ∀ (r : BitVec 64) (scrf : List (BitVec 32)) (mf : Mem 64),
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrf →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ Fr ⋆ R) mf → Q (r, ()) mf)
    (hJmain : ∀ confl scrb mb,
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ Fr ⋆ R) mb →
      J_main (confl, ()) mb) :
    wp Γ Q X (solvePickExpr J_main h.scratch_buf hp mv nv cur0) ma := by
  have hmv_s : scra[fkhMaxV]?.getD 0#32 = mv := by rw [hka.2.2.2.2.1, hmv_eq]
  have hlen_scr : 4224 + 47 * mv.toNat ≤ scra.length := by
    have := hka.1.2.2.1; rw [hmv_s] at this; omega
  dsimp only [solvePickExpr, solveScrOffPtr, solveScrImmPtr, solveScrPtr]
  refine wp_join_state_pure (ts := [i32, i32, i32]) (α := BitVec 32 × BitVec 32 × BitVec 32)
    (fun st => (st.1, st.2.1, st.2.2, ()))
    (fun st => st.2.1 ≠ 4294967295#32 → st.2.1.toNat < nv.toNat) ?_ ?_
  · rintro _ ⟨cur1, best1, cnt1⟩ hbest1
    dsimp only at hbest1
    rw [Blocks.get_here]
    refine wp_join_state_pure (ts := [i32, i32, i32]) (α := BitVec 32 × BitVec 32 × BitVec 32)
      (fun st => (st.1, st.2.1, st.2.2, ()))
      (fun st => st.2.1 ≠ 4294967295#32 → st.2.1.toNat < nv.toNat) ?_ ?_
    · rintro _ ⟨cur2, best2, cnt2⟩ hbest2
      dsimp only at hbest2
      rw [Blocks.get_here]
      refine wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
        (fun st => (st.1, st.2, ()))
        (fun st => st.2 ≠ 4294967295#32 → st.2.toNat < nv.toNat) ?_ ?_
      · rintro _ ⟨_, best⟩ hbest
        dsimp only at hbest
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic => exact hQret 10#64 scra ma hka hma
          · ftactic =>
            have hbest_lt : best.toNat < nv.toNat := hbest hc
            have hka1 : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
                (scr0[fkhOrigNc]?.getD 0#32).toNat _ :=
              fidSolveInv_set hka 4202 best (by decide) (by decide)
                (by decide) (by decide) (by decide)
            have hstep := solve_step_set (hk := (by assumption : _ = scra.set 4202 best) ▸ hka1)
              (idx := 4195) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by assumption) (by assumption)
            refine solve_call_assign hAsgn hP hstep.1 hstep.2 ?_
            intro scrc mc hkc _ hmc
            refine solve_call_propagate hProp hP hkc hmc ?_
            intro confl scrd md hkd hmd
            exact hJmain confl scrd md hkd hmd
      · intro _ hJ3
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hmiss : best2 = 4294967295#32 := hc
            refine wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
              (fun st => (st.1, st.2, ()))
              (fun st => st.2 ≠ 4294967295#32 → st.2.toNat < nv.toNat) ?_ ?_
            · rintro _ ⟨cur3, best3⟩ h3
              rw [Blocks.get_here]; exact hJ3 (cur3, best3) h3
            · intro _ hJ3i
              refine wp_while_state_pure (ts := [i32]) (α := BitVec 32)
                (fun cur => (cur, ())) (fun cur => nv.toNat - cur.toNat)
                (fun cur => cur.toNat ≤ nv.toNat) ?_ ?_
              · intro _ hL3
                sym =>
                  fsteps_nogrp
                  ftactic => exact Nat.zero_le _
              · rintro _ cur hcur_le hL3
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hJ3i (cur, cur) (fun _ => by assumption)
                  · ftactic =>
                    have hcur_lt : cur.toNat < nv.toNat := by assumption
                    have hcur1 : (cur + 1).toNat = cur.toNat + 1 :=
                      fa2_bv32_add1_toNat (by omega)
                    rw [hcur1]; omega
                  · ftactic =>
                    have hcur_lt : cur.toNat < nv.toNat := by assumption
                    have hcur1 : (cur + 1).toNat = cur.toNat + 1 :=
                      fa2_bv32_add1_toNat (by omega)
                    rw [hcur1]; omega
                  · ftactic => exact hJ3i (cur, best2) (fun hn => (hn hmiss).elim)
          · ftactic => exact hJ3 (cur2, best2) hbest2
    · intro _ hJ2
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hmiss : best1 = 4294967295#32 := hc
          refine wp_join_state_pure (ts := [i32, i32, i32]) (α := BitVec 32 × BitVec 32 × BitVec 32)
            (fun st => (st.1, st.2.1, st.2.2, ()))
            (fun st => st.2.1 ≠ 4294967295#32 → st.2.1.toNat < nv.toNat) ?_ ?_
          · rintro _ ⟨cur2, best2, cnt2⟩ h2
            rw [Blocks.get_here]; exact hJ2 (cur2, best2, cnt2) h2
          · intro _ hJ2i
            exact solve_scan_heap_wp hmv_hi hnv_le hlen_scr hma hmiss
              (fun cur best cnt hb => hJ2i (cur, best, cnt) hb)
        · ftactic => exact hJ2 (cur1, best1, cnt1) hbest1
  · intro _ hJ1
    exact solve_scan_heap_wp hmv_hi hnv_le hlen_scr hma rfl
      (fun cur best cnt hb => hJ1 (cur, best, cnt) hb)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
