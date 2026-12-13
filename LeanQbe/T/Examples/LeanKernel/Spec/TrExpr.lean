/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Spec.Typing

/-!
# Kernel Expression Translation (`LeanKernel/Spec/TrExpr`)

Layer 1B `lean4lean`-style translation from the 12-constructor kernel `Core.Spec.LkExpr`
into the 6-constructor pure declarative CIC calculus `Spec.VExpr` (`0` direct C0/ISA/`Lean`
imports, `0` `sorry`):
- Exact name bijection `lkNameToVName` / `vNameToLkName` with roundtrip proofs,
- Universe level translation `lkLevelToVLevel` / `lkLevelsToVLevels` (rejecting `.mvar`),
- Local context `VLCtx` tracking both `.vlam` (`cdecl`/binders) and `.vlet` (`ldecl`/`letE`)
  for exact $\zeta$-reduction semantics,
- Literal desugaring `trNatLit` (`Nat.zero`/`Nat.succ^n`) and `trStrLit`
  (`String.ofList [Char.ofNat cp_i, ...]`), plus `NatOpsDefEqSound` expressing all 15 kernel
  `Nat.*` ops as derived `VEnv.IsDefEq` consequences,
- Real `0`-`sorry` `TrProj` translating `.proj sname idx e` via the structure's recursor with the
  exact `type_checker.cpp:240-285` `is_prop` Prop-elimination guard,
- `TrExprS`, `TrExpr`, and `TrTyping` for all 12 `LkExpr` constructors (rejecting `.mvar`,
  erasing `.mdata`, $\zeta$-eliminating `.letE`),
- Groundness bridge lemma `TrExprS.isGround_of_empty`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec

public section

/-! ## 1. Exact Bijection `LkName ↔ VName` -/

/-- Map a kernel `LkName` to a pure Layer 1A `VName`. -/
@[expose] def lkNameToVName : LkName → VName
  | .anonymous => .anonymous
  | .str pre s => .str (lkNameToVName pre) s
  | .num pre n => .num (lkNameToVName pre) n

/-- Inverse map from pure Layer 1A `VName` back to `LkName`. -/
@[expose] def vNameToLkName : VName → LkName
  | .anonymous => .anonymous
  | .str pre s => .str (vNameToLkName pre) s
  | .num pre n => .num (vNameToLkName pre) n

theorem vNameToLkName_lkNameToVName (n : LkName) : vNameToLkName (lkNameToVName n) = n := by
  induction n with
  | anonymous => rfl
  | str _ _ ih => simp [lkNameToVName, vNameToLkName, ih]
  | num _ _ ih => simp [lkNameToVName, vNameToLkName, ih]

theorem lkNameToVName_vNameToLkName (n : VName) : lkNameToVName (vNameToLkName n) = n := by
  induction n with
  | anonymous => rfl
  | str _ _ ih => simp [lkNameToVName, vNameToLkName, ih]
  | num _ _ ih => simp [lkNameToVName, vNameToLkName, ih]

theorem lkNameToVName_inj {n1 n2 : LkName} (h : lkNameToVName n1 = lkNameToVName n2) :
    n1 = n2 := by
  have h' := congrArg vNameToLkName h
  simpa [vNameToLkName_lkNameToVName] using h'

theorem lkNameToVName_lkStrName1 (s : String) :
    lkNameToVName (lkStrName1 s) = VName.mkStr1 s :=
  rfl

theorem lkNameToVName_lkStrName2 (s1 s2 : String) :
    lkNameToVName (lkStrName2 s1 s2) = VName.mkStr2 s1 s2 :=
  rfl

/-! ## 2. Universe-Level Translation (`LkLevel → Option VLevel`) -/

/-- Look up the positional de Bruijn index of universe parameter `target` in `lps`. -/
@[expose] def lkLookupParamIdx : List LkName → LkName → Option Nat
  | [], _ => none
  | p :: ps, target =>
    if p == target then some 0
    else (lkLookupParamIdx ps target).map (· + 1)

/-- Translate a kernel `LkLevel` to a `VLevel` relative to level parameter list `lps`
(rejecting `.mvar` and undefined `.param`s). -/
@[expose] def lkLevelToVLevel (lps : List LkName) : LkLevel → Option VLevel
  | .zero => some .zero
  | .succ u => (lkLevelToVLevel lps u).map .succ
  | .max u v =>
    match lkLevelToVLevel lps u, lkLevelToVLevel lps v with
    | some u', some v' => some (.max u' v')
    | _, _ => none
  | .imax u v =>
    match lkLevelToVLevel lps u, lkLevelToVLevel lps v with
    | some u', some v' => some (.imax u' v')
    | _, _ => none
  | .param n => (lkLookupParamIdx lps n).map .param
  | .mvar _ => none

/-- Translate a list of kernel `LkLevel`s relative to `lps`. -/
@[expose] def lkLevelsToVLevels (lps : List LkName) : List LkLevel → Option (List VLevel)
  | [] => some []
  | u :: us =>
    match lkLevelToVLevel lps u, lkLevelsToVLevels lps us with
    | some u', some us' => some (u' :: us')
    | _, _ => none

theorem lkLookupParamIdx_lt {lps : List LkName} {nm : LkName} {i : Nat}
    (h : lkLookupParamIdx lps nm = some i) : i < lps.length := by
  induction lps generalizing i with
  | nil => cases h
  | cons p ps ih =>
    simp only [lkLookupParamIdx] at h
    split at h
    · cases h; exact Nat.zero_lt_succ _
    · cases hm : lkLookupParamIdx ps nm with
      | none => rw [hm] at h; cases h
      | some j =>
        rw [hm] at h
        cases h
        exact Nat.succ_lt_succ (ih hm)

theorem lkLookupParamIdx_getElem_eq {lps : List LkName} {nm : LkName} {i : Nat}
    (h : lkLookupParamIdx lps nm = some i) :
    lps[i]'(lkLookupParamIdx_lt h) = nm := by
  induction lps generalizing i with
  | nil => cases h
  | cons p ps ih =>
    simp only [lkLookupParamIdx] at h
    split at h
    · next heq =>
      cases h
      exact eq_of_beq heq
    · cases hm : lkLookupParamIdx ps nm with
      | none => rw [hm] at h; cases h
      | some j =>
        rw [hm] at h
        cases h
        exact ih hm

theorem lkLevelToVLevel_wf {lps : List LkName} {u : LkLevel} {v : VLevel}
    (h : lkLevelToVLevel lps u = some v) : v.WF lps.length := by
  induction u generalizing v with
  | zero => cases h; trivial
  | succ u ih =>
    simp only [lkLevelToVLevel] at h
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at h; cases h
    | some u' =>
      rw [hu] at h; cases h
      exact @ih u' hu
  | max u w ihu ihw =>
    simp only [lkLevelToVLevel] at h
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at h; cases h
    | some u' =>
      cases hw : lkLevelToVLevel lps w with
      | none => rw [hu, hw] at h; cases h
      | some w' => rw [hu, hw] at h; cases h; exact ⟨ihu hu, ihw hw⟩
  | imax u w ihu ihw =>
    simp only [lkLevelToVLevel] at h
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at h; cases h
    | some u' =>
      cases hw : lkLevelToVLevel lps w with
      | none => rw [hu, hw] at h; cases h
      | some w' => rw [hu, hw] at h; cases h; exact ⟨ihu hu, ihw hw⟩
  | param n =>
    simp only [lkLevelToVLevel] at h
    cases hi : lkLookupParamIdx lps n with
    | none => rw [hi] at h; cases h
    | some i => rw [hi] at h; cases h; exact lkLookupParamIdx_lt hi
  | mvar _ => cases h

theorem lkLevelToVLevel_no_mvar {lps : List LkName} {u : LkLevel} {v : VLevel}
    (h : lkLevelToVLevel lps u = some v) : u.structHasMVar = false := by
  induction u generalizing v with
  | zero => rfl
  | succ u ih =>
    simp only [lkLevelToVLevel] at h
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at h; cases h
    | some u' =>
      rw [hu] at h; cases h
      exact @ih u' hu
  | max u w ihu ihw =>
    simp only [lkLevelToVLevel] at h
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at h; cases h
    | some u' =>
      cases hw : lkLevelToVLevel lps w with
      | none => rw [hu, hw] at h; cases h
      | some w' =>
        rw [hu, hw] at h; cases h
        simp [LkLevel.structHasMVar, ihu hu, ihw hw]
  | imax u w ihu ihw =>
    simp only [lkLevelToVLevel] at h
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at h; cases h
    | some u' =>
      cases hw : lkLevelToVLevel lps w with
      | none => rw [hu, hw] at h; cases h
      | some w' =>
        rw [hu, hw] at h; cases h
        simp [LkLevel.structHasMVar, ihu hu, ihw hw]
  | param _ => rfl
  | mvar _ => cases h

theorem lkLevelToVLevel_no_param_of_nil {u : LkLevel} {v : VLevel}
    (h : lkLevelToVLevel [] u = some v) : u.structHasParam = false := by
  induction u generalizing v with
  | zero => rfl
  | succ u ih =>
    simp only [lkLevelToVLevel] at h
    cases hu : lkLevelToVLevel [] u with
    | none => rw [hu] at h; cases h
    | some u' => rw [hu] at h; cases h; exact ih hu
  | max u w ihu ihw =>
    simp only [lkLevelToVLevel] at h
    cases hu : lkLevelToVLevel [] u with
    | none => rw [hu] at h; cases h
    | some u' =>
      cases hw : lkLevelToVLevel [] w with
      | none => rw [hu, hw] at h; cases h
      | some w' =>
        rw [hu, hw] at h; cases h
        simp [LkLevel.structHasParam, ihu hu, ihw hw]
  | imax u w ihu ihw =>
    simp only [lkLevelToVLevel] at h
    cases hu : lkLevelToVLevel [] u with
    | none => rw [hu] at h; cases h
    | some u' =>
      cases hw : lkLevelToVLevel [] w with
      | none => rw [hu, hw] at h; cases h
      | some w' =>
        rw [hu, hw] at h; cases h
        simp [LkLevel.structHasParam, ihu hu, ihw hw]
  | param _ => cases h
  | mvar _ => cases h

theorem lkLevelToVLevel_eval {lps : List LkName} {u : LkLevel} {v : VLevel}
    (ρ : LkName → Nat) (h : lkLevelToVLevel lps u = some v) :
    u.eval ρ = v.eval (fun i => match lps[i]? with | some nm => ρ nm | none => 0) := by
  induction u generalizing v with
  | zero => cases h; rfl
  | succ u ih =>
    simp only [lkLevelToVLevel] at h
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at h; cases h
    | some u' => rw [hu] at h; cases h; simp [LkLevel.eval, VLevel.eval, ih hu]
  | max u w ihu ihw =>
    simp only [lkLevelToVLevel] at h
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at h; cases h
    | some u' =>
      cases hw : lkLevelToVLevel lps w with
      | none => rw [hu, hw] at h; cases h
      | some w' => rw [hu, hw] at h; cases h; simp [LkLevel.eval, VLevel.eval, ihu hu, ihw hw]
  | imax u w ihu ihw =>
    simp only [lkLevelToVLevel] at h
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at h; cases h
    | some u' =>
      cases hw : lkLevelToVLevel lps w with
      | none => rw [hu, hw] at h; cases h
      | some w' =>
        rw [hu, hw] at h; cases h
        simp [LkLevel.eval, VLevel.eval, lkNatIMax, ihu hu, ihw hw]
  | param n =>
    simp only [lkLevelToVLevel] at h
    cases hi : lkLookupParamIdx lps n with
    | none => rw [hi] at h; cases h
    | some i =>
      rw [hi] at h; cases h
      have hlt := lkLookupParamIdx_lt hi
      have heq := lkLookupParamIdx_getElem_eq hi
      simp [LkLevel.eval, VLevel.eval, List.getElem?_eq_getElem hlt, heq]
  | mvar _ => cases h

theorem lkLevelsToVLevels_wf {lps : List LkName} {us : List LkLevel} {vs : List VLevel}
    (h : lkLevelsToVLevels lps us = some vs) :
    vs.length = us.length ∧ ∀ l ∈ vs, l.WF lps.length := by
  induction us generalizing vs with
  | nil => cases h; exact ⟨rfl, fun _ hm => nomatch hm⟩
  | cons u us ih =>
    simp only [lkLevelsToVLevels] at h
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at h; cases h
    | some u' =>
      cases hus : lkLevelsToVLevels lps us with
      | none => rw [hu, hus] at h; cases h
      | some us' =>
        rw [hu, hus] at h; cases h
        have ⟨hlen, hwf⟩ := ih hus
        refine ⟨by simp [hlen], fun l hl => ?_⟩
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact lkLevelToVLevel_wf hu
        · exact hwf l hl'

theorem lkLevelsToVLevels_no_mvar {lps : List LkName} {us : List LkLevel} {vs : List VLevel}
    (h : lkLevelsToVLevels lps us = some vs) : us.any LkLevel.structHasMVar = false := by
  induction us generalizing vs with
  | nil => rfl
  | cons u us ih =>
    simp only [lkLevelsToVLevels] at h
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at h; cases h
    | some u' =>
      cases hus : lkLevelsToVLevels lps us with
      | none => rw [hu, hus] at h; cases h
      | some us' =>
        rw [hu, hus] at h; cases h
        simp [lkLevelToVLevel_no_mvar hu, ih hus]

theorem lkLevelsToVLevels_no_param_of_nil {us : List LkLevel} {vs : List VLevel}
    (h : lkLevelsToVLevels [] us = some vs) : us.any LkLevel.structHasParam = false := by
  induction us generalizing vs with
  | nil => rfl
  | cons u us ih =>
    simp only [lkLevelsToVLevels] at h
    cases hu : lkLevelToVLevel [] u with
    | none => rw [hu] at h; cases h
    | some u' =>
      cases hus : lkLevelsToVLevels [] us with
      | none => rw [hu, hus] at h; cases h
      | some us' =>
        rw [hu, hus] at h; cases h
        simp [lkLevelToVLevel_no_param_of_nil hu, ih hus]

/-! ## 3. Local Context with `.vlet` Tracking (`VLCtx`) -/

/-- Local declaration entry inside `VLCtx`: either a variable binder (`.vlam`, corresponding to
`cdecl` / `lam` / `forallE`) or a let-binding (`.vlet`, corresponding to `ldecl` / `letE`). -/
inductive VLocalDecl where
  | vlam (ty : VExpr)
  | vlet (ty : VExpr) (val : VExpr)
  deriving DecidableEq, Repr

/-- Translation local context mapping both de Bruijn indices and `fvar` names to `VExpr`s with
exact $\zeta$-reduction for `.vlet` entries. -/
structure VLCtx where
  entries : List (Option LkName × VLocalDecl) := []
  deriving DecidableEq, Repr

/-- Empty translation local context. -/
@[expose] def VLCtx.empty : VLCtx := ⟨[]⟩

/-- Push a variable declaration (optional `fvar` id + translated type) onto `Δ`. -/
@[expose] def VLCtx.pushLam (Δ : VLCtx) (fv? : Option LkName) (ty : VExpr) : VLCtx :=
  ⟨(fv?, .vlam ty) :: Δ.entries⟩

/-- Push a let-declaration (optional `fvar` id + translated type & value) onto `Δ`. -/
@[expose] def VLCtx.pushLet (Δ : VLCtx) (fv? : Option LkName) (ty val : VExpr) : VLCtx :=
  ⟨(fv?, .vlet ty val) :: Δ.entries⟩

/-- Project `VLCtx` entries to the pure Layer 1A de Bruijn context (keeping only `.vlam` types). -/
@[expose] def vLCtxToVCtx : List (Option LkName × VLocalDecl) → List VExpr
  | [] => []
  | (_, .vlam ty) :: rest => ty :: vLCtxToVCtx rest
  | (_, .vlet _ _) :: rest => vLCtxToVCtx rest

/-- Pure Layer 1A de Bruijn context corresponding to `Δ`. -/
@[expose] def VLCtx.toVCtx (Δ : VLCtx) : List VExpr :=
  vLCtxToVCtx Δ.entries

/-- Lookup bound variable `i` in `VLCtx`, lifting across `.vlam` and $\zeta$-unfolding `.vlet`. -/
@[expose] def vLCtxLookupBVar : List (Option LkName × VLocalDecl) → Nat → Option VExpr
  | [], _ => none
  | (_, .vlam _) :: _, 0 => some (.bvar 0)
  | (_, .vlet _ val) :: _, 0 => some val
  | (_, .vlam _) :: rest, i + 1 => (vLCtxLookupBVar rest i).map (fun e => e.liftN 1 0)
  | (_, .vlet _ _) :: rest, i + 1 => vLCtxLookupBVar rest i

/-- Lookup bound variable `i` in `Δ`. -/
@[expose] def VLCtx.lookupBVar (Δ : VLCtx) (i : Nat) : Option VExpr :=
  vLCtxLookupBVar Δ.entries i

/-- Lookup free variable `id` in `VLCtx`, lifting across `.vlam` and $\zeta$-unfolding `.vlet`. -/
@[expose] def vLCtxLookupFVar : List (Option LkName × VLocalDecl) → LkName → Option VExpr
  | [], _ => none
  | (some fv, .vlam _) :: rest, id =>
    if fv == id then some (.bvar 0)
    else (vLCtxLookupFVar rest id).map (fun e => e.liftN 1 0)
  | (none, .vlam _) :: rest, id =>
    (vLCtxLookupFVar rest id).map (fun e => e.liftN 1 0)
  | (some fv, .vlet _ val) :: rest, id =>
    if fv == id then some val
    else vLCtxLookupFVar rest id
  | (none, .vlet _ _) :: rest, id =>
    vLCtxLookupFVar rest id

/-- Lookup free variable `id` in `Δ`. -/
@[expose] def VLCtx.lookupFVar (Δ : VLCtx) (id : LkName) : Option VExpr :=
  vLCtxLookupFVar Δ.entries id

/-- Whether `Δ` contains no named `fvar` entries (satisfied by `.empty` and preserved by
`pushLam none` / `pushLet none`). -/
@[expose] def VLCtx.NoFVars (Δ : VLCtx) : Prop :=
  ∀ entry ∈ Δ.entries, entry.1 = none

/-- Well-formedness of a `VLCtx` in `(env, U)`: every `.vlam` type is a valid sort and every
`.vlet` value has its declared type in the outer `toVCtx`. -/
inductive VLCtx.WF (env : VEnv) (U : Nat) : List (Option LkName × VLocalDecl) → Prop where
  | nil : VLCtx.WF env U []
  | vlam {fv? : Option LkName} {ty : VExpr} {u : VLevel}
      {rest : List (Option LkName × VLocalDecl)} :
      VLCtx.WF env U rest →
      env.HasType U (vLCtxToVCtx rest) ty (.sort u) →
      VLCtx.WF env U ((fv?, .vlam ty) :: rest)
  | vlet {fv? : Option LkName} {ty val : VExpr} {u : VLevel}
      {rest : List (Option LkName × VLocalDecl)} :
      VLCtx.WF env U rest →
      env.HasType U (vLCtxToVCtx rest) ty (.sort u) →
      env.HasType U (vLCtxToVCtx rest) val ty →
      VLCtx.WF env U ((fv?, .vlet ty val) :: rest)

theorem vLCtxLookupBVar_lt {es : List (Option LkName × VLocalDecl)} {i : Nat} {e' : VExpr}
    (h : vLCtxLookupBVar es i = some e') : i < es.length := by
  induction es generalizing i e' with
  | nil => cases h
  | cons entry rest ih =>
    rcases entry with ⟨fv?, d⟩
    cases d with
    | vlam ty =>
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ j =>
        simp only [vLCtxLookupBVar] at h
        cases hm : vLCtxLookupBVar rest j with
        | none => rw [hm] at h; cases h
        | some r => exact Nat.succ_lt_succ (ih hm)
    | vlet ty val =>
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ j =>
        simp only [vLCtxLookupBVar] at h
        exact Nat.succ_lt_succ (ih h)

theorem vLCtxLookupFVar_none_of_noFVars {es : List (Option LkName × VLocalDecl)} {id : LkName}
    (hn : ∀ entry ∈ es, entry.1 = none) : vLCtxLookupFVar es id = none := by
  induction es with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨fv?, d⟩
    have hnone : fv? = none := hn (fv?, d) List.mem_cons_self
    subst hnone
    have hrec := ih (fun x hx => hn x (List.mem_cons_of_mem _ hx))
    cases d <;> simp [vLCtxLookupFVar, hrec]

theorem vLCtxLookupBVar_hasType {env : VEnv} {U : Nat} {es : List (Option LkName × VLocalDecl)}
    {i : Nat} {e' : VExpr}
    (hcl : env.Closed) (hwf : VLCtx.WF env U es) (h : vLCtxLookupBVar es i = some e') :
    ∃ T, env.HasType U (vLCtxToVCtx es) e' T := by
  induction hwf generalizing i e' with
  | nil => cases h
  | @vlam fv? ty u rest _ _ ih =>
    cases i with
    | zero =>
      cases h
      exact ⟨ty.liftN 1 0, VEnv.IsDefEq.bvar .zero⟩
    | succ j =>
      simp only [vLCtxLookupBVar] at h
      cases hm : vLCtxLookupBVar rest j with
      | none => rw [hm] at h; cases h
      | some r =>
        rw [hm] at h; cases h
        obtain ⟨T, hT⟩ := ih hm
        exact ⟨T.liftN 1 0, VEnv.IsDefEq.weaken hcl hT⟩
  | @vlet fv? ty val u rest _ _ hval ih =>
    cases i with
    | zero =>
      cases h
      exact ⟨ty, hval⟩
    | succ j =>
      simp only [vLCtxLookupBVar] at h
      exact ih h

theorem vLCtxLookupFVar_hasType {env : VEnv} {U : Nat} {es : List (Option LkName × VLocalDecl)}
    {id : LkName} {e' : VExpr}
    (hcl : env.Closed) (hwf : VLCtx.WF env U es) (h : vLCtxLookupFVar es id = some e') :
    ∃ T, env.HasType U (vLCtxToVCtx es) e' T := by
  induction hwf generalizing e' with
  | nil => cases h
  | @vlam fv? ty u rest _ _ ih =>
    cases fv? with
    | none =>
      simp only [vLCtxLookupFVar] at h
      cases hm : vLCtxLookupFVar rest id with
      | none => rw [hm] at h; cases h
      | some r =>
        rw [hm] at h; cases h
        obtain ⟨T, hT⟩ := ih hm
        exact ⟨T.liftN 1 0, VEnv.IsDefEq.weaken hcl hT⟩
    | some fv =>
      simp only [vLCtxLookupFVar] at h
      split at h
      · cases h; exact ⟨ty.liftN 1 0, VEnv.IsDefEq.bvar .zero⟩
      · cases hm : vLCtxLookupFVar rest id with
        | none => rw [hm] at h; cases h
        | some r =>
          rw [hm] at h; cases h
          obtain ⟨T, hT⟩ := ih hm
          exact ⟨T.liftN 1 0, VEnv.IsDefEq.weaken hcl hT⟩
  | @vlet fv? ty val u rest _ _ hval ih =>
    cases fv? with
    | none =>
      simp only [vLCtxLookupFVar] at h
      exact ih h
    | some fv =>
      simp only [vLCtxLookupFVar] at h
      split at h
      · cases h; exact ⟨ty, hval⟩
      · exact ih h

/-! ## 4. Literal Desugaring & Derived `Nat.*` Kernel Reduction Spec -/

/-- Pure `Nat` constructor `Nat.zero`. -/
@[expose] def vNatZero : VExpr :=
  .const vNameNatZero []

/-- Pure `Nat` constructor `Nat.succ`. -/
@[expose] def vNatSucc : VExpr :=
  .const vNameNatSucc []

/-- Pure `Bool` constructor (`Bool.true` / `Bool.false`). -/
@[expose] def vBoolCtor (b : Bool) : VExpr :=
  .const (if b then vNameBoolTrue else vNameBoolFalse) []

/-- Desugar a `Nat` literal `n` to `Nat.succ^n Nat.zero`. -/
@[expose] def trNatLit : Nat → VExpr
  | 0 => vNatZero
  | n + 1 => .app vNatSucc (trNatLit n)

/-- Desugar a UTF-8 `String` literal `bs` to `String.ofList [Char.ofNat cp_0, ...]`
(matching `src/kernel/inductive.cpp:string_lit_to_constructor` and `Env/Spec.lean`). -/
@[expose] def trStrLit (bs : List UInt8) : VExpr :=
  let charC := VExpr.const vNameChar []
  let nilC := VExpr.app (.const vNameListNil [.zero]) charC
  let consC := VExpr.app (.const vNameListCons [.zero]) charC
  let ofNatC := VExpr.const vNameCharOfNat []
  let xs := (lkUtf8CodePoints bs).foldr
    (fun cp acc => .app (.app consC (.app ofNatC (trNatLit cp))) acc) nilC
  .app (.const vNameStringOfList []) xs

/-- Desugar any `LkLiteral` (`natVal` or `strVal`) into a 6-constructor `VExpr`. -/
@[expose] def trLit : LkLiteral → VExpr
  | .natVal n => trNatLit n
  | .strVal bs => trStrLit bs

theorem trNatLit_wf (U k n : Nat) : (trNatLit n).WF U k := by
  induction n with
  | zero =>
    refine ⟨fun _ hm => ?_, trivial⟩
    cases hm
  | succ m ih =>
    refine ⟨⟨fun _ hm => ?_, ih.1⟩, ⟨trivial, ih.2⟩⟩
    cases hm

theorem trStrLit_wf (U k : Nat) (bs : List UInt8) : (trStrLit bs).WF U k := by
  unfold trStrLit
  have hnil0 : ∀ l ∈ ([] : List VLevel), l.WF U := fun _ hm => by cases hm
  have hzero : ∀ l ∈ ([VLevel.zero] : List VLevel), l.WF U := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl; trivial
  refine ⟨⟨hnil0, ?_⟩, ⟨trivial, ?_⟩⟩
  · generalize lkUtf8CodePoints bs = cps
    induction cps with
    | nil => exact ⟨hzero, hnil0⟩
    | cons cp rest ih =>
      exact ⟨⟨⟨hzero, hnil0⟩, ⟨hnil0, (trNatLit_wf U k cp).1⟩⟩, ih⟩
  · generalize lkUtf8CodePoints bs = cps
    induction cps with
    | nil => exact ⟨trivial, trivial⟩
    | cons cp rest ih =>
      exact ⟨⟨⟨trivial, trivial⟩, ⟨trivial, (trNatLit_wf U k cp).2⟩⟩, ih⟩

/-- Derived definitional-equality contract for all 15 upstream Lean 4.37 kernel `Nat.*`
operations (`Nat.succ`, `add`, `sub`, `mul`, `div`, `mod`, `gcd`, `pow`, `beq`, `ble`, `land`,
`lor`, `xor`, `shiftLeft`, `shiftRight`) as consequences of `Nat.rec`'s $\iota$-rules. -/
structure NatOpsDefEqSound (env : VEnv) : Prop where
  nat_succ : ∀ a,
    env.IsDefEq 0 [] (.app (.const vNameNatSucc []) (trNatLit a)) (trNatLit (a + 1))
      (.const vNameNat [])
  nat_add : ∀ a b,
    env.IsDefEq 0 [] (VExpr.apps (.const (VName.mkStr2 "Nat" "add") []) [trNatLit a, trNatLit b])
      (trNatLit (a + b)) (.const vNameNat [])
  nat_sub : ∀ a b,
    env.IsDefEq 0 [] (VExpr.apps (.const (VName.mkStr2 "Nat" "sub") []) [trNatLit a, trNatLit b])
      (trNatLit (a - b)) (.const vNameNat [])
  nat_mul : ∀ a b,
    env.IsDefEq 0 [] (VExpr.apps (.const (VName.mkStr2 "Nat" "mul") []) [trNatLit a, trNatLit b])
      (trNatLit (a * b)) (.const vNameNat [])
  nat_div : ∀ a b,
    env.IsDefEq 0 [] (VExpr.apps (.const (VName.mkStr2 "Nat" "div") []) [trNatLit a, trNatLit b])
      (trNatLit (a / b)) (.const vNameNat [])
  nat_mod : ∀ a b,
    env.IsDefEq 0 [] (VExpr.apps (.const (VName.mkStr2 "Nat" "mod") []) [trNatLit a, trNatLit b])
      (trNatLit (a % b)) (.const vNameNat [])
  nat_gcd : ∀ a b,
    env.IsDefEq 0 [] (VExpr.apps (.const (VName.mkStr2 "Nat" "gcd") []) [trNatLit a, trNatLit b])
      (trNatLit (Nat.gcd a b)) (.const vNameNat [])
  nat_pow : ∀ a b,
    env.IsDefEq 0 [] (VExpr.apps (.const (VName.mkStr2 "Nat" "pow") []) [trNatLit a, trNatLit b])
      (trNatLit (a ^ b)) (.const vNameNat [])
  nat_beq : ∀ a b,
    env.IsDefEq 0 [] (VExpr.apps (.const (VName.mkStr2 "Nat" "beq") []) [trNatLit a, trNatLit b])
      (vBoolCtor (a == b)) (.const vNameBool [])
  nat_ble : ∀ a b,
    env.IsDefEq 0 [] (VExpr.apps (.const (VName.mkStr2 "Nat" "ble") []) [trNatLit a, trNatLit b])
      (vBoolCtor (a ≤ b)) (.const vNameBool [])
  nat_land : ∀ a b,
    env.IsDefEq 0 [] (VExpr.apps (.const (VName.mkStr2 "Nat" "land") []) [trNatLit a, trNatLit b])
      (trNatLit (a &&& b)) (.const vNameNat [])
  nat_lor : ∀ a b,
    env.IsDefEq 0 [] (VExpr.apps (.const (VName.mkStr2 "Nat" "lor") []) [trNatLit a, trNatLit b])
      (trNatLit (a ||| b)) (.const vNameNat [])
  nat_xor : ∀ a b,
    env.IsDefEq 0 [] (VExpr.apps (.const (VName.mkStr2 "Nat" "xor") []) [trNatLit a, trNatLit b])
      (trNatLit (a ^^^ b)) (.const vNameNat [])
  nat_shiftLeft : ∀ a b,
    env.IsDefEq 0 []
      (VExpr.apps (.const (VName.mkStr2 "Nat" "shiftLeft") []) [trNatLit a, trNatLit b])
      (trNatLit (a <<< b)) (.const vNameNat [])
  nat_shiftRight : ∀ a b,
    env.IsDefEq 0 []
      (VExpr.apps (.const (VName.mkStr2 "Nat" "shiftRight") []) [trNatLit a, trNatLit b])
      (trNatLit (a >>> b)) (.const vNameNat [])

/-! ## 5. Real `0`-`sorry` Structure Projection Translation (`TrProj`) -/

/-- Parameter-peeling step for `TrProj` matching `src/kernel/type_checker.cpp:261-266`. -/
inductive TrProjPeelParams (env : VEnv) (U : Nat) (Γ : List VExpr) :
    VExpr → List VExpr → VExpr → Prop where
  | nil {r : VExpr} : TrProjPeelParams env U Γ r [] r
  | cons {r dom body p : VExpr} {ps : List VExpr} {rOut : VExpr} {u : VLevel} :
      env.IsDefEq U Γ r (.forallE dom body) (.sort u) →
      env.HasType U Γ p dom →
      TrProjPeelParams env U Γ (body.inst p 0) ps rOut →
      TrProjPeelParams env U Γ r (p :: ps) rOut

/-- Single-field recursor projection witness for field `curIdx` (out of `nfields`) of a
1-constructor inductive `I`:
- `motive` has exact arity `idxs.length + 1` and its application `apps motive (idxs ++ [e'])`
  is definitionally equal to the target field type `projTy` at `Sort s`,
- `minor` has exact field binders `fieldTys` (`fieldTys.length = nfields`, plus any recursive IH
  binders `ihTys`, which must be empty when `isRec = false`) and body
  `.bvar (ihTys.length + (nfields - 1 - curIdx))`, uniquely selecting field `curIdx`,
- `projE = apps (const I.rec recLs) (params ++ [motive, minor] ++ idxs ++ [e']) : projTy`. -/
@[expose] def IsRecProjApp (env : VEnv) (U : Nat) (Γ : List VExpr)
    (I : VName) (ls : List VLevel) (params idxs : List VExpr) (e' : VExpr)
    (isRec : Bool) (nfields curIdx : Nat) (s : VLevel) (projE projTy : VExpr) : Prop :=
  ∃ (rci : VConstant) (recLs : List VLevel) (motive minor : VExpr)
    (motiveDom : List VExpr) (motiveBody : VExpr) (fieldTys ihTys : List VExpr),
    env.constants I.mkRec = some rci ∧
    (recLs = s :: ls ∨ recLs = ls) ∧
    recLs.length = rci.uvars ∧
    (∀ l ∈ recLs, l.WF U) ∧
    motiveDom.length = idxs.length + 1 ∧
    motive = VExpr.lams motiveDom motiveBody ∧
    env.IsDefEq U Γ (VExpr.apps motive (idxs ++ [e'])) projTy (.sort s) ∧
    curIdx < nfields ∧
    fieldTys.length = nfields ∧
    (isRec = false → ihTys = []) ∧
    minor = VExpr.lams (fieldTys ++ ihTys) (.bvar (ihTys.length + (nfields - 1 - curIdx))) ∧
    projE = VExpr.apps (.const I.mkRec recLs) (params ++ [motive, minor] ++ idxs ++ [e']) ∧
    env.HasType U Γ projE projTy

/-- Field-walking judgment for `TrProj` matching `src/kernel/type_checker.cpp:267-284`,
tracking current field index `curIdx` alongside remaining steps `rem`, enforcing the exact
`is_prop` Prop-elimination guard on both dependent intermediate fields and the target field. -/
inductive TrProjFields (env : VEnv) (U : Nat) (Γ : List VExpr)
    (I : VName) (ls : List VLevel) (params idxs : List VExpr) (e' : VExpr)
    (isRec : Bool) (nfields : Nat) (isPropType : Prop) :
    VExpr → Nat → Nat → VExpr → VExpr → Prop where
  | done {r dom body projE : VExpr} {curIdx : Nat} {u s : VLevel} :
      env.IsDefEq U Γ r (.forallE dom body) (.sort u) →
      env.HasType U Γ dom (.sort s) →
      (isPropType → env.HasType U Γ dom (.sort .zero)) →
      IsRecProjApp env U Γ I ls params idxs e' isRec nfields curIdx s projE dom →
      TrProjFields env U Γ I ls params idxs e' isRec nfields isPropType r curIdx 0 projE dom
  | stepNonDep {r dom body : VExpr} {curIdx rem : Nat} {projE projTy : VExpr} {u : VLevel} :
      env.IsDefEq U Γ r (.forallE dom body) (.sort u) →
      body.hasBVar 0 = false →
      TrProjFields env U Γ I ls params idxs e' isRec nfields isPropType
        (body.inst (.sort .zero) 0) (curIdx + 1) rem projE projTy →
      TrProjFields env U Γ I ls params idxs e' isRec nfields isPropType
        r curIdx (rem + 1) projE projTy
  | stepDep {r dom body projCur : VExpr} {curIdx rem : Nat} {projE projTy : VExpr}
      {u s : VLevel} :
      env.IsDefEq U Γ r (.forallE dom body) (.sort u) →
      body.hasBVar 0 = true →
      env.HasType U Γ dom (.sort s) →
      (isPropType → env.HasType U Γ dom (.sort .zero)) →
      IsRecProjApp env U Γ I ls params idxs e' isRec nfields curIdx s projCur dom →
      TrProjFields env U Γ I ls params idxs e' isRec nfields isPropType
        (body.inst projCur 0) (curIdx + 1) rem projE projTy →
      TrProjFields env U Γ I ls params idxs e' isRec nfields isPropType
        r curIdx (rem + 1) projE projTy

/-- Real `0`-`sorry` projection translation `TrProj` matching `src/kernel/type_checker.cpp:240-285`:
- validates that `sname` is a 1-constructor inductive in `lkenv`,
- checks `eTy ≡ I.{ls} params idxs` with `params.length = numParams` and `idxs.length = numIndices`,
- peels parameters from the constructor type,
- walks fields `0 .. idx` enforcing the exact `is_prop` guard (`uTy.IsZero` captures semantic
  `normalizes_to_zero`, including `imax 1 0`!) and pinning the recursor `motive` & `minor` to the
  exact field index `curIdx`,
- produces the recursor-based projection `projE : projTy`. -/
@[expose] def TrProj (env : VEnv) (lkenv : LkEnv) (U : Nat) (Γ : List VExpr)
    (sname : LkName) (idx : Nat) (e' eTy projE projTy : VExpr) : Prop :=
  ∃ (iv : LkInductiveVal) (ctorNm : LkName) (cv : LkConstructorVal) (cci : VConstant)
    (ls : List VLevel) (params idxs : List VExpr) (uTy : VLevel) (rFields : VExpr),
    lkenv.find? sname = some (.inductInfo iv) ∧
    iv.ctors = [ctorNm] ∧
    lkenv.find? ctorNm = some (.ctorInfo cv) ∧
    cv.induct = sname ∧
    cv.numParams = iv.numParams ∧
    idx < cv.numFields ∧
    env.constants (lkNameToVName ctorNm) = some cci ∧
    ls.length = cci.uvars ∧
    (∀ l ∈ ls, l.WF U) ∧
    params.length = iv.numParams ∧
    idxs.length = iv.numIndices ∧
    env.IsDefEq U Γ eTy (VExpr.apps (.const (lkNameToVName sname) ls) (params ++ idxs))
      (.sort uTy) ∧
    TrProjPeelParams env U Γ (cci.type.instL ls) params rFields ∧
    TrProjFields env U Γ (lkNameToVName sname) ls params idxs e'
      iv.isRec cv.numFields uTy.IsZero rFields 0 idx projE projTy

/-! ## 6. 12-to-6 Kernel Expression Translation (`TrExprS`, `TrExpr`, `TrTyping`) -/

/-- Structural translation relation `TrExprS env lkenv lps Δ e e'` mapping all 12 `LkExpr`
constructors into 6-constructor `VExpr`:
- rejects `.mvar` (no constructor!),
- resolves `.bvar` and `.fvar` via `VLCtx` (achieving exact $\zeta$-reduction on `.vlet`),
- erases `.mdata`,
- translates `.letE` via `VLCtx.pushLet` (checking `ty'` and `val'`),
- desugars `.lit` via `trLit`,
- translates `.proj` via `TrProj` with the exact `is_prop` guard. -/
inductive TrExprS (env : VEnv) (lkenv : LkEnv) (lps : List LkName) :
    VLCtx → LkExpr → VExpr → Prop where
  | bvar {Δ : VLCtx} {i : Nat} {e' : VExpr} :
      Δ.lookupBVar i = some e' →
      TrExprS env lkenv lps Δ (.bvar i) e'
  | fvar {Δ : VLCtx} {id : LkName} {e' : VExpr} :
      Δ.lookupFVar id = some e' →
      TrExprS env lkenv lps Δ (.fvar id) e'
  | sort {Δ : VLCtx} {u : LkLevel} {u' : VLevel} :
      lkLevelToVLevel lps u = some u' →
      TrExprS env lkenv lps Δ (.sort u) (.sort u')
  | const {Δ : VLCtx} {nm : LkName} {us : List LkLevel} {us' : List VLevel} :
      lkLevelsToVLevels lps us = some us' →
      TrExprS env lkenv lps Δ (.const nm us) (.const (lkNameToVName nm) us')
  | app {Δ : VLCtx} {f a : LkExpr} {f' a' : VExpr} :
      TrExprS env lkenv lps Δ f f' →
      TrExprS env lkenv lps Δ a a' →
      TrExprS env lkenv lps Δ (.app f a) (.app f' a')
  | lam {Δ : VLCtx} {nm : LkName} {ty body : LkExpr} {bi : LkBinderInfo} {ty' body' : VExpr} :
      TrExprS env lkenv lps Δ ty ty' →
      TrExprS env lkenv lps (Δ.pushLam none ty') body body' →
      TrExprS env lkenv lps Δ (.lam nm ty body bi) (.lam ty' body')
  | forallE {Δ : VLCtx} {nm : LkName} {ty body : LkExpr} {bi : LkBinderInfo}
      {ty' body' : VExpr} :
      TrExprS env lkenv lps Δ ty ty' →
      TrExprS env lkenv lps (Δ.pushLam none ty') body body' →
      TrExprS env lkenv lps Δ (.forallE nm ty body bi) (.forallE ty' body')
  | letE {Δ : VLCtx} {nm : LkName} {ty val body : LkExpr} {nd : Bool}
      {ty' val' body' : VExpr} {u : VLevel} :
      TrExprS env lkenv lps Δ ty ty' →
      TrExprS env lkenv lps Δ val val' →
      env.HasType lps.length Δ.toVCtx ty' (.sort u) →
      env.HasType lps.length Δ.toVCtx val' ty' →
      TrExprS env lkenv lps (Δ.pushLet none ty' val') body body' →
      TrExprS env lkenv lps Δ (.letE nm ty val body nd) body'
  | lit {Δ : VLCtx} {l : LkLiteral} :
      TrExprS env lkenv lps Δ (.lit l) (trLit l)
  | mdata {Δ : VLCtx} {md : LkMData} {e : LkExpr} {e' : VExpr} :
      TrExprS env lkenv lps Δ e e' →
      TrExprS env lkenv lps Δ (.mdata md e) e'
  | proj {Δ : VLCtx} {sname : LkName} {idx : Nat} {e : LkExpr}
      {e' eTy projE projTy : VExpr} :
      TrExprS env lkenv lps Δ e e' →
      env.HasType lps.length Δ.toVCtx e' eTy →
      TrProj env lkenv lps.length Δ.toVCtx sname idx e' eTy projE projTy →
      TrExprS env lkenv lps Δ (.proj sname idx e) projE

/-- Semantic translation `TrExpr`: `e` structurally translates to `e0` which is definitionally
equal to `e'` at some type `A` in `env`. -/
@[expose] def TrExpr (env : VEnv) (lkenv : LkEnv) (lps : List LkName)
    (Δ : VLCtx) (e : LkExpr) (e' : VExpr) : Prop :=
  ∃ e0 A, TrExprS env lkenv lps Δ e e0 ∧ env.IsDefEq lps.length Δ.toVCtx e0 e' A

/-- Kernel expression typing judgment via Layer 1B translation into `VEnv.HasType`. -/
@[expose] def TrTyping (env : VEnv) (lkenv : LkEnv) (lps : List LkName)
    (Δ : VLCtx) (e ty : LkExpr) : Prop :=
  ∃ e' ty',
    TrExprS env lkenv lps Δ e e' ∧
    TrExprS env lkenv lps Δ ty ty' ∧
    env.HasType lps.length Δ.toVCtx e' ty'

/-! ## 7. Structural Properties & Groundness Bridge Lemma -/

theorem TrExprS.no_mvar {env : VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {id : LkName} {e' : VExpr} :
    ¬ TrExprS env lkenv lps Δ (.mvar id) e' := by
  intro h; cases h

theorem TrExpr.of_trExprS {env : VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {e : LkExpr} {e' A : VExpr}
    (htr : TrExprS env lkenv lps Δ e e')
    (hty : env.HasType lps.length Δ.toVCtx e' A) :
    TrExpr env lkenv lps Δ e e' :=
  ⟨e', A, htr, hty⟩

theorem TrProjPeelParams.mono_env {env env' : VEnv} {U : Nat} {Γ : List VExpr}
    {r rOut : VExpr} {ps : List VExpr}
    (hle : env.LE env') (h : TrProjPeelParams env U Γ r ps rOut) :
    TrProjPeelParams env' U Γ r ps rOut := by
  induction h with
  | nil => exact .nil
  | cons hdeq hp _ ih => exact .cons (hdeq.mono_env hle) (hp.mono_env hle) ih

theorem TrProjFields.mono_env {env env' : VEnv} {U : Nat} {Γ : List VExpr}
    {I : VName} {ls : List VLevel} {params idxs : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields : Nat} {P1 P2 : Prop} {r : VExpr} {curIdx rem : Nat}
    {projE projTy : VExpr}
    (hle : env.LE env') (hP : P2 → P1)
    (h : TrProjFields env U Γ I ls params idxs e' isRec nfields P1 r curIdx rem projE projTy) :
    TrProjFields env' U Γ I ls params idxs e' isRec nfields P2 r curIdx rem projE projTy := by
  induction h with
  | done hdeq hdom hguard hrec =>
    obtain ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
      hrc, hls, hlen, hwf, hmd, hmeq, hmdef, hlt, hft, hih, hmin, heq, hty⟩ := hrec
    exact .done (hdeq.mono_env hle) (hdom.mono_env hle)
      (fun hp => (hguard (hP hp)).mono_env hle)
      ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
        hle.1 _ _ hrc, hls, hlen, hwf, hmd, hmeq, hmdef.mono_env hle,
        hlt, hft, hih, hmin, heq, hty.mono_env hle⟩
  | stepNonDep hdeq hnb _ ih => exact .stepNonDep (hdeq.mono_env hle) hnb ih
  | stepDep hdeq hb hdom hguard hrec _ ih =>
    obtain ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
      hrc, hls, hlen, hwf, hmd, hmeq, hmdef, hlt, hft, hih, hmin, heq, hty⟩ := hrec
    exact .stepDep (hdeq.mono_env hle) hb (hdom.mono_env hle)
      (fun hp => (hguard (hP hp)).mono_env hle)
      ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
        hle.1 _ _ hrc, hls, hlen, hwf, hmd, hmeq, hmdef.mono_env hle,
        hlt, hft, hih, hmin, heq, hty.mono_env hle⟩ ih

theorem TrExprS.bvar_and_flags {env : VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (htr : TrExprS env lkenv lps Δ e e') :
    e.structLooseBVarRange ≤ Δ.entries.length ∧
    e.structHasExprMVar = false ∧
    e.structHasLevelMVar = false ∧
    (Δ.NoFVars → e.structHasFVar = false) ∧
    (lps = [] → e.structHasLevelParam = false) := by
  induction htr with
  | @bvar Δ0 i _ hlu =>
    have hlt := vLCtxLookupBVar_lt hlu
    exact ⟨hlt, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | @fvar Δ0 id _ hlu =>
    refine ⟨Nat.zero_le _, rfl, rfl, fun hnf => ?_, fun _ => rfl⟩
    have hnone := vLCtxLookupFVar_none_of_noFVars (id := id) hnf
    rw [VLCtx.lookupFVar] at hlu
    rw [hnone] at hlu
    cases hlu
  | @sort _ u _ hl =>
    exact ⟨Nat.zero_le _, rfl, lkLevelToVLevel_no_mvar hl, fun _ => rfl,
      fun hnil => lkLevelToVLevel_no_param_of_nil (hnil ▸ hl)⟩
  | @const _ _ us _ hls =>
    exact ⟨Nat.zero_le _, rfl, lkLevelsToVLevels_no_mvar hls, fun _ => rfl,
      fun hnil => lkLevelsToVLevels_no_param_of_nil (hnil ▸ hls)⟩
  | app _ _ ihf iha =>
    refine ⟨Nat.max_le.mpr ⟨ihf.1, iha.1⟩, ?_, ?_, fun hnf => ?_, fun hnil => ?_⟩
    · simp [LkExpr.structHasExprMVar, ihf.2.1, iha.2.1]
    · simp [LkExpr.structHasLevelMVar, ihf.2.2.1, iha.2.2.1]
    · simp [LkExpr.structHasFVar, ihf.2.2.2.1 hnf, iha.2.2.2.1 hnf]
    · simp [LkExpr.structHasLevelParam, ihf.2.2.2.2 hnil, iha.2.2.2.2 hnil]
  | @lam Δ0 _ _ _ _ ty' _ _ _ iht ihb =>
    have hnfExt : Δ0.NoFVars → (Δ0.pushLam none ty').NoFVars := by
      intro hnf entry hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · rfl
      · exact hnf entry hm'
    refine ⟨Nat.max_le.mpr ⟨iht.1, Nat.sub_le_of_le_add ihb.1⟩, ?_, ?_,
      fun hnf => ?_, fun hnil => ?_⟩
    · simp [LkExpr.structHasExprMVar, iht.2.1, ihb.2.1]
    · simp [LkExpr.structHasLevelMVar, iht.2.2.1, ihb.2.2.1]
    · simp [LkExpr.structHasFVar, iht.2.2.2.1 hnf, ihb.2.2.2.1 (hnfExt hnf)]
    · simp [LkExpr.structHasLevelParam, iht.2.2.2.2 hnil, ihb.2.2.2.2 hnil]
  | @forallE Δ0 _ _ _ _ ty' _ _ _ iht ihb =>
    have hnfExt : Δ0.NoFVars → (Δ0.pushLam none ty').NoFVars := by
      intro hnf entry hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · rfl
      · exact hnf entry hm'
    refine ⟨Nat.max_le.mpr ⟨iht.1, Nat.sub_le_of_le_add ihb.1⟩, ?_, ?_,
      fun hnf => ?_, fun hnil => ?_⟩
    · simp [LkExpr.structHasExprMVar, iht.2.1, ihb.2.1]
    · simp [LkExpr.structHasLevelMVar, iht.2.2.1, ihb.2.2.1]
    · simp [LkExpr.structHasFVar, iht.2.2.2.1 hnf, ihb.2.2.2.1 (hnfExt hnf)]
    · simp [LkExpr.structHasLevelParam, iht.2.2.2.2 hnil, ihb.2.2.2.2 hnil]
  | @letE Δ0 _ _ _ _ _ ty' val' _ _ _ _ _ _ _ iht ihv ihb =>
    have hnfExt : Δ0.NoFVars → (Δ0.pushLet none ty' val').NoFVars := by
      intro hnf entry hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · rfl
      · exact hnf entry hm'
    refine ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨iht.1, ihv.1⟩, Nat.sub_le_of_le_add ihb.1⟩,
      ?_, ?_, fun hnf => ?_, fun hnil => ?_⟩
    · simp [LkExpr.structHasExprMVar, iht.2.1, ihv.2.1, ihb.2.1]
    · simp [LkExpr.structHasLevelMVar, iht.2.2.1, ihv.2.2.1, ihb.2.2.1]
    · simp [LkExpr.structHasFVar, iht.2.2.2.1 hnf, ihv.2.2.2.1 hnf, ihb.2.2.2.1 (hnfExt hnf)]
    · simp [LkExpr.structHasLevelParam, iht.2.2.2.2 hnil, ihv.2.2.2.2 hnil, ihb.2.2.2.2 hnil]
  | lit => exact ⟨Nat.zero_le _, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | mdata _ ih => exact ih
  | proj _ _ _ ih => exact ih

/-- Groundness bridge theorem: any `LkExpr` structurally translated in the empty `VLCtx` with
no universe parameters (`lps = []`) is guaranteed to satisfy `Env.Spec.lkExprIsGround e = true`. -/
theorem TrExprS.isGround_of_empty {env : VEnv} {lkenv : LkEnv} {e : LkExpr} {e' : VExpr}
    (htr : TrExprS env lkenv [] .empty e e') :
    lkExprIsGround e = true := by
  have ⟨hbvr, hem, hlm, hfv, hlp⟩ := htr.bvar_and_flags
  have hnf : VLCtx.empty.NoFVars := fun _ hm => nomatch hm
  have hb0 : e.structLooseBVarRange = 0 := Nat.eq_zero_of_le_zero hbvr
  simp [lkExprIsGround, hfv hnf, hem, hlm, hlp rfl, hb0]

end

end LeanQbe.T.Examples.LeanKernel.Spec
