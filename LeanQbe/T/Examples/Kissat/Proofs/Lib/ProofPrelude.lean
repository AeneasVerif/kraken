/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.Std.Index64
public import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.FrameCalcExt.ListSimp
public import LeanQbe.T.Logic.C0Grind
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
meta import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetSimpAttr

/-!
# Kissat FrameCalc V2 Proof Prelude (`Proofs.Lib.ProofPrelude`)

Single import for new/ported Kissat V2 and Vibesat proof files, activating `FrameCalc`, `Std.C0`,
`C0Stepper`, `FrameCalcExt.{SubExpr, LoopTactic, ListSimp}`, `C0Grind` (`c0_grind`,
`c0_bv_bit_grind`, `c0_bv_pack`), `Common.BitVec`, `ArrSetAuto`, `wnf_omega`, `fc_fields`, and
1-line `ArrSet` dischargers `arr_congr` and `arr_lens_sub`.

Recommended file header for new Kissat proof files:
```lean
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Common
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true
-- Keep framecalc.addr.boundedFirst = false (per docs/framecalc_guide.md §1.8)
```
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-! ## 1. `ArrLensOk` & `ArrSet` Combinators -/

public theorem arrLensOk_subset {h : FullHdr} {as bs : List ArrayFieldTag} {vs : ArrVals}
    (hsub : as ⊆ bs) (hlen : ArrLensOk h bs vs) : ArrLensOk h as vs :=
  fun a ha => hlen a (hsub ha)

public theorem arrLensOk_subset_congr_hdr {h h' : FullHdr} {as bs : List ArrayFieldTag}
    {vs : ArrVals} (hc : h.CfgEq h') (hsub : as ⊆ bs) (hlen : ArrLensOk h bs vs) :
    ArrLensOk h' as vs :=
  fun a ha => (hlen a (hsub ha)).trans (expectedArrLen_congr_hdr hc a).symm

public theorem arrLensOk_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hlen : ArrLensOk h as vs) (t : ArrayFieldTag) (xs : List (Val t.elemTy))
    (hx : xs.length = expectedArrLen h t) : ArrLensOk h as (vs.set t xs) := by
  intro a ha
  by_cases hta : a = t
  · subst hta; simpa [ArrVals.get_set_self] using hx
  · rw [ArrVals.get_set_ne vs hta xs]; exact hlen a ha

public theorem arrLensOk_ofFn_merge {h h' : FullHdr} {sub as : List ArrayFieldTag}
    {vs vs' : ArrVals} (hcfg : h.CfgEq h')
    (hlen_as : ArrLensOk h as vs) (hlen_sub : ArrLensOk h' sub vs') :
    ArrLensOk h' as (ArrVals.ofFn fun a => if a ∈ sub then vs' a else vs a) := by
  intro a ha
  rw [ArrVals.get_ofFn]
  by_cases hmem : a ∈ sub
  · simp only [hmem, ↓reduceIte]; exact hlen_sub a hmem
  · simp only [hmem, ↓reduceIte]; exact (hlen_as a ha).trans (expectedArrLen_congr_hdr hcfg a).symm

public theorem arrSet_congr_hdr_vals {h h' : FullHdr} {as : List ArrayFieldTag}
    {vs vs' : ArrVals} (hc : h.CfgEq h') (heq : ∀ a ∈ as, vs' a = vs a) :
    ArrSet h' as vs' = ArrSet h as vs := by
  rw [ArrSet.congr_hdr hc.symm, ArrSet.congr_vals heq]

public theorem arrVals_get_set_ne_of_not_mem {vs : ArrVals} {sub : List ArrayFieldTag}
    {a b : ArrayFieldTag} (ha : a ∉ sub) (hb : b ∈ sub) (xs : List (Val b.elemTy)) :
    (vs.set b xs) a = vs a :=
  ArrVals.get_set_ne vs (fun heq => ha (by subst heq; exact hb)) xs

public theorem arrVals_get_set_ne_of_not_mem_get {vs : ArrVals} {sub : List ArrayFieldTag}
    {a b : ArrayFieldTag} (ha : a ∉ sub) (hb : b ∈ sub) (xs : List (Val b.elemTy)) :
    (vs.set b xs).get a = vs.get a :=
  ArrVals.get_set_ne_get vs (fun heq => ha (by subst heq; exact hb)) xs

public theorem arrVals_forall_mem_eq_of_list {as bs : List ArrayFieldTag}
    {vs₁ vs₂ : ArrVals} (heq : as = bs) (h : ∀ a ∈ bs, vs₁ a = vs₂ a) :
    ∀ a ∈ as, vs₁ a = vs₂ a :=
  heq ▸ h

public theorem arrLensOk_eq_of_list {h : FullHdr} {as bs : List ArrayFieldTag}
    {vs : ArrVals} (heq : as = bs) (hl : ∀ a ∈ bs, (vs a).length = expectedArrLen h a) :
    ArrLensOk h as vs :=
  heq ▸ hl

/-! ## 2. `arr_congr` & `arr_lens_sub` Tactics -/

public meta section

open Lean Elab Meta Tactic

private partial def evalTagLitList? (e : Lean.Expr) (fuel : Nat := 64) :
    MetaM (Option Lean.Expr) := do
  if fuel == 0 then return none
  let cur ← whnf e
  let tagTy := mkConst ``ArrayFieldTag
  if cur.isAppOfArity ``List.nil 1 then
    return some (mkApp (mkConst ``List.nil [.zero]) tagTy)
  if cur.isAppOfArity ``List.cons 3 then
    let hd ← whnf (cur.getArg! 1)
    let some _ := hd.constName? | return none
    let some tl ← evalTagLitList? (cur.getArg! 2) (fuel - 1) | return none
    return some (mkApp3 (mkConst ``List.cons [.zero]) tagTy hd tl)
  return none

private def unrollForallMem (m : MVarId) (thm : Name) : TermElabM (List MVarId) := m.withContext do
  let ty ← instantiateMVars (← m.getType)
  let .forallE _ _ (.forallE _ memP _ _) _ := ty
    | throwError "expected `∀ a ∈ as, ...`, got{indentExpr ty}"
  unless memP.isAppOfArity ``Membership.mem 5 do
    throwError "expected membership premise, got{indentExpr memP}"
  let asE := memP.getArg! 3
  let some litE ← evalTagLitList? asE | throwError "could not evaluate tag list `{asE}`"
  let mut cur := m
  if asE != litE then
    let heq ← mkDecideProof (← mkEq asE litE)
    let heqStx ← Term.exprToSyntax heq
    let tac ← `(tactic| refine $(mkIdent (`_root_ ++ thm)) $heqStx ?_)
    let gs ← Tactic.run cur (evalTactic tac)
    let some g0 := gs.head? | return []
    cur := g0
  let mut out : Array MVarId := #[]
  let mut todo := cur
  for _ in [:64] do
    let t ← todo.withContext do instantiateMVars (← todo.getType)
    let .forallE _ _ (.forallE _ mp _ _) _ := t | break
    let xs := (mp.getArg! 3).consumeMData
    if xs.isAppOfArity ``List.nil 1 then
      let gs ← Tactic.run todo (evalTactic (← `(tactic| exact fun _ h => by cases h)))
      if gs.isEmpty then return out.toList
      return out.toList ++ gs
    if xs.isAppOfArity ``List.cons 3 then
      let [gHd, gTl] ← Tactic.run todo
          (evalTactic (← `(tactic| rw [List.forall_mem_cons]; constructor)))
        | return out.toList ++ [todo]
      out := out.push gHd
      todo := gTl
    else
      break
  return out.toList ++ [todo]

/-- Discharge `∀ a ∈ sub, vs₁ a = vs₂ a`, `∀ a ∉ sub, vs₁ a = vs₂ a`, or `ArrSet` congruence in
one line without 41-branch `cases a` explosion. -/
syntax (name := tacArrCongr) "arr_congr" : tactic

/-- Discharge `ArrLensOk h' sub vs'` from an `ArrLensOk` hypothesis in context and `decide`
subset inclusion. -/
syntax (name := tacArrLensSub) "arr_lens_sub" : tactic

@[tactic tacArrCongr] def evalArrCongr : Tactic := fun _ => do
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  if ty.isEq then
    let lhs := (ty.getArg! 1).consumeMData
    let rhs := (ty.getArg! 2).consumeMData
    if lhs.isAppOfArity ``ArrSet 3 && rhs.isAppOfArity ``ArrSet 3 then
      evalTactic (← `(tactic|
        first
        | exact rfl
        | (refine arrSet_congr_hdr_vals (by assumption) ?_; arr_congr)
        | (refine ArrSet.congr_vals ?_; arr_congr)))
      return
  let s ← saveState
  try
    evalTactic (← `(tactic| exact fun _ _ => rfl))
    return
  catch _ => restoreState s
  let s2 ← saveState
  try
    evalTactic (← `(tactic|
      (intro a ha;
       try simp (discharger := first | exact ha | decide) only [
         ArrVals.coe_eq_get, ArrVals.get_ofFn_get, arrVals_get_set_ne_of_not_mem_get];
       first
       | (simp only [ha, ↓reduceIte]; rfl)
       | rfl)))
    return
  catch _ => restoreState s2
  let s3 ← saveState
  try
    let gs ← unrollForallMem g ``arrVals_forall_mem_eq_of_list
    for sg in gs do
      setGoals [sg]
      evalTactic (← `(tactic|
        (simp (discharger := first | decide | assumption) only [
           arrset_simp, ArrVals.get_set_self_get, ArrVals.get_set_ne_get,
           ArrVals.get_ofFn_get] at *;
         first | rfl | assumption | decide | omega)))
    setGoals []
    return
  catch _ =>
    restoreState s3
  evalTactic (← `(tactic|
    (intro a ha;
     try simp (discharger := first | exact ha | decide) only [
       ArrVals.coe_eq_get, ArrVals.get_ofFn_get, arrVals_get_set_ne_of_not_mem_get];
     cases a <;> first | exact absurd ha (by decide) | rfl)))

@[tactic tacArrLensSub] def evalArrLensSub : Tactic := fun _ => do
  evalTactic (← `(tactic|
    first
    | exact arrLensOk_subset (by decide) (by assumption)
    | exact arrLensOk_subset_congr_hdr (by assumption) (by decide) (by assumption))) <|> do
  let g ← getMainGoal
  let gUnf ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if ty.isAppOfArity ``ArrLensOk 3 then
      let some u ← withDefault (unfoldDefinition? ty) | pure g
      g.replaceTargetDefEq u
    else pure g
  let lenHyps ← gUnf.withContext do
    let mut hs : Array Lean.Expr := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if (← instantiateMVars d.type).isAppOfArity ``ArrLensOk 3 then
        hs := hs.push d.toExpr
    pure hs
  let cfgHyps ← gUnf.withContext do
    let mut hs : Array Lean.Expr := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if (← instantiateMVars d.type).isAppOfArity ``FullHdr.CfgEq 2 then
        hs := hs.push d.toExpr
    pure hs
  let gs ← unrollForallMem gUnf ``arrLensOk_eq_of_list
  for sg in gs do
    setGoals [sg]
    evalTactic (← `(tactic|
      (try simp (discharger := first | decide | assumption) only [
         ArrVals.get_set_self, ArrVals.get_set_ne, ArrVals.get_ofFn] at *;
       repeat (first
         | erw [ArrVals.get_set_self]
         | erw [ArrVals.get_set_ne _ (by first | decide | assumption)]
         | erw [ArrVals.get_ofFn]))))
    if (← getUnsolvedGoals).isEmpty then continue
    let mut solved := false
    let tryDirect : TacticM Bool := do
      let s ← saveState
      try
        evalTactic (← `(tactic| first | rfl | assumption))
        if (← getUnsolvedGoals).isEmpty then return true
      catch _ => pure ()
      restoreState s
      for lh in lenHyps do
        let s1 ← saveState
        try
          let lhStx ← Term.exprToSyntax lh
          evalTactic (← `(tactic| exact $lhStx _ (by decide)))
          if (← getUnsolvedGoals).isEmpty then return true
        catch _ => pure ()
        restoreState s1
      return false
    if ← tryDirect then
      solved := true
    else
      for ch in cfgHyps do
        let s2 ← saveState
        try
          let chStx ← Term.exprToSyntax ch
          evalTactic (← `(tactic| rw [expectedArrLen_congr_hdr $chStx]))
          if ← tryDirect then
            solved := true
            break
        catch _ => pure ()
        restoreState s2
        let s3 ← saveState
        try
          let chStx ← Term.exprToSyntax ch
          evalTactic (← `(tactic| rw [← expectedArrLen_congr_hdr $chStx]))
          if ← tryDirect then
            solved := true
            break
        catch _ => pure ()
        restoreState s3
    unless solved do
      evalTactic (← `(tactic|
        (try simp only [arrset_simp] at *;
         first | rfl | assumption | omega)))
  setGoals []

private def closeArrPureGoal? (prop : Lean.Expr) :
    FC.GrindContextM (Option Lean.Expr) := do
  let prop ← FC.withCtx (instantiateMVars prop)
  if prop.hasExprMVar then return none
  let kind? ← FC.withCtx do
    let p ← whnfR prop
    if p.isAppOfArity ``ArrLensOk 3 then return some true
    if let some (ty, lhs, _) := p.eq? then
      if ty.consumeMData.isConstOf ``ArrVals || lhs.consumeMData.isAppOfArity ``ArrSet 3 then
        return some false
    match p with
    | .forallE _ d _ _ =>
      if d.consumeMData.isConstOf ``ArrayFieldTag then return some false
    | _ => pure ()
    return none
  let some isLens := kind? | return none
  FC.withCtx do
    try
      let m ← mkFreshExprMVar prop
      let gs ← Term.TermElabM.run' <| Tactic.run m.mvarId! do
        if isLens then evalArrLensSub .missing else evalArrCongr .missing
      if gs.isEmpty then
        let pf ← instantiateMVars m
        unless pf.hasExprMVar do return some pf
      return none
    catch _ =>
      return none

initialize
  FC.registerFcallPureCloser closeArrPureGoal?

end

/-- Run `arr_congr` inside a `sym =>` session. -/
macro "arr_congr" : grind => `(grind| tactic => arr_congr)

/-- Run `arr_lens_sub` inside a `sym =>` session. -/
macro "arr_lens_sub" : grind => `(grind| tactic => arr_lens_sub)

end LeanQbe.T.Examples.Kissat.Proofs.Lib

/- Re-export `C0Grind` + `Common.BitVec` `[scoped grind]` pack under `LeanQbe.T.FC` so any module
importing `ProofPrelude` with `open scoped LeanQbe.T.FC` activates them automatically. -/
namespace LeanQbe.T.FC

attribute [scoped grind =]
  Nat.and_two_pow_sub_one_eq_mod
  LeanQbe.T.bv_toNat_and_two_pow_sub_one
  BitVec.toNat_ofNat BitVec.toNat_setWidth BitVec.truncate_eq_setWidth BitVec.setWidth_setWidth
  LeanQbe.T.Examples.Kissat.Proofs.Common.nat_xor1_div2
  LeanQbe.T.Examples.Kissat.Proofs.Common.nat_xor1_xor1
  LeanQbe.T.Examples.Kissat.Proofs.Common.nat_two_mul_xor_one
  LeanQbe.T.Examples.Kissat.Proofs.Common.nat_two_mul_add_one_xor_one
  LeanQbe.T.Examples.Kissat.Proofs.Common.idx_mul4_div4
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_setWidth64_toNat
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_xor1_toNat
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_xor1_div2
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_lshr1_toNat
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_shr1_toNat
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv64_shr1_toNat
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv8_sext32_eq0_iff_all
  LeanQbe.T.Examples.Kissat.Ref.litVar_litNeg
  LeanQbe.T.Examples.Kissat.Ref.litSign_litNeg
  LeanQbe.T.Examples.Kissat.Ref.litPol_litNeg
  LeanQbe.T.Examples.Kissat.Ref.litNeg_litNeg
  LeanQbe.T.Examples.Kissat.Proofs.Dense.arenaClauseLits_length
  LeanQbe.T.Examples.Kissat.Proofs.Dense.arenaClauseLits_getElem

attribute [scoped grind hom]
  LeanQbe.T.Examples.Kissat.Proofs.Dense.arenaClauseLits_length_eq

attribute [scoped grind .]
  LeanQbe.T.Examples.Kissat.Ref.litNeg_ne_self
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_and_lit_lt
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_and_cnt_lt
  LeanQbe.T.Examples.Kissat.Proofs.Common.bv32_and_perm_lt

end LeanQbe.T.FC
