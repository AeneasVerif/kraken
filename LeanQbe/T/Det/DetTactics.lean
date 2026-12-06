/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FlatInterp
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.BitVec
public import LeanQbe.T.Logic.FrameCalc.FcFields
public meta import Lean

/-!
# Proof Automation Kit for `LeanQbe.T.Det` & Relocation/FastInterp Proofs (`DetTactics`)

Provides reusable tactics, `@[scoped grind ...]` packs (`LeanQbe.T.DetGrind`), and shared
`BitVec` / `Mem 64` / `UInt64` lemmas for operational determinism (`FlatInterpDet`), relocation
(`Reloc*`), `FastInterp` verification, and `DetReloc` boundary proofs:

1. **`LeanQbe.T.DetGrind` scoped grind pack (`open scoped LeanQbe.T.DetGrind`)**:
   * `Std.ExtHashMap` (`union_eq`, `getElem?_union`, `get?_eq_getElem?`, `inter_eq`,
     `mem_inter_iff`, `mem_union_iff`) and `toBytes_length` (`Int`, `UInt8`, `UInt16`, `UInt32`,
     `UInt64`).
   * `BitVec` offset association / scaling (`bv_add_ofNat_assoc`, `bv64_mul8_eq_ofNat`,
     `bv64_shift_add`, `bv64_add_delta_sub_delta`, `bv64_sub_cancel_delta`, `bv64_sub16_ofNat`).
2. **Shared pure lemmas (`LeanQbe.T`)**:
   * `bv_add_right_comm`, `bv64_add_ofNat_assoc`, `bv64_sub16_ofNat_lt`,
     `bytesAt_get?_of_sep`, `ui64_beq_eq_toBitVec`, `replicate_get?_set`.
3. **Peeling & monotonicity tactics**:
   * `peel_det h1 h2 ...`: repeatedly splits stuck `Option`/`Bool`/`Decidable`/`InterpResult`/
     `Except`/`Sum`/`ite`/`dite`/`cond` scrutinees across hypotheses `h1, h2, ...`, propagates the
     resulting equations across `h1, h2, ...` and the goal, and closes dead branches (`none`,
     `false`, `.ub`, `.outOfFuel`, `.exit`, absurd `split`).
   * `peel1 h => x hx`: single-step option/bool peel introducing named value `x` and equation
     `hx`, automatically closing the dead branch.
   * `flat_step_mono hne recCall`: closes `interpFlat` fuel-monotonicity cases uniformly.
-/

set_option autoImplicit false

namespace LeanQbe.T.DetGrind

public section

/-! ## 1. Shared `BitVec` / `UInt64` / `List` / `Mem 64` Helpers -/

theorem ui64_beq_eq_toBitVec (a b : UInt64) : (a == b) = (a.toBitVec == b.toBitVec) := by
  grind

theorem bv_add_right_comm {w : Nat} (a b c : BitVec w) : a + b + c = a + c + b := by
  rw [BitVec.add_assoc, BitVec.add_comm b c, ← BitVec.add_assoc]

@[scoped grind =] theorem bv_add_ofNat_assoc {w : Nat} (b : BitVec w) (m n : Nat) :
    (b + BitVec.ofNat w m) + BitVec.ofNat w n = b + BitVec.ofNat w (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bv64_add_ofNat_assoc (b : BitVec 64) (m n : Nat) :
    (b + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = b + BitVec.ofNat 64 (m + n) :=
  bv_add_ofNat_assoc b m n

@[scoped grind =] theorem bv64_mul8_eq_ofNat {i : BitVec 64} :
    i * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mul_comm]

theorem bv64_shift_add (b1 b2 off : BitVec 64) :
    (b1 + off) + (b2 - b1) = b2 + off := by
  bv_omega

@[scoped grind =] theorem bv64_add_delta_sub_delta (x d : BitVec 64) : (x + d) - d = x := by
  bv_omega

@[scoped grind =] theorem bv64_sub_cancel_delta {a₁ b₁ δ : BitVec 64} :
    (a₁ + δ) - (b₁ + δ) = a₁ - b₁ := by
  bv_omega

@[scoped grind =] theorem bv64_sub16_ofNat {n : Nat} :
    BitVec.ofNat 64 (n + 16) - 16#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem bv64_sub16_ofNat_lt {n : Nat} (h16 : 16 ≤ n) (_hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 16#64 = BitVec.ofNat 64 (n - 16) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 16 := ⟨n - 16, by omega⟩
  simpa [Nat.add_sub_cancel] using bv64_sub16_ofNat (n := k)

theorem replicate_get?_set {α : Type _} (xs : List α) {i j : Nat} (v : α)
    (hj : j < i) (_hi : i < xs.length) :
    (xs.set i v)[j]? = xs[j]? := by
  grind

theorem bytesAt_get?_of_sep {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) m) {i : Nat} (hi : i < bs.length) :
    m.get? (p + BitVec.ofNat 64 i) = some bs[i] := by
  rw [sep_iff] at hm
  rcases hm with ⟨_, rf, hu, hdj, rfl, _⟩
  have hnot : p + BitVec.ofNat 64 i ∉ rf := by
    intro hmr
    have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj (p + BitVec.ofNat 64 i)
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hbot
    exact hbot ⟨(mem_At_iff bs p _).mpr ⟨i, hi, rfl⟩, hmr⟩
  rw [← hu]
  change ((bs.At p).union rf)[p + BitVec.ofNat 64 i]? = _
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or,
    ← Std.ExtHashMap.get?_eq_getElem?, get?_At_idx bs p i (by omega) hlen,
    List.getElem?_eq_getElem hi]

/-! ## 2. Scoped `grind` Pack (`LeanQbe.T.DetGrind`) -/

attribute [scoped grind =]
  Std.ExtHashMap.union_eq
  Std.ExtHashMap.getElem?_union
  Std.ExtHashMap.get?_eq_getElem?
  Std.ExtHashMap.inter_eq
  Std.ExtHashMap.mem_inter_iff
  Std.ExtHashMap.mem_union_iff
  Int.toBytes_length
  UInt8.toBytes_length
  UInt16.toBytes_length
  UInt32.toBytes_length
  UInt64.toBytes_length

end

end LeanQbe.T.DetGrind

namespace LeanQbe.T

/-! ## 3. Peeling & Monotonicity Tactics (`peel_det`, `peel1`, `flat_step_mono`) -/

public section

syntax (name := peelDetSyntax) "peel_det" ppSpace ident : tactic
syntax (name := peelDetListSyntax) "peel_det" "[" sepBy1(ident, ",") "]" : tactic
syntax (name := peel1Syntax) "peel1" ident " => " rcasesPat ident : tactic
syntax (name := flatStepMonoSyntax) "flat_step_mono" ident term : tactic

end

public meta section

namespace DetTacticImpl

open Lean Meta Elab Tactic

private def isPeelableType (ty : Lean.Expr) : MetaM Bool := do
  let ty ← whnf ty
  return ty.isAppOfArity ``Option 1 ||
    ty.isConstOf ``Bool ||
    ty.isAppOfArity ``Decidable 1 ||
    ty.isAppOfArity ``LeanQbe.T.InterpResult 1 ||
    ty.isAppOfArity ``Except 2 ||
    ty.isAppOfArity ``Sum 2

private def staticBoolEq? (c : Lean.Expr) : MetaM (Option Bool) := do
  let c ← whnfCore c
  if c.isConstOf ``True then return some true
  if c.isConstOf ``False then return some false
  if let some (_, lhs, rhs) := c.eq? then
    let l ← whnfCore lhs
    let r ← whnfCore rhs
    if (l.isConstOf ``Bool.true || l.isConstOf ``Bool.false) &&
        (r.isConstOf ``Bool.true || r.isConstOf ``Bool.false) then
      return some (l == r)
  return none

private def isHeadCtor (e : Lean.Expr) : MetaM Bool := do
  let e ← whnfCore e
  let env ← getEnv
  match e.getAppFn with
  | .const c _ =>
    return c == ``Decidable.isTrue || c == ``Decidable.isFalse || env.isConstructor c
  | _ => return false

private partial def findDeepDiscr? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let x := e.consumeMData
  if x.isAppOfArity ``ite 5 then
    let c := x.getArg! 1
    if !c.hasLooseBVars then
      if let some b ← staticBoolEq? c then
        return (← findDeepDiscr? (x.getArg! (if b then 3 else 4)))
  let e ← whnfCore x
  if e.hasLooseBVars then return none
  if !(← isHeadCtor e) then
    if ← isPeelableType (← inferType e) then
      return some e
    return none
  for a in e.getAppArgs do
    if !a.hasLooseBVars then
      if let some r ← findDeepDiscr? a then
        return some r
  return none

partial def findStuckScrut? (e : Lean.Expr) : MetaM (Option (Lean.Expr × Bool)) := do
  let x := e.consumeMData
  if x.hasLooseBVars then return none
  if let some ma ← matchMatcherApp? x then
    for d in ma.discrs do
      if !d.hasLooseBVars then
        if let some r ← findStuckScrut? d then
          return r
        if let some s ← findDeepDiscr? d then
          return some (s, false)
  if x.isAppOfArity ``ite 5 then
    let c := x.getArg! 1
    if !c.hasLooseBVars then
      if let some b ← staticBoolEq? c then
        let br := x.getArg! (if b then 3 else 4)
        if let some r ← findStuckScrut? br then return r
        if let some s ← findDeepDiscr? br then return some (s, false)
        return none
      if !(← isHeadCtor c) then
        return some (c, true)
  if x.isAppOfArity ``dite 5 then
    let c := x.getArg! 1
    if !c.hasLooseBVars && !(← isHeadCtor c) then
      return some (c, true)
  if x.isAppOfArity ``cond 4 then
    let c := x.getArg! 1
    if !c.hasLooseBVars && !(← isHeadCtor c) then
      return some (c, false)
  if x.isAppOfArity ``Option.bind 4 then
    let s := x.getArg! 2
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) then return some (s, false)
  if x.isAppOfArity ``Bind.bind 6 then
    let s := x.getArg! 4
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) && (← isPeelableType (← inferType s)) then
        return some (s, false)
  if x.isAppOfArity ``Option.map 4 then
    let s := x.getArg! 3
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) then return some (s, false)
  if x.isAppOfArity ``Functor.map 6 then
    let s := x.getArg! 5
    if !s.hasLooseBVars then
      if let some r ← findStuckScrut? s then return r
      if !(← isHeadCtor s) && (← isPeelableType (← inferType s)) then
        return some (s, false)
  if x.isAppOfArity ``Option.casesOn 5 ||
      x.isAppOfArity ``LeanQbe.T.InterpResult.casesOn 5 then
    let s := x.getArg! 4
    if !s.hasLooseBVars && !(← isHeadCtor s) then
      return some (s, false)
  if x.isAppOfArity ``Bool.casesOn 3 || x.isAppOfArity ``Decidable.casesOn 4 then
    let s := x.getArg! (if x.isAppOfArity ``Bool.casesOn 3 then 2 else 3)
    if !s.hasLooseBVars && !(← isHeadCtor s) then
      return some (s, false)
  match x with
  | .app f a =>
    if let some r ← findStuckScrut? f then return r
    findStuckScrut? a
  | .letE _ _ v _ _ => findStuckScrut? v
  | .proj _ _ s => findStuckScrut? s
  | _ => return none

private def tryCloseBranchAtHyps (hyps : Array (TSyntax `ident)) : TacticM Bool := do
  for hIdent in hyps do
    let s ← saveState
    let closed ← try
      evalTactic (← `(tactic|
        first
        | contradiction
        | ((try dsimp only [LeanQbe.T.wp] at $hIdent:ident); cases $hIdent:ident; done)
        | exact False.elim ($hIdent:ident rfl)
        | exact ($hIdent:ident).elim
        | rfl))
      pure (← getGoals).isEmpty
    catch _ => pure false
    if closed then return true
    restoreState s
  return false

private def simplifyAtHyps (eqIdent : TSyntax `ident) (hyps : Array (TSyntax `ident)) :
    TacticM Unit := do
  for hIdent in hyps do
    try
      evalTactic (← `(tactic|
        (try rw [$eqIdent:ident] at $hIdent:ident) <;>
        (try dsimp only [Bind.bind, Option.bind, Option.map] at $hIdent:ident) <;>
        (try simp only [Option.bind_eq_bind, Option.bind_some, Option.none_bind,
          Option.map_some, Option.map_none, Bool.true_eq_true, Bool.false_eq_true,
          ↓reduceIte, ite_true, ite_false] at $hIdent:ident) <;>
        (try dsimp only at $hIdent:ident)))
    catch _ => pure ()
  try
    evalTactic (← `(tactic|
      (try rw [$eqIdent:ident]) <;>
      (try dsimp only [Bind.bind, Option.bind, Option.map]) <;>
      (try simp only [Option.bind_eq_bind, Option.bind_some, Option.none_bind,
        Option.map_some, Option.map_none, Bool.true_eq_true, Bool.false_eq_true,
        ↓reduceIte, ite_true, ite_false]) <;>
      (try dsimp only)))
  catch _ => pure ()

def peelStepAtHyps (hyps : Array (TSyntax `ident)) : TacticM Bool := do
  let goal ← getMainGoal
  let mut found? : Option (TSyntax `ident × Lean.Expr × Bool) := none
  for hIdent in hyps do
    let some decl ← goal.withContext do return (← getLCtx).findFromUserName? hIdent.getId
      | continue
    let ty ← goal.withContext do instantiateMVars decl.type
    if let some (scrut, isIte) ← goal.withContext do findStuckScrut? ty then
      found? := some (hIdent, scrut, isIte)
      break
  let some (_hIdent, scrut, isIte) := found?
    | return false
  if isIte then
    let cStx ← goal.withContext do PrettyPrinter.delab scrut
    let condName ← withMainContext do mkFreshUserName `hcond
    let condIdent := mkIdent condName
    let gs0 ← getGoals
    let sSave ← saveState
    evalTactic (← `(tactic| by_cases $condIdent:ident : $cStx:term))
    let gs1 ← getGoals
    let newCount := gs1.length - (gs0.length - 1)
    if newCount != 2 then
      restoreState sSave
      return false
    let mut survivors : List MVarId := []
    let mut madeProgress := false
    for i in [:newCount] do
      setGoals [gs1[i]!]
      for hId in hyps do
        let rwOk ← try
          evalTactic (← `(tactic|
            first
            | rw [ite_eq_left $condIdent:ident] at $hId:ident
            | rw [ite_eq_right $condIdent:ident] at $hId:ident))
          pure true
        catch _ => pure false
        if rwOk then madeProgress := true
        try
          evalTactic (← `(tactic|
            (try dsimp only [Bind.bind, Option.bind, Option.map] at $hId:ident) <;>
            (try simp only [Option.bind_eq_bind, Option.bind_some, Option.none_bind,
              Option.map_some, Option.map_none, Bool.true_eq_true, Bool.false_eq_true,
              ite_true, ite_false] at $hId:ident) <;>
            (try dsimp only at $hId:ident)))
        catch _ => pure ()
      let dead ← tryCloseBranchAtHyps hyps
      if !dead then
        survivors := survivors ++ (← getGoals)
    if !madeProgress then
      restoreState sSave
      return false
    setGoals (survivors ++ gs1.drop newCount)
    return true
  else
    let scrutStx ← goal.withContext do PrettyPrinter.delab scrut
    let eqName ← withMainContext do mkFreshUserName `hpeel
    let eqIdent := mkIdent eqName
    let gs0 ← getGoals
    evalTactic (← `(tactic| cases $eqIdent:ident : $scrutStx:term))
    let gs1 ← getGoals
    let newCount := gs1.length - (gs0.length - 1)
    let mut survivors : List MVarId := []
    for i in [:newCount] do
      setGoals [gs1[i]!]
      simplifyAtHyps eqIdent hyps
      let dead ← tryCloseBranchAtHyps hyps
      if !dead then
        survivors := survivors ++ (← getGoals)
    setGoals (survivors ++ gs1.drop newCount)
    return true

def peelLoop (hyps : Array (TSyntax `ident)) : Nat → TacticM Unit
  | 0 => return ()
  | fuel + 1 => do
    let gs ← getGoals
    if gs.isEmpty then return ()
    let mut allSurvivors : List MVarId := []
    let mut anyProgress := false
    for g in gs do
      setGoals [g]
      let ok ← peelStepAtHyps hyps
      if ok then anyProgress := true
      allSurvivors := allSurvivors ++ (← getGoals)
    setGoals allSurvivors
    if anyProgress then
      peelLoop hyps fuel

def peelOneNamed (hIdent : TSyntax `ident) (pat : TSyntax `rcasesPat)
    (hxIdent : TSyntax `ident) : TacticM Unit := do
  let goal ← getMainGoal
  let some decl ← goal.withContext do return (← getLCtx).findFromUserName? hIdent.getId
    | throwError "peel1: unknown hypothesis {hIdent}"
  let ty ← goal.withContext do instantiateMVars decl.type
  let some (scrut, isIte) ← goal.withContext do findStuckScrut? ty
    | throwError "peel1: no stuck match/if found in {hIdent}"
  if isIte then
    throwError "peel1: use `peel_det` for `if` splits in {hIdent}"
  let (preIds, preNames) ← goal.withContext do
    return (← getLCtx).foldl (init := (#[], #[])) fun (ids, names) d =>
      (ids.push d.fvarId, names.push d.userName)
  let scrutStx ← goal.withContext do PrettyPrinter.delab scrut
  let gs0 ← getGoals
  evalTactic (← `(tactic| cases $hxIdent:ident : $scrutStx:term))
  let gs1 ← getGoals
  let newCount := gs1.length - (gs0.length - 1)
  let mut survivors : List MVarId := []
  for i in [:newCount] do
    setGoals [gs1[i]!]
    simplifyAtHyps hxIdent #[hIdent]
    let dead ← tryCloseBranchAtHyps #[hIdent]
    if !dead then
      let subg ← getMainGoal
      let postDecls ← subg.withContext do
        return (← getLCtx).foldl (init := #[]) fun acc d =>
          if !preIds.contains d.fvarId && !d.isImplementationDetail &&
              d.userName != hxIdent.getId && !preNames.contains d.userName then
            acc.push d
          else acc
      if postDecls.size == 1 then
        let newFVar := postDecls[0]!.fvarId
        match pat with
        | `(rcasesPat| $id:ident) =>
          let subg' ← subg.rename newFVar id.getId
          setGoals [subg']
        | _ =>
          let tmpName ← withMainContext do mkFreshUserName `peel_val
          let subg' ← subg.rename newFVar tmpName
          setGoals [subg']
          let tmpIdent := mkIdent tmpName
          evalTactic (← `(tactic| rcases $tmpIdent:ident with $pat:rcasesPat))
      survivors := survivors ++ (← getGoals)
  setGoals (survivors ++ gs1.drop newCount)

def monoLoop (hneIdent : TSyntax `ident) (recTerm : Term) : Nat → TacticM Unit
  | 0 => return ()
  | fuel + 1 => do
    if (← getGoals).isEmpty then return ()
    let g ← getMainGoal
    let some decl ← g.withContext do return (← getLCtx).findFromUserName? hneIdent.getId
      | return ()
    let hTy ← g.withContext do instantiateMVars decl.type
    let gTy ← g.withContext do instantiateMVars (← g.getType)
    let mut found? ← g.withContext do findStuckScrut? hTy
    if found?.isNone then
      found? ← g.withContext do findStuckScrut? gTy
    match found? with
    | none =>
      try
        evalTactic (← `(tactic| first | rfl | exact $recTerm $hneIdent:ident))
      catch _ => pure ()
    | some (scrut, isIte) =>
      if isIte then
        let gs0 ← getGoals
        evalTactic (← `(tactic| split))
        let gs1 ← getGoals
        let newCount := gs1.length - (gs0.length - 1)
        let mut survivors : List MVarId := []
        for i in [:newCount] do
          setGoals [gs1[i]!]
          monoLoop hneIdent recTerm fuel
          survivors := survivors ++ (← getGoals)
        setGoals (survivors ++ gs1.drop newCount)
        return ()
      let scrutTy ← g.withContext do whnfCore (← inferType scrut)
      let scrutStx ← g.withContext do PrettyPrinter.delab scrut
      let eqName ← withMainContext do mkFreshUserName `hm
      let eqIdent := mkIdent eqName
      let gs0 ← getGoals
      evalTactic (← `(tactic| cases $eqIdent:ident : $scrutStx:term))
      let gs1 ← getGoals
      let newCount := gs1.length - (gs0.length - 1)
      let isInterp := scrutTy.isAppOfArity ``LeanQbe.T.InterpResult 1
      let mut survivors : List MVarId := []
      for i in [:newCount] do
        setGoals [gs1[i]!]
        if isInterp then
          try
            evalTactic (← `(tactic|
              first
              | (rw [$eqIdent:ident] at $hneIdent:ident; exact False.elim ($hneIdent:ident rfl))
              | (have hc2 := $recTerm (by rw [$eqIdent:ident]; intro hc'; cases hc');
                 rw [hc2]; dsimp only; rw [$eqIdent:ident]; done)
              | (rw [$eqIdent:ident] at $hneIdent:ident;
                 have hc2 := $recTerm (by rw [$eqIdent:ident]; intro hc'; cases hc');
                 rw [hc2, $eqIdent:ident]; dsimp only at $hneIdent:ident ⊢;
                 exact $recTerm $hneIdent:ident)))
          catch _ => pure ()
          survivors := survivors ++ (← getGoals)
        else
          try
            evalTactic (← `(tactic|
              (try rw [$eqIdent:ident] at $hneIdent:ident) <;>
              (try rw [$eqIdent:ident]) <;>
              (try dsimp only at $hneIdent:ident ⊢) <;>
              (try simp only [Option.bind_eq_bind, Option.bind_some,
                Option.none_bind] at $hneIdent:ident ⊢)))
          catch _ => pure ()
          try
            evalTactic (← `(tactic| first | rfl | exact False.elim ($hneIdent:ident rfl)))
          catch _ => pure ()
          let rem ← getGoals
          if !rem.isEmpty then
            for rg in rem do
              setGoals [rg]
              monoLoop hneIdent recTerm fuel
              survivors := survivors ++ (← getGoals)
      setGoals (survivors ++ gs1.drop newCount)

elab_rules : tactic
  | `(tactic| peel_det $h:ident) => do
    peelLoop #[h] 16
  | `(tactic| peel_det [$hs:ident,*]) => do
    peelLoop hs.getElems 16
  | `(tactic| peel1 $h:ident => $pat:rcasesPat $hx:ident) => do
    peelOneNamed h pat hx
  | `(tactic| flat_step_mono $hne:ident $recCall:term) => do
    evalTactic (← `(tactic| try dsimp only [LeanQbe.T.interpFlat] at $hne:ident ⊢))
    monoLoop hne recCall 8

end DetTacticImpl

end

end LeanQbe.T
