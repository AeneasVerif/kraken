module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound3a
meta import Lean.Elab.Tactic

/-!
# Extended Primitive Return-Width Refinement (`LowerSound3aExt`)

Companion to `LowerSound3a.lean` extending `hPrim_wp_retTy` cleanly across all Phase-1 non-float
primitives in `LowerSound0.isPhase1Prim`:
* `Char.*` (`hCharPrimWp_retTy`)
* `Int.*` (`hIntPrimWp_retTy`)
* `Int64.*` (`hInt64PrimWp_retTy`)
* Extended `ByteArray.*` (`hByteArrayPrimExtWp_retTy`)
* Extended `String.*` & `String.Pos.Raw.*` (`hStringPrimExtWp_retTy`)
* Extended `Array.*` (`hArrayPrimExtWp_retTy`)
* `UIntN.repr` (`hUintReprWp_retTy`) and unified `hPrim_wp_retTy`
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.Rt Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers Runtime.Spec.Strings

private theorem hNatBitsSlowWp_mono_ext {rt : BitVec 64} {op : Nat} {a b : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HNatBitsSlowWp rt op a b resW K₁ σ) : HNatBitsSlowWp rt op a b resW K₂ σ := by
  rcases h with ⟨aVal, ha, hok, hk⟩
  exact ⟨aVal, ha, hok, fun res st' scr' objs' h1 h2 h3 h4 =>
    hK _ _ (hk res st' scr' objs' h1 h2 h3 h4)⟩

section RetTyNoSplit

open Lean Meta Elab Tactic

private theorem ite_rt_branch {c : Prop} [Decidable c] {t₁ t₂ e₁ e₂ : Prop}
    (ht : c → t₁ → t₂) (he : ¬ c → e₁ → e₂) : ite c t₁ e₁ → ite c t₂ e₂ := by
  intro h; by_cases hc : c
  · rw [ite_eq_left hc] at h ⊢; exact ht hc h
  · rw [ite_eq_right hc] at h ⊢; exact he hc h

private theorem dite_rt_branch {c : Prop} [Decidable c] {t₁ t₂ : c → Prop} {e₁ e₂ : ¬ c → Prop}
    (ht : ∀ hc : c, t₁ hc → t₂ hc) (he : ∀ hnc : ¬ c, e₁ hnc → e₂ hnc) :
    dite c t₁ e₁ → dite c t₂ e₂ := by
  intro h; by_cases hc : c
  · rw [dite_eq_left hc] at h ⊢; exact ht hc h
  · rw [dite_eq_right hc] at h ⊢; exact he hc h

private theorem eq_ndrec_symm_rt_imp {α : Sort _} {a b : α} {p₁ p₂ : Prop}
    (h : b = a) (hp : p₁ → p₂) :
    @Eq.ndrec_symm α a (fun _ => Prop) p₁ b h →
    @Eq.ndrec_symm α a (fun _ => Prop) p₂ b h := by
  subst h; exact hp

private theorem eq_ndrec_rt_imp {α : Sort _} {a b : α} {p₁ p₂ : Prop}
    (h : a = b) (hp : p₁ → p₂) :
    @Eq.ndrec α a (fun _ => Prop) p₁ b h →
    @Eq.ndrec α a (fun _ => Prop) p₂ b h := by
  subst h; exact hp

private theorem dite_true_false {c : Prop} [Decidable c] {t : c → Prop} {e : ¬ c → Prop}
    (ht : ∀ hc : c, t hc → False) (he : ∀ hnc : ¬ c, e hnc → False)
    (h : dite c t e) : False := by
  by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

private theorem dite_bool_true_false {c : Prop} [Decidable c]
    {t : c → Bool} {e : ¬ c → Bool}
    (ht : ∀ hc : c, t hc = true → False) (he : ∀ hnc : ¬ c, e hnc = true → False)
    (h : dite c t e = true) : False := by
  by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

private meta def nsHasVar (e : Lean.Expr) (k : FVarId) : Bool :=
  (e.find? fun sub => match sub with | .fvar fv => fv == k | _ => false).isSome

private meta def nsIsPostApp (e : Lean.Expr) (k : FVarId) : Bool :=
  e.getAppFn.isFVar && e.getAppFn.fvarId! == k

private meta def nsIsAppliedIte (e : Lean.Expr) : Bool :=
  e.getAppNumArgs > 5 && e.getAppFn.isConstOf ``ite

private meta def nsWhnf (e : Lean.Expr) : MetaM Lean.Expr :=
  withConfig (fun c => { c with beta := true, zeta := true, iota := true, proj := .no })
    (whnfCore e)

private meta def nsResolveLemma? (fn : Lean.Name) : MetaM (Option Lean.Name) := do
  let env ← getEnv
  let raw := match fn with
    | .str p "HStringAppendWp" => Lean.Name.mkStr p "hStrAppendWp_retTy"
    | .str p s =>
      let cap := match s.toList with
        | [] => s
        | c :: cs => String.ofList (c.toLower :: cs)
      Lean.Name.mkStr p (cap ++ "_retTy")
    | _ => fn.appendAfter "_retTy"
  let priv := mkPrivateName env raw
  if env.contains priv then return some priv
  if env.contains raw then return some raw
  return none

private meta def nsTryExact (e : Lean.Expr) (g : MVarId) : MetaM Bool :=
  g.withContext do
    let s ← saveState
    try
      if ← isDefEq (← inferType e) (← instantiateMVars (← g.getType)) then
        g.assign e
        return true
    catch _ => pure ()
    restoreState s
    return false

private meta def nsPropHyps : MetaM (List LocalDecl) := do
  let mut out := []
  for ld in ← getLCtx do
    if !ld.isImplementationDetail then
      if ← Meta.isProp ld.type then
        out := ld :: out
  return out

private meta def nsSolveWidth (g : MVarId) : MetaM Bool := do
  if ← g.isAssigned then return true
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    if tgt.isEq then
      let s ← saveState
      if ← isDefEq tgt.appFn!.appArg! tgt.appArg! then
        g.assign (← mkEqRefl tgt.appArg!)
        return true
      restoreState s
    let hyps ← nsPropHyps
    for ld in hyps do
      if ← nsTryExact ld.toExpr g then return true
      let sSym ← saveState
      try
        if ← nsTryExact (← mkAppM ``Eq.symm #[ld.toExpr]) g then return true
      catch _ => pure ()
      restoreState sSym
      if tgt.isEq then
        let lhs := tgt.appFn!.appArg!
        let rhs := tgt.appArg!
        let sB ← saveState
        try
          let beqTy ← mkEq (← mkAppM ``BEq.beq #[lhs, rhs]) (mkConst ``Bool.true)
          if ← isDefEq ld.type beqTy then
            let prf ← mkAppOptM ``Nat.eq_of_beq_eq_true #[some lhs, some rhs, some ld.toExpr]
            if ← nsTryExact prf g then return true
        catch _ => pure ()
        restoreState sB
        let sBS ← saveState
        try
          let beqTy ← mkEq (← mkAppM ``BEq.beq #[rhs, lhs]) (mkConst ``Bool.true)
          if ← isDefEq ld.type beqTy then
            let p1 ← mkAppOptM ``Nat.eq_of_beq_eq_true #[some rhs, some lhs, some ld.toExpr]
            if ← nsTryExact (← mkAppM ``Eq.symm #[p1]) g then return true
        catch _ => pure ()
        restoreState sBS
      let sArr ← saveState
      try
        let a64 ← mkAppM ``isPhase1ArrayPrim_ret64 #[ld.toExpr]
        if ← nsTryExact a64 g then return true
        if ← nsTryExact (← mkAppM ``Eq.symm #[a64]) g then return true
      catch _ => pure ()
      restoreState sArr
      for ld2 in hyps do
        let sN ← saveState
        try
          let nrw ← mkAppM ``natBinSlowInfo?_retTy #[ld.toExpr, ld2.toExpr]
          if ← nsTryExact nrw g then return true
          if ← nsTryExact (← mkAppM ``Eq.symm #[nrw]) g then return true
        catch _ => pure ()
        restoreState sN
    return false

private meta def nsSolveLeaf (g : MVarId) : TermElabM Unit := do
  if ← nsSolveWidth g then return
  g.withContext do
    let hyps ← nsPropHyps
    for ld in hyps do
      for ld2 in hyps do
        let sP ← saveState
        try
          let prf ← mkAppM ``uintPure?_retTy #[ld.toExpr, ld2.toExpr]
          if ← nsTryExact prf g then return
        catch _ => pure ()
        restoreState sP
    let sBits ← saveState
    try
      let [wG] ← g.apply (mkConst ``bits_eq_of_width_eq) | throwError "no"
      if ← nsSolveWidth wG then return
    catch _ => pure ()
    restoreState sBits
    for ld1 in hyps do
      for lem in [``word_fst_eq_of_i64, ``word_fst_eq_of_toWidth] do
        let sTr ← saveState
        try
          let gs ← g.apply (mkConst lem)
          match gs with
          | [g1, g2] =>
            if ← nsTryExact ld1.toExpr g1 then
              if ← nsSolveWidth g2 then return
          | _ => pure ()
        catch _ => pure ()
        restoreState sTr
    for ldHp in hyps do
      for ldInfo in hyps do
        for ldFast in hyps do
          let sF ← saveState
          try
            let hrw ← mkAppM ``natBinSlowInfo?_retTy #[ldHp.toExpr, ldInfo.toExpr]
            let hw1 ← mkAppM ``natBinFast?_retTy #[ldInfo.toExpr, ldFast.toExpr]
            let prf ← mkAppM ``Eq.trans #[hw1, ← mkAppM ``congrArg #[mkConst ``Ty.bits, hrw]]
            if ← nsTryExact prf g then return
          catch _ => pure ()
          restoreState sF
    throwTacticEx `rt_ret_ty_nosplit g m!"leaf failed:\n{← instantiateMVars (← g.getType)}"

private meta def nsSolvePhase1Sub (g : MVarId) : MetaM Bool := do
  if ← nsSolveWidth g then return true
  g.withContext do
    for ld in ← nsPropHyps do
      if ← nsTryExact ld.toExpr g then return true
      let sA ← saveState
      try
        let hw ← mkAppM ``isPhase1ArrayPrim_ret64 #[ld.toExpr]
        let b1 ← mkAppM ``bool_beq_true_of_eq #[hw]
        if ← nsTryExact b1 g then return true
      catch _ => pure ()
      restoreState sA
    return false

private meta def nsIsSparseCases (fn : Lean.Name) : Bool :=
  fn.toString.contains "_sparseCasesOn_"

private meta def nsDiscrOf? (fn : Lean.Name) (args : Array Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let env ← getEnv
  let cand? :=
    if let some (.recInfo rval) := env.find? fn then
      let idx := rval.getMajorIdx
      if h : idx < args.size then some args[idx] else none
    else if fn == ``List.casesOn && args.size >= 4 then some args[2]!
    else if fn == ``Option.casesOn && args.size >= 4 then some args[2]!
    else if fn == ``Bool.casesOn && args.size >= 3 then some args[1]!
    else if fn == ``Sigma.casesOn && args.size >= 4 then some args[3]!
    else if fn == ``Ty.casesOn && args.size >= 3 then some args[1]!
    else if nsIsSparseCases fn && args.size >= 4 then some args[2]!
    else none
  let some d := cand? | return none
  let d' ← nsWhnf (← instantiateMVars d)
  if (← isConstructorApp? d').isSome then
    return none
  return some d'

private meta def nsUnfoldHead? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
  let env ← getEnv
  let some ci := env.find? nm | return none
  let some val := ci.value? | return none
  let val' := val.instantiateLevelParams ci.levelParams fn.constLevels!
  return some (val'.betaRev e.getAppRevArgs)

private meta partial def reduceOptMatchStep (e : Lean.Expr) : MetaM Lean.Expr := do
  if (e.isApp && e.getAppFn.isLambda) || e.isLet then
    return ← nsWhnf e
  let fn := e.getAppFn
  let some nm := fn.constName? | return e
  if nm == ``Option.casesOn || nm == ``Option.rec ||
      nm == ``List.casesOn || nm == ``List.rec then
    return ← nsWhnf e
  if nm == ``Option.bind && e.getAppNumArgs >= 4 then
    let optArg ← nsWhnf (e.getArg! 2)
    if optArg.isAppOf ``Option.none || optArg.isAppOf ``Option.some then
      if let some u ← nsUnfoldHead? e then
        return ← nsWhnf u
  if nm.toString.contains ".match_" || nm.toString.contains "_sparseCasesOn_" then
    let hasCtor ← e.getAppArgs.anyM fun a => do
      let a' ← nsWhnf a
      return a'.isAppOf ``Option.none || a'.isAppOf ``Option.some ||
        a'.isAppOf ``List.nil || a'.isAppOf ``List.cons ||
        a'.isAppOf ``Bool.true || a'.isAppOf ``Bool.false
    if hasCtor then
      if let some u ← nsUnfoldHead? e then
        return ← nsWhnf u
  return e

private meta partial def reduceOptMatchExpr (e : Lean.Expr) : MetaM Lean.Expr := do
  let mut cur := e
  for _ in [:16] do
    let next ← Meta.transform cur (post := fun sub => do
      return .done (← reduceOptMatchStep sub))
    if next == cur then
      return cur
    cur := next
  return cur

private meta def rtReduceOptTactic (loc : Option Lean.Syntax) : TacticM Unit := do
  let g ← getMainGoal
  let reduceHyp (fvarId : FVarId) (gCur : MVarId) : MetaM MVarId :=
    gCur.withContext do
      let ld ← fvarId.getDecl
      let ty ← instantiateMVars ld.type
      let ty' ← reduceOptMatchExpr ty
      if ty' == ty then return gCur
      else
        let g1 ← gCur.assert ld.userName ty' (mkFVar fvarId)
        let (_, g2) ← g1.intro1P
        g2.tryClear fvarId
  let mut gCur := g
  let mut doGoal := true
  if let some locStx := loc then
    let expanded := expandLocation locStx
    match expanded with
    | .targets hyps type =>
      doGoal := type
      let hypIds ← gCur.withContext do
        hyps.filterMapM fun h => return (← getLCtx).findFromUserName? h.getId |>.map (·.fvarId)
      for fvarId in hypIds do
        gCur ← reduceHyp fvarId gCur
    | .wildcard =>
      let fvarIds ← gCur.withContext do
        let mut out := #[]
        for ld in ← getLCtx do
          if !ld.isImplementationDetail then
            out := out.push ld.fvarId
        return out
      for fvarId in fvarIds do
        gCur ← reduceHyp fvarId gCur
  if doGoal then
    gCur ← gCur.withContext do
      let tgt ← instantiateMVars (← gCur.getType)
      let tgt' ← reduceOptMatchExpr tgt
      if tgt' != tgt then gCur.replaceTargetDefEq tgt' else pure gCur
  replaceMainGoal [gCur]

private meta partial def solveRetTyNoSplit (kFVar : FVarId) (topWp : Lean.Name)
    (depth : Nat) (g : MVarId) : TermElabM Unit := do
  if depth > 64 then
    throwTacticEx `rt_ret_ty_nosplit g m!"depth exceeded at:\n{← g.getType}"
  let recLoop := solveRetTyNoSplit kFVar topWp (depth + 1)
  try
    if ← g.withContext (do g.contradiction {}; return true) then return
  catch _ => pure ()
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    match tgt with
    | .forallE _ dom body _ =>
      if body.hasLooseBVars then
        let (_, g') ← g.intro1
        recLoop g'
      else
        let lhs ← nsWhnf dom
        let rhs ← nsWhnf body
        let tgtNorm := Lean.mkForall `_ .default lhs rhs
        let g ← if tgtNorm == tgt then pure g else g.replaceTargetDefEq tgtNorm
        if lhs.isConstOf ``False then
          let (hv, g') ← g.intro1
          g'.withContext do
            g'.assign (← mkAppOptM ``False.elim #[some rhs, some (mkFVar hv)])
          return
        if !nsHasVar lhs kFVar && !nsHasVar rhs kFVar then
          if lhs == rhs || (← withReducible (isDefEq lhs rhs)) then
            let (hv, g') ← g.intro1
            g'.assign (mkFVar hv)
            return
        if nsIsPostApp lhs kFVar && rhs.isAppOfArity ``And 2 then
          let rhsTail := rhs.appArg!
          if ← withReducible (isDefEq lhs rhsTail) then
            let (hk, g') ← g.intro1
            let [rtGoal, kGoal] ← withReducible (g'.apply (mkConst ``And.intro))
              | throwTacticEx `rt_ret_ty_nosplit g m!"unexpected And.intro subgoals"
            kGoal.assign (mkFVar hk)
            nsSolveLeaf rtGoal
            return
        if lhs.isAppOf ``HDecN && rhs.isAppOf ``HDecN then
          let sDec ← saveState
          try
            let (hdec, g') ← g.intro1
            let [monoG] ← g'.withContext (withReducible
              (g'.apply (← mkAppOptM ``hdec_rt_imp
                #[none, none, none, none, none, none, none, none, some (mkFVar hdec)])))
              | throwError "unexpected"
            recLoop monoG
            return
          catch _ => restoreState sDec
        if lhs.isAppOfArity ``And 2 && rhs.isAppOfArity ``And 2 then
          let l1 := lhs.appFn!.appArg!
          let r1 := rhs.appFn!.appArg!
          if !nsHasVar l1 kFVar && !nsHasVar r1 kFVar &&
              (l1 == r1 || (← withReducible (isDefEq l1 r1))) then
            let [gR] ← withReducible (g.apply (mkConst ``and_rt_imp))
              | throwTacticEx `rt_ret_ty_nosplit g m!"unexpected and_rt_imp"
            let (_, gR') ← gR.intro1
            recLoop gR'
            return
          let gs ← withReducible (g.apply (mkConst ``And.imp))
          gs.forM recLoop
          return
        if lhs.isAppOfArity ``Or 2 && rhs.isAppOfArity ``Or 2 then
          let gs ← withReducible (g.apply (mkConst ``Or.imp))
          gs.forM recLoop
          return
        if lhs.isAppOfArity ``Exists 2 && rhs.isAppOfArity ``Exists 2 then
          let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``Exists.imp))
          gs.forM fun g' => do
            let (_, g'') ← g'.intro1
            recLoop g''
          return
        if lhs.isAppOfArity ``ite 5 && rhs.isAppOfArity ``ite 5 then
          let gs ← withReducible (g.apply (mkConst ``ite_rt_branch))
          gs.forM fun g' => do
            let (_, g'') ← g'.intro1
            recLoop g''
          return
        if lhs.isAppOfArity ``dite 5 && rhs.isAppOfArity ``dite 5 then
          let gs ← withReducible (g.apply (mkConst ``dite_rt_branch))
          gs.forM fun g' => do
            let (hcFv, g'') ← g'.intro1
            let gNext ← g''.withContext do
              let hTy ← instantiateMVars (← inferType (mkFVar hcFv))
              if hTy.isEq && (hTy.appFn!.appArg!.isFVar || hTy.appArg!.isFVar) then
                try
                  let symmFlag := hTy.appArg!.isFVar && !hTy.appFn!.appArg!.isFVar
                  let (_, gsSub) ← Lean.Meta.substCore g'' hcFv (symm := symmFlag)
                  pure gsSub
                catch _ => pure g''
              else pure g''
            recLoop gNext
          return
        if nsIsAppliedIte lhs && nsIsAppliedIte rhs then
          let gs ← withReducible (g.apply (mkConst ``ite_post_rt_imp))
          gs.forM fun g' => do
            let (_, g'') ← g'.intro1
            recLoop g''
          return
        if lhs.isAppOfArity ``Eq.ndrec_symm 6 && rhs.isAppOfArity ``Eq.ndrec_symm 6 then
          let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``eq_ndrec_symm_rt_imp))
          gs.forM recLoop
          return
        if lhs.isAppOfArity ``Eq.ndrec 6 && rhs.isAppOfArity ``Eq.ndrec 6 then
          let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``eq_ndrec_rt_imp))
          gs.forM recLoop
          return
        if lhs.isForall && rhs.isForall then
          if ← withReducible (isDefEq lhs.bindingDomain! rhs.bindingDomain!) then
            let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``forall_rt_imp))
            gs.forM fun g' => do
              let (_, g'') ← g'.intro1
              recLoop g''
            return
        if let (some fnL, some fnR) := (lhs.getAppFn.constName?, rhs.getAppFn.constName?) then
          if fnL == fnR then
            if let some d' ← nsDiscrOf? fnL lhs.getAppArgs then
              let (fv, gCur) ← if d'.isFVar then pure (d'.fvarId!, g)
                else do
                  let (newFvs, gNext) ← g.generalize #[{ expr := d' }]
                  pure (newFvs[0]!, gNext)
              let subGs ← gCur.cases fv
              for sg in subGs do
                recLoop sg.mvarId
              return
            if fnL != topWp && lhs.getAppArgs.any (fun a => a == mkFVar kFVar) then
              if let some rtName ← nsResolveLemma? fnL then
                let sApp ← saveState
                try
                  let (hv, g') ← g.intro1
                  let gs ← g'.withContext (withReducible (g'.apply (mkConst rtName)))
                  for sub in gs.reverse do
                    if !(← sub.isAssigned) then
                      sub.withContext do
                        if ← withReducible
                            (isDefEq (← sub.getType) (← inferType (mkFVar hv))) then
                          sub.assign (mkFVar hv)
                  let rem ← gs.filterM (fun sub => return !(← sub.isAssigned))
                  let mut ok := true
                  for r in rem do
                    let isP ← r.withContext (Meta.isProp (← instantiateMVars (← r.getType)))
                    if !isP || !(← nsSolvePhase1Sub r) then
                      ok := false
                  if ok && (← gs.allM (·.isAssigned)) then return
                catch _ => pure ()
                restoreState sApp
            if let (some lhs', some rhs') :=
                (← nsUnfoldHead? lhs, ← nsUnfoldHead? rhs) then
              let gUnf ← g.replaceTargetDefEq (Lean.mkForall `_ .default lhs' rhs')
              solveRetTyNoSplit kFVar topWp (depth + 1) gUnf
              return
        throwTacticEx `rt_ret_ty_nosplit g m!"unhandled goal:\n{lhs}\n⊢\n{rhs}"
    | _ =>
      throwTacticEx `rt_ret_ty_nosplit g m!"expected implication target, got:\n{tgt}"

private meta def rtRetTyNoSplitTactic : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let kFVar ← lctx.findFromUserName? `K |>.map (·.fvarId) |>.getDM
      (throwError "rt_ret_ty_nosplit: missing K")
    let h ← lctx.findFromUserName? `hwp |>.map (·.fvarId) |>.getDM
      (lctx.findFromUserName? `h |>.map (·.fvarId) |>.getDM
        (throwError "rt_ret_ty_nosplit: missing hwp"))
    let (_, gRev) ← g.revert #[h]
    let tgt ← gRev.getType
    let lhs := tgt.bindingDomain!
    let topWp := lhs.getAppFn.constName?.getD .anonymous
    solveRetTyNoSplit kFVar topWp 0 gRev

end RetTyNoSplit

local elab "rt_reduce_opt_match" loc:(Lean.Parser.Tactic.location)? : tactic =>
  rtReduceOptTactic loc

local elab "rt_ret_ty_nosplit" : tactic =>
  rtRetTyNoSplitTactic

private theorem hUintToNatWp_mono_ext {rt : BitVec 64} {w : Nat} {wa : Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HUintPrimWp rt w "toNat" [wa] K₁ σ) :
    HUintPrimWp rt w "toNat" [wa] K₂ σ := by
  have hup : uintPure? w "toNat" [wa] = none := by
    unfold uintPure?
    delta uintPure?.match_1
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2]
    repeat rw [dite_eq_right (by decide)]
    rfl
  unfold HUintPrimWp at h ⊢
  rw [hup] at h ⊢
  rt_reduce_opt_match at h ⊢
  dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at h ⊢
  repeat rw [dite_eq_right (by decide)] at h ⊢
  rw [dite_eq_left rfl] at h ⊢
  cases ha : wa.toBits? w with
  | none => rw [ha] at h; rt_reduce_opt_match at h; cases h
  | some av =>
    rw [ha] at h; rt_reduce_opt_match at h ⊢
    by_cases hc : (w < 64 || (av.setWidth 64 >>> 63) == 0#64) = true
    · rw [ite_eq_left hc] at h ⊢; exact hK _ _ h
    · rw [ite_eq_right hc] at h ⊢; exact hNatBitsSlowWp_mono_ext hK h

/-! ## 1. `Char.*`, `Int64.*`, `Int.*` Return-Width Refinement -/

private theorem hCharOfNatAux_retTy {rt : BitVec 64} {wn : Word} {retTy : LcTy}
    (hw32 : retTy.width = 32) {K : HPost} {σ : HState}
    (hwp : HUintOfNatWp rt 64 wn false
      (fun r σ' => match r.toWidth 32 with | some r' => K r' σ' | none => False) σ) :
    HUintOfNatWp rt 64 wn false
      (fun r σ' =>
        match r.toWidth 32 with | some r' => r'.1 = retTy.toTTy ∧ K r' σ' | none => False)
      σ := by
  unfold HUintOfNatWp at hwp ⊢
  cases hn : wn.toBV64? with
  | none => rw [hn] at hwp; rt_reduce_opt_match at hwp; cases hwp
  | some a =>
    rw [hn] at hwp; rt_reduce_opt_match at hwp ⊢
    by_cases hsc : ((a &&& 1#64) != 0#64) = true
    · rw [ite_eq_left hsc] at hwp ⊢
      exact ⟨congrArg Ty.bits hw32.symm, hwp⟩
    · rw [ite_eq_right hsc] at hwp ⊢
      rcases hwp with ⟨aVal, ha, hok, hk⟩
      exact ⟨aVal, ha, hok, fun res st' scr' objs' h1 h2 h3 h4 =>
        ⟨congrArg Ty.bits hw32.symm, hk res st' scr' objs' h1 h2 h3 h4⟩⟩

public theorem hCharPrimWp_retTy {rt : BitVec 64} {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {σ : HState}
    (hp : isPhase1CharPrim op ws.length retTy = true)
    (hwp : HCharPrimWp rt op ws K σ) :
    HCharPrimWp rt op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  by_cases h2 : op = "ofNatAux"
  · subst h2
    rcases ws with _ | ⟨wn, _ | ⟨w1, _ | _⟩⟩
    · unfold HCharPrimWp at hwp
      rt_reduce_opt_match at hwp
      dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
      rw [dite_eq_right (by decide)] at hwp; rw [dite_eq_left rfl] at hwp; cases hwp
    · unfold HCharPrimWp at hwp
      rt_reduce_opt_match at hwp
      dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
      rw [dite_eq_right (by decide)] at hwp; rw [dite_eq_left rfl] at hwp; cases hwp
    · exact hCharOfNatAux_retTy (beq_iff_eq.mp hp) hwp
    · unfold HCharPrimWp at hwp
      rt_reduce_opt_match at hwp
      dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
      rw [dite_eq_right (by decide)] at hwp; rw [dite_eq_left rfl] at hwp; cases hwp
  · rt_ret_ty_nosplit

private theorem forall5_const_ret {α β γ δ : Type}
    {P1 P2 P3 P4 P5 : α → β → γ → δ → Prop} {A : Prop} (ha : A)
    {K : α → β → γ → δ → Prop}
    (h : ∀ a b c d, P1 a b c d → P2 a b c d → P3 a b c d → P4 a b c d → P5 a b c d → K a b c d) :
    ∀ a b c d, P1 a b c d → P2 a b c d → P3 a b c d → P4 a b c d → P5 a b c d →
      A ∧ K a b c d :=
  fun a b c d p1 p2 p3 p4 p5 => ⟨ha, h a b c d p1 p2 p3 p4 p5⟩

private theorem hIntConvWp_retTy {rt : BitVec 64} {code : Nat} {a : BitVec 64} {resW : Nat}
    {retTy : LcTy} (hw : retTy.width = resW) {K : HPost} {σ : HState}
    (hwp : HIntConvWp rt code a resW K σ) :
    HIntConvWp rt code a resW (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  have heq : Ty.bits resW = retTy.toTTy := congrArg Ty.bits hw.symm
  unfold HIntConvWp at hwp ⊢
  by_cases h1 : code = 1
  · subst h1; rcases hwp with ⟨aVal, ha, hc, hk⟩
    refine ⟨aVal, ha, hc, ?_⟩; with_reducible exact forall5_const_ret heq hk
  by_cases h2 : code = 2
  · subst h2; rcases hwp with ⟨aVal, ha, htn, hbig, hsm, hk⟩
    refine ⟨aVal, ha, htn, hbig, hsm, ?_⟩; with_reducible exact forall5_const_ret heq hk
  by_cases h3 : code = 3
  · subst h3; rcases hwp with ⟨z, hz, hnz, hk⟩
    refine ⟨z, hz, hnz, ?_⟩; with_reducible exact forall5_const_ret heq hk
  by_cases h9 : code = 9
  · subst h9; rcases hwp with ⟨z, hz, hnz, hk⟩
    refine ⟨z, hz, hnz, ?_⟩; with_reducible exact forall5_const_ret heq hk
  by_cases h13 : code = 13
  · subst h13; rcases hwp with ⟨hc, hk⟩
    refine ⟨hc, ?_⟩; with_reducible exact forall5_const_ret heq hk
  by_cases h16 : code = 16
  · subst h16; rcases hwp with ⟨z, hz, hk⟩; exact ⟨z, hz, heq, hk⟩
  delta HIntConvWp.match_1 at hwp
  exfalso; revert hwp
  repeat first
    | exact False.elim
    | (refine dite_true_false
        (fun hc _ => by
          first
            | exact h1 hc | exact h2 hc | exact h3 hc
            | exact h9 hc | exact h13 hc | exact h16 hc)
        (fun _ => ?_))

private theorem hIntAddSubCmpWp_retTy {rt : BitVec 64} {code : Nat} {a b : BitVec 64}
    {resW : Nat} {retTy : LcTy} (hw : retTy.width = resW) {K : HPost} {σ : HState}
    (hwp : HIntAddSubCmpWp rt code a b resW K σ) :
    HIntAddSubCmpWp rt code a b resW (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  rt_ret_ty_nosplit

private theorem hIntMulDivWp_retTy {rt : BitVec 64} {code : Nat} {a b : BitVec 64}
    {resW : Nat} {retTy : LcTy} (hw : retTy.width = resW) {K : HPost} {σ : HState}
    (hwp : HIntMulDivWp rt code a b resW K σ) :
    HIntMulDivWp rt code a b resW (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  rt_ret_ty_nosplit

public theorem hInt64PrimWp_retTy {rt : BitVec 64} {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {σ : HState}
    (hp : isPhase1Int64Prim op ws.length retTy = true)
    (hwp : HInt64PrimWp rt op ws K σ) :
    HInt64PrimWp rt op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  unfold HInt64PrimWp at hwp ⊢
  by_cases h1 : op = "ofNat"
  · subst h1
    rcases ws with _ | ⟨wa, _ | _⟩ <;> try exact False.elim hwp
    unfold isPhase1Int64Prim at hp
    exact hUintOfNatWp_retTy (beq_iff_eq.mp hp) hwp
  by_cases h2 : op = "decEq" ∨ op = "decLt" ∨ op = "decLe"
  · rcases h2 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨wa, _ | ⟨wb, _ | _⟩⟩ <;> try exact False.elim hwp
      unfold isPhase1Int64Prim at hp
      have hw8 : retTy.width = 8 := beq_iff_eq.mp hp
      delta HInt64PrimWp.match_1 at hwp ⊢
      dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp ⊢
      try repeat rw [dite_eq_right (by decide)] at hwp ⊢
      rw [dite_eq_left rfl] at hwp ⊢
      cases ha : wa.toBits? 64 with
      | none => rw [ha] at hwp; rt_reduce_opt_match at hwp; cases hwp
      | some a =>
        rw [ha] at hwp
        cases hb : wb.toBits? 64 with
        | none => rw [hb] at hwp; rt_reduce_opt_match at hwp; cases hwp
        | some b =>
          rw [hb] at hwp; rt_reduce_opt_match at hwp ⊢; exact ⟨congrArg Ty.bits hw8.symm, hwp⟩)
  by_cases h3 : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "land" ∨
      op = "lor" ∨ op = "xor" ∨ op = "neg" ∨ op = "complement"
  · rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine hUintPrimWp_retTy ?_ hwp
      rcases ws with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> exact hp
  by_cases h4 : op = "toInt"
  · subst h4
    rcases ws with _ | ⟨wa, _ | _⟩ <;> try exact False.elim hwp
    unfold isPhase1Int64Prim at hp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    delta HInt64PrimWp.match_1 at hwp ⊢
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp ⊢
    try repeat rw [dite_eq_right (by decide)] at hwp ⊢
    rw [dite_eq_left rfl] at hwp ⊢
    match hopt : wa.toBits? 64 with
    | none => rw [hopt] at hwp; rt_reduce_opt_match at hwp; cases hwp
    | some x =>
      rw [hopt] at hwp; rt_reduce_opt_match at hwp ⊢
      with_reducible refine ite_rt_branch (fun _ h => ⟨?_, h⟩) (fun _ h => ?_) hwp
      · exact congrArg Ty.bits hw64.symm
      · exact hIntConvWp_retTy hw64 h
  rcases not_or.mp h2 with ⟨h2a, h2bc⟩; rcases not_or.mp h2bc with ⟨h2b, h2c⟩
  rcases not_or.mp h3 with ⟨h3a, h3r1⟩; rcases not_or.mp h3r1 with ⟨h3b, h3r2⟩
  rcases not_or.mp h3r2 with ⟨h3c, h3r3⟩; rcases not_or.mp h3r3 with ⟨h3d, h3r4⟩
  rcases not_or.mp h3r4 with ⟨h3e, h3r5⟩; rcases not_or.mp h3r5 with ⟨h3f, h3r6⟩
  rcases not_or.mp h3r6 with ⟨h3g, h3h⟩
  delta HInt64PrimWp.match_1 at hwp
  dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
  repeat rw [dite_eq_right (by first
    | exact h1 | exact h2a | exact h2b | exact h2c | exact h3a | exact h3b
    | exact h3c | exact h3d | exact h3e | exact h3f | exact h3g | exact h3h | exact h4)] at hwp
  exact False.elim hwp

public theorem hIntPrimWp_retTy {rt : BitVec 64} {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {σ : HState}
    (hp : isPhase1IntPrim op ws.length retTy = true)
    (hwp : HIntPrimWp rt op ws K σ) :
    HIntPrimWp rt op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  rt_ret_ty_nosplit

/-! ## 2. Extended `ByteArray.*`, `Array.*`, `String.*` Return-Width Refinement -/

public theorem hByteArrayPrimExtWp_retTy {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1ByteArrayPrim op ws.length retTy = true)
    (hwp : HByteArrayPrimExtWp op ws K X σ) :
    HByteArrayPrimExtWp op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  rt_ret_ty_nosplit

private theorem hArrayUsetWp_retTy {arr idx v : BitVec 64} {retTy : LcTy} (hw64 : retTy.width = 64)
    {K : HPost} {σ : HState} (hwp : HArrayUsetWp arr idx v K σ) :
    HArrayUsetWp arr idx v (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') σ := by
  rt_ret_ty_nosplit

public theorem hArrayPrimExtWp_retTy {op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1ArrayPrim op ws.length retTy = true)
    (hwp : HArrayPrimExtWp op ws K X σ) :
    HArrayPrimExtWp op ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  rt_ret_ty_nosplit

private theorem hStringPosOpRet {op : BitVec 64} {rw : Nat} {ws wi we : Word}
    {retTy : LcTy} (hw : retTy.width = rw) {K : HPost} {X : HXPost} {σ : HState}
    (hwp : match ws.toBV64?, wi.toBV64?, we.toBV64? with
      | some s, some idxV, some endV =>
        ∃ (k : Nat) (hk : k < σ.objs.length),
          let sObj := σ.objs[k]'hk
          let objs := σ.objs.eraseIdx k
          sObj.addr = s ∧ StrCanon sObj ∧
          (∀ o ∈ objs, o.Wf) ∧
          let bs := strPayload sObj
          if op = 3#64 then
            let range := strPosExtractRange bs idxV endV
            let b := range.1
            let e := range.2
            let sub := if b < e then (bs.take e).drop b else []
            let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
            canAllocBytes σ.st (strAllocBytes (sub.length + 1)) ∧
            ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st →
              st'.rem ≤ σ.st.rem →
              let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
              StrCanon rObj →
              K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
          else if op = 1#64 ∧ ((idxV &&& 1#64) = 0#64 ∨ idxV = 0xffffffffffffffff#64) then
            let nextK (newLimbs : List (BitVec 64)) : Prop :=
              if 33554429 < newLimbs.length then X panicCapCode σ
              else
                canAllocBytes σ.st (mpzAllocBytes newLimbs.length) ∧
                ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st →
                  st'.rem ≤ σ.st.rem →
                  let rObj := mkMpzObj r 1#32 newLimbs
                  MpzCanon rObj →
                  K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
            if (idxV &&& 1#64) = 0#64 then
              ∃ iObj ∈ objs, iObj.addr = idxV ∧ MpzCanon iObj ∧
                nextK (mpzLimbsSucc (iObj.limbs.take iObj.arrSize))
            else
              nextK [0x8000000000000000#64]
          else
            K ⟨.bits rw, (strPosOpVal op bs idxV endV).setWidth rw⟩ σ
      | _, _, _ => False) :
    match ws.toBV64?, wi.toBV64?, we.toBV64? with
    | some s, some idxV, some endV =>
      ∃ (k : Nat) (hk : k < σ.objs.length),
        let sObj := σ.objs[k]'hk
        let objs := σ.objs.eraseIdx k
        sObj.addr = s ∧ StrCanon sObj ∧
        (∀ o ∈ objs, o.Wf) ∧
        let bs := strPayload sObj
        if op = 3#64 then
          let range := strPosExtractRange bs idxV endV
          let b := range.1
          let e := range.2
          let sub := if b < e then (bs.take e).drop b else []
          let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
          canAllocBytes σ.st (strAllocBytes (sub.length + 1)) ∧
          ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st →
            st'.rem ≤ σ.st.rem →
            let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
            StrCanon rObj →
            (Ty.bits rw = retTy.toTTy ∧
              K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs })
        else if op = 1#64 ∧ ((idxV &&& 1#64) = 0#64 ∨ idxV = 0xffffffffffffffff#64) then
          let nextK (newLimbs : List (BitVec 64)) : Prop :=
            if 33554429 < newLimbs.length then X panicCapCode σ
            else
              canAllocBytes σ.st (mpzAllocBytes newLimbs.length) ∧
              ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st →
                st'.rem ≤ σ.st.rem →
                let rObj := mkMpzObj r 1#32 newLimbs
                MpzCanon rObj →
                (Ty.bits rw = retTy.toTTy ∧
                  K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs })
          if (idxV &&& 1#64) = 0#64 then
            ∃ iObj ∈ objs, iObj.addr = idxV ∧ MpzCanon iObj ∧
              nextK (mpzLimbsSucc (iObj.limbs.take iObj.arrSize))
          else
            nextK [0x8000000000000000#64]
        else
          Ty.bits rw = retTy.toTTy ∧
            K ⟨.bits rw, (strPosOpVal op bs idxV endV).setWidth rw⟩ σ
    | _, _, _ => False := by
  have heq : Ty.bits rw = retTy.toTTy := congrArg Ty.bits hw.symm
  cases hws : ws.toBV64? with
  | none => simp [hws] at hwp
  | some _ =>
    cases hwi : wi.toBV64? with
    | none => simp [hws, hwi] at hwp
    | some idxV =>
      cases hwe : we.toBV64? with
      | none => simp [hws, hwi, hwe] at hwp
      | some _ =>
      simp [hws, hwi, hwe] at hwp ⊢
      rcases hwp with ⟨k, hk, h1, h2, h3, hbody⟩
      refine ⟨k, hk, h1, h2, h3, ?_⟩
      try dsimp only at hbody ⊢
      by_cases hop3 : op = 3#64
      · rw [ite_eq_left hop3] at hbody ⊢
        exact ⟨hbody.1, fun r st' hr0 hr8 hpm hrem hcan =>
          ⟨heq, hbody.2 r st' hr0 hr8 hpm hrem hcan⟩⟩
      · rw [ite_eq_right hop3] at hbody ⊢
        by_cases hop1 : op = 1#64 ∧ ((idxV &&& 1#64) = 0#64 ∨ idxV = 0xffffffffffffffff#64)
        · rw [ite_eq_left hop1] at hbody ⊢
          have hnext : ∀ newLimbs : List (BitVec 64),
              (if 33554429 < newLimbs.length then X panicCapCode σ
               else canAllocBytes σ.st (mpzAllocBytes newLimbs.length) ∧
                 ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st →
                   st'.rem ≤ σ.st.rem →
                   let rObj := mkMpzObj r 1#32 newLimbs
                   MpzCanon rObj →
                   K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }) →
              (if 33554429 < newLimbs.length then X panicCapCode σ
               else canAllocBytes σ.st (mpzAllocBytes newLimbs.length) ∧
                 ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st →
                   st'.rem ≤ σ.st.rem →
                   let rObj := mkMpzObj r 1#32 newLimbs
                   MpzCanon rObj →
                   Ty.bits rw = retTy.toTTy ∧
                     K ⟨.bits rw, r.setWidth rw⟩
                       { σ with st := st', objs := rObj :: σ.objs }) := by
            intro newLimbs hb
            by_cases hbig : 33554429 < newLimbs.length
            · rw [ite_eq_left hbig] at hb ⊢; exact hb
            · rw [ite_eq_right hbig] at hb ⊢
              exact ⟨hb.1, fun r st' hr0 hr8 hpm hrem hcan =>
                ⟨heq, hb.2 r st' hr0 hr8 hpm hrem hcan⟩⟩
          by_cases hev : (idxV &&& 1#64) = 0#64
          · rw [ite_eq_left hev] at hbody ⊢
            rcases hbody with ⟨iObj, hi1, hi2, hi3, hi4⟩
            exact ⟨iObj, hi1, hi2, hi3, hnext _ hi4⟩
          · rw [ite_eq_right hev] at hbody ⊢
            exact ⟨hbody.1, fun r st' hr0 hr8 hpm hrem hcan =>
              ⟨heq, hbody.2 r st' hr0 hr8 hpm hrem hcan⟩⟩
        · rw [ite_eq_right hop1] at hbody ⊢
          exact ⟨heq, hbody⟩

public theorem hStringPrimExtWp_retTy {parts : List String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1StringPrim parts ws.length retTy = true)
    (hwp : HStringPrimExtWp parts ws K X σ) :
    HStringPrimExtWp parts ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  by_cases h1 : parts = ["toListImpl"] ∨ parts = ["data"]
  · rcases h1 with rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | _⟩ <;> try exact False.elim hwp
      have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
      have heq : Ty.bits 64 = retTy.toTTy := congrArg Ty.bits hw64.symm
      delta HStringPrimExtWp at hwp ⊢
      dsimp only at hwp ⊢
      delta HStringPrimExtWp.match_3 at hwp ⊢
      dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp ⊢
      try repeat rw [dite_eq_right (by decide)] at hwp ⊢
      rw [dite_eq_left rfl] at hwp ⊢
      cases hw0 : w0.toBV64? with
      | none => rw [hw0] at hwp; rt_reduce_opt_match at hwp; cases hwp
      | some _ =>
        rw [hw0] at hwp; rt_reduce_opt_match at hwp ⊢
        rcases hwp with ⟨sObj, hso, hsa, hsc, hwf, hrc, hmem, hk⟩
        exact ⟨sObj, hso, hsa, hsc, hwf, hrc, hmem,
          fun res st' resObjs objs' h1 h2 h3 h4 =>
            ⟨heq, hk res st' resObjs objs' h1 h2 h3 h4⟩⟩)
  by_cases h2 : parts = ["ofList"] ∨ parts = ["mk"]
  · rcases h2 with rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | _⟩ <;> try exact False.elim hwp
      have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
      have heq : Ty.bits 64 = retTy.toTTy := congrArg Ty.bits hw64.symm
      delta HStringPrimExtWp at hwp ⊢
      dsimp only at hwp ⊢
      delta HStringPrimExtWp.match_3 at hwp ⊢
      dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp ⊢
      try repeat rw [dite_eq_right (by decide)] at hwp ⊢
      rw [dite_eq_left rfl] at hwp ⊢
      cases hw0 : w0.toBV64? with
      | none => rw [hw0] at hwp; rt_reduce_opt_match at hwp; cases hwp
      | some _ =>
        rw [hw0] at hwp; rt_reduce_opt_match at hwp ⊢
        rcases hwp with ⟨cps, hl, hwf, hrc, hrest⟩
        refine ⟨cps, hl, hwf, hrc, ?_⟩
        try dsimp only at hrest ⊢
        by_cases hcap : strMaxCap ≤ (utf8EncodeList cps).length
        · rw [ite_eq_left hcap] at hrest ⊢; exact hrest
        · rw [ite_eq_right hcap] at hrest ⊢
          exact ⟨hrest.1, fun r st' objs' h1 h2 h3 h4 h5 h6 =>
            ⟨heq, hrest.2 r st' objs' h1 h2 h3 h4 h5 h6⟩⟩)
  by_cases h3 : parts = ["push"]
  · subst h3
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim hwp
    have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
    have heq : Ty.bits 64 = retTy.toTTy := congrArg Ty.bits hw64.symm
    delta HStringPrimExtWp at hwp ⊢
    dsimp only at hwp ⊢
    delta HStringPrimExtWp.match_3 at hwp ⊢
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp ⊢
    try repeat rw [dite_eq_right (by decide)] at hwp ⊢
    rw [dite_eq_left rfl] at hwp ⊢
    cases hw0 : w0.toBV64? with
    | none => rw [hw0] at hwp; rt_reduce_opt_match at hwp; cases hwp
    | some _ =>
      rw [hw0] at hwp
      cases hw1 : w1.toBits? 32 with
      | none => rw [hw1] at hwp; rt_reduce_opt_match at hwp; cases hwp
      | some c =>
        rw [hw1] at hwp; rt_reduce_opt_match at hwp ⊢
        rcases hwp with ⟨k, hk, ha, hc, hrest⟩
        refine ⟨k, hk, ha, hc, ?_⟩
        try dsimp only at hrest ⊢
        by_cases hcap :
            strMaxCap ≤ (strPayload σ.objs[k] ++ utf8EncodeBytes c.toNat).length
        · rw [ite_eq_left hcap] at hrest ⊢; exact hrest
        · rw [ite_eq_right hcap] at hrest ⊢
          exact ⟨hrest.1, fun r st' h1 h2 h3 h4 h5 h6 =>
            ⟨heq, hrest.2 r st' h1 h2 h3 h4 h5 h6⟩⟩
  by_cases h4 : parts = ["compare"]
  · subst h4
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim hwp
    have hw8 : retTy.width = 8 := beq_iff_eq.mp hp
    have heq : Ty.bits 8 = retTy.toTTy := congrArg Ty.bits hw8.symm
    delta HStringPrimExtWp at hwp ⊢
    dsimp only at hwp ⊢
    delta HStringPrimExtWp.match_3 at hwp ⊢
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp ⊢
    try repeat rw [dite_eq_right (by decide)] at hwp ⊢
    rw [dite_eq_left rfl] at hwp ⊢
    cases hw0 : w0.toBV64? with
    | none => rw [hw0] at hwp; rt_reduce_opt_match at hwp; cases hwp
    | some bv0 =>
      rw [hw0] at hwp
      cases hw1 : w1.toBV64? with
      | none => rw [hw1] at hwp; rt_reduce_opt_match at hwp; cases hwp
      | some bv1 =>
        rw [hw1] at hwp; rt_reduce_opt_match at hwp ⊢
        by_cases hsq : bv0 = bv1
        · rw [ite_eq_left hsq] at hwp ⊢; exact ⟨heq, hwp⟩
        · rw [ite_eq_right hsq] at hwp ⊢
          rcases hwp with ⟨s1, hs1, ha1, hc1, s2, hs2, ha2, hc2, hk⟩
          exact ⟨s1, hs1, ha1, hc1, s2, hs2, ha2, hc2, ⟨heq, hk⟩⟩
  by_cases h5 : parts = ["Pos", "Raw", "get"] ∨ parts = ["Pos", "Raw", "get!"] ∨
      parts = ["get"] ∨ parts = ["get!"] ∨ parts = ["Internal", "get"]
  · rcases h5 with rfl | rfl | rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim hwp
      exact hStringPosOpRet (beq_iff_eq.mp hp) hwp)
  by_cases h6 :
      parts = ["Pos", "Raw", "get'"] ∨ parts = ["get'"] ∨ parts = ["decodeChar"]
  · rcases h6 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim hwp
      exact hStringPosOpRet (beq_iff_eq.mp hp) hwp)
  by_cases h7 : parts = ["Pos", "Raw", "next"] ∨ parts = ["next"] ∨ parts = ["Internal", "next"]
  · rcases h7 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim hwp
      exact hStringPosOpRet (beq_iff_eq.mp hp) hwp)
  by_cases h8 : parts = ["Pos", "Raw", "next'"] ∨ parts = ["Pos", "next"]
  · rcases h8 with rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim hwp
      exact hStringPosOpRet (beq_iff_eq.mp hp) hwp)
  by_cases h9 :
      parts = ["Pos", "Raw", "atEnd"] ∨ parts = ["atEnd"] ∨ parts = ["Internal", "atEnd"]
  · rcases h9 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim hwp
      exact hStringPosOpRet (beq_iff_eq.mp hp) hwp)
  by_cases h10 : parts = ["Pos", "Raw", "isValid"]
  · subst h10
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> try exact False.elim hwp
    exact hStringPosOpRet (beq_iff_eq.mp hp) hwp
  by_cases h11 :
      parts = ["Pos", "Raw", "extract"] ∨ parts = ["extract"] ∨ parts = ["Internal", "extract"]
  · rcases h11 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim hwp
      exact hStringPosOpRet (beq_iff_eq.mp hp) hwp)
  by_cases h12 : parts = ["getUTF8Byte"] ∨ parts = ["getUtf8Byte"] ∨
      parts = ["Internal", "getUTF8Byte"]
  · rcases h12 with rfl | rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try exact False.elim hwp
      exact hStringPosOpRet (beq_iff_eq.mp hp) hwp)
  unfold HStringPrimExtWp at hwp
  dsimp only at hwp
  delta HStringPrimExtWp.match_3 at hwp
  rcases parts with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩
  · dsimp only [isPhase1StringPrim] at hp; cases hp
  · simp only [List.cons.injEq, and_true, not_or] at h1 h2 h3 h4 h5 h6 h7 h9 h11 h12
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
    exfalso; revert hwp
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            first
              | exact h1.1 hc | exact h1.2 hc | exact h2.1 hc | exact h2.2 hc
              | exact h3 hc | exact h4 hc | exact h5.2.2.1 hc | exact h5.2.2.2.1 hc
              | exact h6.2.1 hc | exact h6.2.2 hc | exact h7.2.1 hc | exact h9.2.1 hc
              | exact h11.2.1 hc | exact h12.1 hc | exact h12.2.1 hc
              | (subst hc; cases h))
          (fun _ => ?_))
  · simp only [List.cons.injEq, and_true, not_or, not_and] at h5 h7 h8 h9 h11 h12
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
    exfalso; revert hwp
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            subst hc; revert h
            repeat first
              | exact False.elim
              | (refine dite_true_false
                  (fun hc2 h2 => by
                    first
                      | exact h5.2.2.2.2 rfl hc2 | exact h7.2.2 rfl hc2 | exact h9.2.2 rfl hc2
                      | exact h11.2.2 rfl hc2 | exact h12.2.2 rfl hc2 | exact h8.2 rfl hc2
                      | (subst hc2; cases h2))
                  (fun _ => ?_)))
          (fun _ => ?_))
  · simp only [List.cons.injEq, and_true, not_or, not_and] at h5 h6 h7 h8 h9 h10 h11
    dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
    exfalso; revert hwp
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            subst hc; revert h
            repeat first
              | exact False.elim
              | (refine dite_true_false
                  (fun hc2 h2 => by
                    subst hc2; revert h2
                    repeat first
                      | exact False.elim
                      | (refine dite_true_false
                          (fun hc3 h3 => by
                            first
                              | exact h5.1 rfl rfl hc3 | exact h5.2.1 rfl rfl hc3
                              | exact h6.1 rfl rfl hc3 | exact h7.1 rfl rfl hc3
                              | exact h8.1 rfl rfl hc3 | exact h9.1 rfl rfl hc3
                              | exact h10 rfl rfl hc3 | exact h11.1 rfl rfl hc3
                              | (subst hc3; cases h3))
                          (fun _ => ?_)))
                  (fun _ => ?_)))
          (fun _ => ?_))
  · dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp
    exfalso; revert hwp
    repeat first
      | exact False.elim
      | (refine dite_true_false
          (fun hc h => by
            subst hc; revert h
            repeat first
              | exact False.elim
              | (refine dite_true_false
                  (fun hc2 h2 => by
                    subst hc2; revert h2
                    repeat first
                      | exact False.elim
                      | (refine dite_true_false
                          (fun hc3 h3 => by subst hc3; cases h3)
                          (fun _ => ?_)))
                  (fun _ => ?_)))
          (fun _ => ?_))

/-! ## 3. Unified `hPrim_wp_retTy` -/

private theorem hPrim_wp_uint_eq {rt : BitVec 64} {name ty op : String} {ws : List Word}
    {K : HPost} {X : HXPost} {σ : HState} {w : Nat}
    (hsp : splitDot name = [ty, op]) (hu : uintWidth? ty = some w) :
    HPrim.wp rt name ws K X σ ↔
      (if op = "repr" then
        match ws with
        | [wa] =>
          HUintPrimWp rt w "toNat" [wa]
            (fun nw σ1 =>
              match nw.toBV64? with | some n => HNatReprFastWp n K X σ1 | none => False) σ
        | _ => False
      else HUintPrimWp rt w op ws K σ) := by
  rcases uintWidth?_tags hu with rfl | rfl | rfl | rfl | rfl
  all_goals
    (dsimp only [uintWidth?] at hu; cases hu
     unfold HPrim.wp; rw [hsp]
     delta HPrim.wp.match_5
     dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2]
     repeat rw [dite_eq_right (by decide)]
     first
       | rw [show uintWidth? "UInt8" = some 8 from rfl]
       | rw [show uintWidth? "UInt16" = some 16 from rfl]
       | rw [show uintWidth? "UInt32" = some 32 from rfl]
       | rw [show uintWidth? "UInt64" = some 64 from rfl]
       | rw [show uintWidth? "USize" = some 64 from rfl]
     rt_reduce_opt_match
     by_cases hrepr : op = "repr"
     · subst hrepr
       rw [ite_eq_left (by decide), ite_eq_left rfl]
       rcases ws with _ | ⟨wa, _ | _⟩ <;> rfl
     · have hne : ¬((op == "repr") = true) := by
         rw [beq_false_of_ne hrepr]; exact Bool.false_ne_true
       rw [ite_eq_right hne, ite_eq_right hrepr])

private theorem hPrim_uint_case_ext {rt : BitVec 64} {name ty op : String} {ws : List Word}
    {retTy : LcTy} {K : HPost} {X : HXPost} {σ : HState}
    (hsp : splitDot name = [ty, op])
    (hp : (match uintWidth? ty with
      | some w => isPhase1UintPrim w op ws.length retTy
      | none => false) = true)
    (hwp : HPrim.wp rt name ws K X σ) :
    HPrim.wp rt name ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  cases hu : uintWidth? ty with
  | none => rw [hu] at hp; cases hp
  | some w =>
    rw [hPrim_wp_uint_eq hsp hu] at hwp ⊢
    rw [hu] at hp
    dsimp only at hp
    by_cases hrepr : op = "repr"
    · subst hrepr
      rw [ite_eq_left rfl] at hwp ⊢
      rcases ws with _ | ⟨wa, _ | _⟩ <;> try exact False.elim hwp
      unfold isPhase1UintPrim at hp
      have hw64 : retTy.width = 64 := beq_iff_eq.mp hp
      refine hUintToNatWp_mono_ext (fun nw σ1 hnat => ?_) hwp
      cases hn : nw.toBV64? with
      | none => rw [hn] at hnat; rt_reduce_opt_match at hnat; cases hnat
      | some _ =>
        rw [hn] at hnat; rt_reduce_opt_match at hnat ⊢; exact hNatReprFastWp_retTy hw64 hnat
    · rw [ite_eq_right hrepr] at hwp ⊢
      exact hUintPrimWp_retTy hp hwp

public theorem hPrim_wp_retTy {rt : BitVec 64} {name : String} {ws : List Word} {retTy : LcTy}
    {K : HPost} {X : HXPost} {σ : HState}
    (hp : isPhase1Prim name ws.length retTy = true)
    (hwp : HPrim.wp rt name ws K X σ) :
    HPrim.wp rt name ws (fun r σ' => r.1 = retTy.toTTy ∧ K r σ') X σ := by
  by_cases hsplit : ∃ rest, splitDot name = "String" :: rest
  · rcases hsplit with ⟨rest, hsp⟩
    unfold isPhase1Prim at hp
    unfold HPrim.wp at hwp ⊢
    rw [hsp] at hp hwp ⊢
    try dsimp only at hp hwp ⊢
    exact Or.imp (hStringPrimWp_retTy hp) (hStringPrimExtWp_retTy hp) hwp
  · have hnoStr : ∀ rest, splitDot name ≠ "String" :: rest := fun rest h => hsplit ⟨rest, h⟩
    cases hsp : splitDot name with
    | nil =>
      unfold isPhase1Prim at hp; rw [hsp] at hp; cases hp
    | cons p0 rest =>
      have hstr : p0 ≠ "String" := fun he => hnoStr rest (by rw [hsp, he])
      rcases rest with _ | ⟨p1, rest2⟩
      · by_cases hg : p0 = "getObjTagNat"
        · subst hg
          unfold isPhase1Prim at hp
          rw [hsp] at hp
          unfold HPrim.wp at hwp ⊢
          rw [hsp] at hwp ⊢
          dsimp only [Option.bind] at hwp ⊢
          have hw64 : retTy.width = 64 := by
            delta isPhase1Prim.match_3 at hp
            dsimp only [isPhase1StringPrim._sparseCasesOn_1,
              isPhase1StringPrim._sparseCasesOn_2] at hp
            repeat rw [dite_eq_right (by decide)] at hp
            rw [dite_eq_left rfl] at hp
            simp only [Bool.and_eq_true] at hp
            exact beq_iff_eq.mp hp.2
          rcases ws with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try exact False.elim hwp
          · delta HPrim.wp.match_5 at hwp ⊢
            dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp ⊢
            repeat rw [dite_eq_right (by decide)] at hwp ⊢
            rw [dite_eq_left rfl] at hwp ⊢
            rt_reduce_opt_match at hwp ⊢
            cases ha : a.toBV64? with
            | none => rw [ha] at hwp; rt_reduce_opt_match at hwp; cases hwp
            | some x =>
              rw [ha] at hwp; rt_reduce_opt_match at hwp ⊢
              by_cases hsc : (x &&& 1#64) ≠ 0#64
              · rw [ite_eq_left hsc] at hwp ⊢; exact ⟨congrArg Ty.bits hw64.symm, hwp⟩
              · rw [ite_eq_right hsc] at hwp ⊢
                rcases hwp with ⟨o, hm, ha', hwf, hk⟩
                exact ⟨o, hm, ha', hwf, congrArg Ty.bits hw64.symm, hk⟩
          · delta HPrim.wp.match_5 at hwp ⊢
            dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp ⊢
            repeat rw [dite_eq_right (by decide)] at hwp ⊢
            rw [dite_eq_left rfl] at hwp ⊢
            rt_reduce_opt_match at hwp ⊢
            cases hb : b.toBV64? with
            | none => rw [hb] at hwp; rt_reduce_opt_match at hwp; cases hwp
            | some x =>
              rw [hb] at hwp; rt_reduce_opt_match at hwp ⊢
              by_cases hsc : (x &&& 1#64) ≠ 0#64
              · rw [ite_eq_left hsc] at hwp ⊢; exact ⟨congrArg Ty.bits hw64.symm, hwp⟩
              · rw [ite_eq_right hsc] at hwp ⊢
                rcases hwp with ⟨o, hm, ha', hwf, hk⟩
                exact ⟨o, hm, ha', hwf, congrArg Ty.bits hw64.symm, hk⟩
        · unfold isPhase1Prim at hp; rw [hsp] at hp
          delta isPhase1Prim.match_3 at hp
          dsimp only [isPhase1StringPrim._sparseCasesOn_1,
            isPhase1StringPrim._sparseCasesOn_2] at hp
          exfalso; revert hp
          repeat first
            | (intro hp; cases hp)
            | (refine dite_bool_true_false
                (fun hc h => by
                  first
                    | exact hstr hc | exact hg hc
                    | (subst hc; cases h))
                (fun _ => ?_))
      · rcases rest2 with _ | ⟨p2, rest3⟩
        · by_cases hnat : p0 = "Nat"
          · subst hnat
            unfold isPhase1Prim at hp; unfold HPrim.wp at hwp ⊢
            rw [hsp] at hp hwp ⊢; try dsimp only at hp hwp ⊢
            exact hNatPrimWp_retTy hp hwp
          by_cases harr : p0 = "Array"
          · subst harr
            unfold isPhase1Prim at hp; unfold HPrim.wp at hwp ⊢
            rw [hsp] at hp hwp ⊢; try dsimp only at hp hwp ⊢
            exact Or.imp (hArrayPrimWp_retTy hp) (hArrayPrimExtWp_retTy hp) hwp
          by_cases hba : p0 = "ByteArray"
          · subst hba
            unfold isPhase1Prim at hp; unfold HPrim.wp at hwp ⊢
            rw [hsp] at hp hwp ⊢; try dsimp only at hp hwp ⊢
            exact Or.imp (hByteArrayPrimWp_retTy hp) (hByteArrayPrimExtWp_retTy hp) hwp
          by_cases hch : p0 = "Char"
          · subst hch
            unfold isPhase1Prim at hp; unfold HPrim.wp at hwp ⊢
            rw [hsp] at hp hwp ⊢; try dsimp only at hp hwp ⊢
            exact hCharPrimWp_retTy hp hwp
          by_cases hi : p0 = "Int"
          · subst hi
            unfold isPhase1Prim at hp; unfold HPrim.wp at hwp ⊢
            rw [hsp] at hp hwp ⊢; try dsimp only at hp hwp ⊢
            exact hIntPrimWp_retTy hp hwp
          by_cases hi64 : p0 = "Int64"
          · subst hi64
            unfold isPhase1Prim at hp; unfold HPrim.wp at hwp ⊢
            rw [hsp] at hp hwp ⊢; try dsimp only at hp hwp ⊢
            exact hInt64PrimWp_retTy hp hwp
          by_cases hoob : p0 = "outOfBounds" ∧ p1 = "_redArg"
          · rcases hoob with ⟨rfl, rfl⟩
            unfold isPhase1Prim at hp; unfold HPrim.wp at hwp ⊢
            rw [hsp] at hp hwp ⊢
            try dsimp only at hp hwp ⊢
            have hw64 : retTy.width = 64 := by
              delta isPhase1Prim.match_3 at hp
              dsimp only [isPhase1StringPrim._sparseCasesOn_1,
                isPhase1StringPrim._sparseCasesOn_2] at hp
              repeat rw [dite_eq_right (by decide)] at hp
              repeat rw [dite_eq_left (by decide)] at hp
              simp only [Bool.and_eq_true, beq_iff_eq] at hp
              exact hp.2
            rcases ws with _ | ⟨w0, _ | _⟩ <;> try exact False.elim hwp
            delta HPrim.wp.match_5 at hwp ⊢
            dsimp only [isPrimName._sparseCasesOn_1, isPrimName._sparseCasesOn_2] at hwp ⊢
            repeat rw [dite_eq_right (by decide)] at hwp ⊢
            rw [dite_eq_left rfl] at hwp ⊢
            cases hbv : w0.toBV64? with
            | none => rw [hbv] at hwp; rt_reduce_opt_match at hwp; cases hwp
            | some v =>
              rw [hbv] at hwp; rt_reduce_opt_match at hwp ⊢
              rcases hwp with ⟨hv, hk⟩
              refine ⟨hv, ?_⟩
              rcases w0 with ⟨t, val⟩
              cases t with
              | bits m =>
                by_cases hm64 : m = 64
                · subst hm64
                  exact ⟨congrArg Ty.bits hw64.symm, hk⟩
                · exfalso; revert hbv
                  delta Word.toBV64?; delta Word.toBV64?.match_1
                  dsimp only [Word.toBV64?._sparseCasesOn_1]
                  rw [dite_eq_right hm64]
                  intro hbv; cases hbv
              | _ => cases hbv
          cases hu : uintWidth? p0 with
          | none =>
            unfold isPhase1Prim at hp; rw [hsp] at hp
            delta isPhase1Prim.match_3 at hp
            dsimp only [isPhase1StringPrim._sparseCasesOn_1,
              isPhase1StringPrim._sparseCasesOn_2] at hp
            exfalso; revert hp
            repeat first
              | (intro hp; cases hp)
              | (intro hp; rw [hu] at hp; rt_reduce_opt_match at hp; cases hp)
              | (refine dite_bool_true_false
                  (fun hc h => by
                    first
                      | exact hnat hc | exact harr hc | exact hstr hc | exact hba hc
                      | exact hch hc | exact hi hc | exact hi64 hc
                      | (subst hc
                         revert h
                         repeat first
                           | (intro h; cases h)
                           | (refine dite_bool_true_false
                               (fun hc2 h2 => by
                                 first
                                   | exact hoob ⟨rfl, hc2⟩
                                   | (subst hc2; cases h2))
                               (fun _ => ?_)))
                      | (subst hc; rw [hu] at h; cases h))
                  (fun _ => ?_))
          | some w =>
            have hp' : (match uintWidth? p0 with
              | some w => isPhase1UintPrim w p1 ws.length retTy
              | none => false) = true := by
              rcases uintWidth?_tags hu with rfl | rfl | rfl | rfl | rfl
              all_goals
                unfold isPhase1Prim at hp; rw [hsp] at hp; exact hp
            exact hPrim_uint_case_ext hsp hp' hwp
        · rcases rest3 with _ | ⟨p3, rest4⟩
          · by_cases hsys : p0 = "System" ∧ p1 = "Platform" ∧ p2 = "getNumBits"
            · rcases hsys with ⟨rfl, rfl, rfl⟩
              unfold isPhase1Prim at hp; unfold HPrim.wp at hwp ⊢
              rw [hsp] at hp hwp ⊢; try dsimp only at hp hwp ⊢
              exact ⟨congrArg Ty.bits (beq_iff_eq.mp hp).symm, hwp⟩
            · unfold isPhase1Prim at hp; rw [hsp] at hp
              delta isPhase1Prim.match_3 at hp
              dsimp only [isPhase1StringPrim._sparseCasesOn_1,
                isPhase1StringPrim._sparseCasesOn_2] at hp
              exfalso; revert hp
              repeat first
                | (intro hp; cases hp)
                | (refine dite_bool_true_false
                    (fun hc h => by
                      first
                        | exact hstr hc
                        | (subst hc; revert h
                           repeat first
                             | (intro h; cases h)
                             | (refine dite_bool_true_false
                                 (fun hc2 h2 => by
                                   subst hc2; revert h2
                                   repeat first
                                     | (intro h2; cases h2)
                                     | (refine dite_bool_true_false
                                         (fun hc3 h3 => by
                                           first
                                             | exact hsys ⟨rfl, rfl, hc3⟩
                                             | (subst hc3; cases h3))
                                         (fun _ => ?_)))
                                 (fun _ => ?_))))
                    (fun _ => ?_))
          · unfold isPhase1Prim at hp; rw [hsp] at hp
            delta isPhase1Prim.match_3 at hp
            dsimp only [isPhase1StringPrim._sparseCasesOn_1,
              isPhase1StringPrim._sparseCasesOn_2] at hp
            exfalso; revert hp
            repeat first
              | (intro hp; cases hp)
              | (refine dite_bool_true_false
                  (fun hc h => by
                    first
                      | exact hstr hc
                      | (subst hc; revert h
                         repeat first
                           | (intro h; cases h)
                           | (refine dite_bool_true_false
                               (fun hc2 h2 => by
                                 subst hc2; revert h2
                                 repeat first
                                   | (intro h2; cases h2)
                                   | (refine dite_bool_true_false
                                       (fun hc3 h3 => by subst hc3; cases h3)
                                       (fun _ => ?_)))
                               (fun _ => ?_))))
                  (fun _ => ?_))

end LeanQbe.T.LeanLCNF.Sem
