module

public import LeanQbe.T.LeanLCNF.Sem.PerceusLet2
public import LeanQbe.T.LeanLCNF.Sem.PerceusLet3
public import LeanQbe.T.LeanLCNF.Sem.PerceusPrims
meta import Lean.Elab.Tactic

/-!
# Perceus Primitive `fap` Step Simulation (`PerceusLetPrim`)

Simulates primitive `.fap` bindings (`outOfBounds._redArg`, `Array.get!InternalBorrowed`,
`propagateMark`, and all read-only / allocating primitives in `perceusPrimWf`) between
`PRValWp` and `HVal.wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

section POptMatch

open Lean Meta Elab Tactic

private meta def pWhnf (e : Lean.Expr) : MetaM Lean.Expr :=
  withConfig (fun c => { c with beta := true, zeta := true, iota := true, proj := .no })
    (whnfCore e)

private meta def pUnfoldHead? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
  let env ← getEnv
  let some ci := env.find? nm | return none
  let some val := ci.value? | return none
  let val' := val.instantiateLevelParams ci.levelParams fn.constLevels!
  return some (val'.betaRev e.getAppRevArgs)

private meta partial def pReduceOptStep (e : Lean.Expr) : MetaM Lean.Expr := do
  if (e.isApp && e.getAppFn.isLambda) || e.isLet then
    return ← pWhnf e
  let fn := e.getAppFn
  let some nm := fn.constName? | return e
  if nm == ``Option.casesOn || nm == ``Option.rec ||
      nm == ``List.casesOn || nm == ``List.rec ||
      nm == ``Except.casesOn || nm == ``Except.rec ||
      nm == ``Bind.bind || nm == ``Except.bind ||
      nm == ``Pure.pure || nm == ``Except.pure ||
      nm == ``Eq.ndrec || nm == ``Eq.ndrec_symm then
    if nm == ``Bind.bind || nm == ``Except.bind || nm == ``Pure.pure || nm == ``Except.pure then
      if let some u ← pUnfoldHead? e then
        return ← pWhnf u
    else
      return ← pWhnf e
  if nm.toString.contains ".match_" || nm.toString.contains "_sparseCasesOn_" then
    let hasCtor ← e.getAppArgs.anyM fun a => do
      let a' ← pWhnf a
      return a'.isAppOf ``Option.none || a'.isAppOf ``Option.some ||
        a'.isAppOf ``List.nil || a'.isAppOf ``List.cons ||
        a'.isAppOf ``Bool.true || a'.isAppOf ``Bool.false ||
        a'.isAppOf ``Except.ok || a'.isAppOf ``Except.error ||
        a'.isAppOf ``LcVal.fap || a'.isAppOf ``LcArg.var || a'.isAppOf ``LcArg.erased ||
        a'.isAppOf ``PrimRetKind.owned || a'.isAppOf ``PrimRetKind.borrowed ||
        a'.isAppOf ``PrimRetKind.persistent || a'.isAppOf ``Prod.mk
    if hasCtor then
      if let some u ← pUnfoldHead? e then
        return ← pWhnf u
  return e

private meta partial def pReduceOptExpr (e : Lean.Expr) : MetaM Lean.Expr := do
  let mut cur := e
  for _ in [:24] do
    let next ← Meta.transform cur (post := fun sub => do
      return .done (← pReduceOptStep sub))
    if next == cur then
      return cur
    cur := next
  return cur

private meta def pReduceOptTactic (loc : Option Lean.Syntax) : TacticM Unit := do
  let g ← getMainGoal
  let reduceHyp (fvarId : FVarId) (gCur : MVarId) : MetaM MVarId :=
    gCur.withContext do
      let ld ← fvarId.getDecl
      let ty ← instantiateMVars ld.type
      let ty' ← pReduceOptExpr ty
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
      let tgt' ← pReduceOptExpr tgt
      if tgt' != tgt then gCur.replaceTargetDefEq tgt' else pure gCur
  replaceMainGoal [gCur]

end POptMatch

local elab "p_reduce_opt_match" loc:(Lean.Parser.Tactic.location)? : tactic =>
  pReduceOptTactic loc

local macro "p_step_str" h:ident : tactic =>
  `(tactic| (
    p_reduce_opt_match at $h:ident
    repeat (first
      | rw [dite_eq_left rfl] at $h:ident
      | rw [dite_eq_right (by decide)] at $h:ident)
    p_reduce_opt_match at $h:ident))

private theorem binderFreshOwned_parent_ne {ctx : RcCtx} {x : Nat}
    (h : binderFreshOwned ctx x = true) {u : RcVar} (hu : u ∈ ctx.vars) :
    u.parent? ≠ some x := by
  have h1 := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h).1).1
  exact bne_iff_ne.mp (List.all_eq_true.mp h1 u hu)

private theorem binderFreshOwned_pred_ne {ctx : RcCtx} {x : Nat}
    (h : binderFreshOwned ctx x = true) {p : Nat × Nat} (hp : p ∈ ctx.sharedPreds) :
    p.1 ≠ x ∧ p.2 ≠ x := by
  have h2 := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h).1).2
  have hp' := (Bool.and_eq_true ..).mp (List.all_eq_true.mp h2 p hp)
  exact ⟨bne_iff_ne.mp hp'.1, bne_iff_ne.mp hp'.2⟩

private theorem varHandles_congr_env {envH envH' : HValEnv} {v : RcVar}
    (h : envH' v.id = envH v.id) : varHandles envH' v = varHandles envH v := by
  unfold varHandles; rw [h]

private theorem mem_applyArgsHandles_of_getLast {rf : RcFrame} {as : List LcArg}
    {borrows : List Bool} {y : Nat} {bv : BitVec 64}
    (hlen : as.length = borrows.length)
    (hlast_a : as.getLast? = some (.var y)) (hlast_b : borrows.getLast? = some false)
    (hcv : bv ∈ consumeVarHandles rf y 1) :
    bv ∈ applyArgsHandles rf as borrows := by
  induction as generalizing borrows with
  | nil => simp at hlast_a
  | cons a rest ih =>
    cases borrows with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : rest.length = bs.length := by simpa using hlen
      cases rest with
      | nil =>
        cases bs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast_a hlast_b
          subst hlast_a; subst hlast_b
          have hstep : applyArgsHandles rf [.var y] [false] =
              consumeVarHandles rf y 1 ++ applyArgsHandles rf [] [] := rfl
          rw [hstep]
          exact List.mem_append_left _ hcv
        | cons _ _ => simp at hlen'
      | cons a2 rest2 =>
        cases bs with
        | nil => simp at hlen'
        | cons b2 bs2 =>
          have ha2 : (a2 :: rest2).getLast? = some (.var y) := by
            simpa [List.getLast?_cons_cons] using hlast_a
          have hb2 : (b2 :: bs2).getLast? = some false := by
            simpa [List.getLast?_cons_cons] using hlast_b
          have hih := ih hlen' ha2 hb2
          have hstep : applyArgsHandles rf (a :: a2 :: rest2) (b :: b2 :: bs2) =
              if b = true then applyArgsHandles rf (a2 :: rest2) (b2 :: bs2)
              else (match a with
                | .erased => [] | .var id => consumeVarHandles rf id 1) ++
                  applyArgsHandles rf (a2 :: rest2) (b2 :: bs2) := by
            cases a <;> rfl
          rw [hstep]
          split
          · exact hih
          · exact List.mem_append_right _ hih

private theorem evalArgsOwn_getLast? {envH : HValEnv} {as : List LcArg} {ws : List Word}
    {a : LcArg} {rw : Word}
    (hev : envH.evalArgsOwn as = some ws)
    (hlast_a : as.getLast? = some a) (hlast_w : ws.getLast? = some rw) :
    envH.evalArgOwn a = some rw := by
  induction as generalizing ws with
  | nil => simp at hlast_a
  | cons hd tl ih =>
    have hstep : envH.evalArgsOwn (hd :: tl) =
        match envH.evalArgOwn hd, envH.evalArgsOwn tl with
        | some v, some vs => some (v :: vs) | _, _ => none := rfl
    rw [hstep] at hev
    cases hhd : envH.evalArgOwn hd with
    | none => simp [hhd] at hev
    | some w0 =>
      cases htl : envH.evalArgsOwn tl with
      | none => simp [hhd, htl] at hev
      | some wt0 =>
        simp only [hhd, htl, Option.some.injEq] at hev
        subst hev
        cases tl with
        | nil =>
          have hnil : envH.evalArgsOwn [] = some [] := rfl
          rw [hnil] at htl; cases htl
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast_a hlast_w
          subst hlast_a; subst hlast_w; exact hhd
        | cons hd2 tl2 =>
          cases wt0 with
          | nil =>
            have hstep2 : envH.evalArgsOwn (hd2 :: tl2) =
                match envH.evalArgOwn hd2, envH.evalArgsOwn tl2 with
                | some v, some vs => some (v :: vs) | _, _ => none := rfl
            rw [hstep2] at htl
            cases h1 : envH.evalArgOwn hd2 <;> cases h2 : envH.evalArgsOwn tl2 <;>
              simp [h1, h2] at htl
          | cons wh2 wt2 =>
            exact ih htl
              (by simpa [List.getLast?_cons_cons] using hlast_a)
              (by simpa [List.getLast?_cons_cons] using hlast_w)

private theorem mem_zip_of_getLast? {α β : Type} {xs : List α} {ys : List β}
    {a : α} {b : β} (hlen : xs.length = ys.length)
    (ha : xs.getLast? = some a) (hb : ys.getLast? = some b) :
    (a, b) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp at ha
  | cons x rest ih =>
    cases ys with
    | nil => simp at hlen
    | cons y bs =>
      have hlen' : rest.length = bs.length := by simpa using hlen
      cases rest with
      | nil =>
        cases bs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at ha hb
          subst ha; subst hb; exact .head _
        | cons _ _ => simp at hlen'
      | cons x2 rest2 =>
        cases bs with
        | nil => simp at hlen'
        | cons y2 bs2 =>
          have ha2 : (x2 :: rest2).getLast? = some a := by
            simpa [List.getLast?_cons_cons] using ha
          have hb2 : (y2 :: bs2).getLast? = some b := by
            simpa [List.getLast?_cons_cons] using hb
          exact .tail _ (ih hlen' ha2 hb2)

private theorem count_cons_le_add {α : Type} [DecidableEq α] (x : α) (l m : List α)
    (hx : x ∈ m) :
    ∀ a, List.count a (x :: l) ≤ List.count a (l ++ m) := by
  intro a
  rw [List.count_cons, List.count_append]
  by_cases heq : a = x
  · subst heq
    have hc : 1 ≤ List.count a m := Nat.succ_le_of_lt (List.count_pos_iff.mpr hx)
    simp; omega
  · simp [Ne.symm heq]

private theorem consumeVar_none_of_none {ctx ctx1 : RcCtx} {z n y : Nat}
    (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hcv : ctx.consumeVar z n = .ok ctx1) (hnone : ctx.get? y = none) :
    ctx1.get? y = none := by
  have hfl := consumeVar_preserves_flags hnd hcv y
  rw [hnone] at hfl
  cases h : ctx1.get? y <;> simp_all

private theorem consumeVar_preserves_flags_self {ctx ctx1 : RcCtx} {z n y : Nat} {vy : RcVar}
    (hnd : (ctx.vars.map RcVar.id).Nodup)
    (hcv : ctx.consumeVar z n = .ok ctx1) (hget : ctx.get? y = some vy) :
    ∃ vy1, ctx1.get? y = some vy1 ∧ vy1.noRc = vy.noRc ∧ vy1.persistent = vy.persistent ∧
      vy1.owned ≤ vy.owned := by
  have hfl := consumeVar_preserves_flags hnd hcv y
  rw [hget] at hfl
  cases hget1 : ctx1.get? y with
  | none => simp [hget1] at hfl
  | some vy1 =>
    rw [hget1] at hfl
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfl
    refine ⟨vy1, rfl, hfl.1, hfl.2.1, ?_⟩
    unfold RcCtx.consumeVar at hcv
    cases hgz : ctx.get? z with
    | none => simp [hgz] at hcv
    | some vz =>
      simp only [hgz] at hcv
      split at hcv
      · cases hcv; rw [hget1] at hget; cases hget; exact Nat.le_refl _
      · split at hcv
        · cases hcv; rw [hget1] at hget; cases hget; exact Nat.le_refl _
        · split at hcv
          · simp at hcv
          · have extract_put : ∀ {u : RcVar} {c : RcCtx},
                (c = ctx.put u ∨ c = (ctx.put u).invalidateChildren z) →
                ∀ v1 ∈ c.vars, v1.id = y → u.id = z → u.owned ≤ vz.owned →
                v1.owned ≤ vy.owned := by
              rintro u c (rfl | rfl) v1 hv1 hvid huz hle
              · rcases (RcCtx.put_mem_iff hnd).mp hv1 with rfl | ⟨hwm, _⟩
                · have heq : vy = vz := by
                    have := (hvid ▸ huz).symm ▸ hget; rw [hgz] at this; cases this; rfl
                  subst heq; exact hle
                · have heq : v1 = vy := rcVar_eq_of_mem_nodup hnd hwm (RcCtx.get?_mem hget).1
                    (hvid.trans (RcCtx.get?_mem hget).2.symm)
                  subst heq; exact Nat.le_refl _
              · obtain ⟨w, hw, hid, _, _, _, how, _⟩ := invalidateChildren_live_back z hv1
                rcases (RcCtx.put_mem_iff hnd).mp hw with rfl | ⟨hwm, _⟩
                · have heq : vy = vz := by
                    have := ((hid.symm.trans hvid) ▸ huz).symm ▸ hget
                    rw [hgz] at this; cases this; rfl
                  subst heq; exact how.symm ▸ hle
                · have heq : w = vy := rcVar_eq_of_mem_nodup hnd hwm (RcCtx.get?_mem hget).1
                    (hid.symm.trans (hvid.trans (RcCtx.get?_mem hget).2.symm))
                  subst heq; exact how ▸ Nat.le_refl _
            have ⟨hm1, hid1⟩ := RcCtx.get?_mem hget1
            split at hcv
            · cases hcv
              exact extract_put (Or.inr rfl) vy1 hm1 hid1 (RcCtx.get?_mem hgz).2 (Nat.sub_le _ _)
            · cases hcv
              exact extract_put (Or.inl rfl) vy1 hm1 hid1 (RcCtx.get?_mem hgz).2 (Nat.sub_le _ _)

private theorem applyArgs_preserves_flags {ctx ctx1 : RcCtx} {as : List LcArg} {bs : List Bool}
    (hnd : (ctx.vars.map RcVar.id).Nodup)
    (happ : ctx.applyArgs as bs = .ok ctx1) {z : Nat} {vz1 : RcVar}
    (hget1 : ctx1.get? z = some vz1) :
    ∃ vz0, ctx.get? z = some vz0 ∧ vz1.noRc = vz0.noRc ∧
      vz1.persistent = vz0.persistent ∧ vz1.owned ≤ vz0.owned := by
  induction as generalizing ctx bs with
  | nil =>
    cases bs with
    | nil =>
      have hce : ctx = ctx1 := by cases happ; rfl
      subst hce; exact ⟨vz1, hget1, rfl, rfl, Nat.le_refl _⟩
    | cons _ _ => simp [RcCtx.applyArgs] at happ
  | cons a rest ih =>
    cases bs with
    | nil => simp [RcCtx.applyArgs] at happ
    | cons b bs' =>
      by_cases hb : b = true
      · subst hb
        change (do let _ ← ctx.checkArgLive a; ctx.applyArgs rest bs') = .ok ctx1 at happ
        cases hchk : ctx.checkArgLive a with
        | error e =>
          rw [hchk] at happ
          change Except.error e = .ok ctx1 at happ
          cases happ
        | ok _ =>
          rw [hchk] at happ
          change ctx.applyArgs rest bs' = .ok ctx1 at happ
          exact ih hnd happ
      · have hbf : b = false := Bool.eq_false_iff.mpr hb
        subst hbf
        change (do let cm ← ctx.consumeArg a; cm.applyArgs rest bs') = .ok ctx1 at happ
        cases a with
        | erased =>
          change ctx.applyArgs rest bs' = .ok ctx1 at happ
          exact ih hnd happ
        | var w =>
          cases hca : ctx.consumeVar w 1 with
          | error e =>
            have hce : ctx.consumeArg (.var w) = .error e := by
              simp [RcCtx.consumeArg, hca]
            rw [hce] at happ
            change Except.error e = .ok ctx1 at happ
            cases happ
          | ok cm =>
            have hca' : ctx.consumeArg (.var w) = .ok cm := by
              simp [RcCtx.consumeArg, hca]
            rw [hca'] at happ
            change cm.applyArgs rest bs' = .ok ctx1 at happ
            have hndm := consumeVar_nodup hnd hca
            obtain ⟨vzm, hgetm, hnrm, hprm, hlem⟩ := ih hndm happ
            cases hgz0 : ctx.get? z with
            | none =>
              exfalso
              rw [consumeVar_none_of_none hnd hca hgz0] at hgetm
              cases hgetm
            | some vz0 =>
              obtain ⟨vzm', hgetm', hnr', hpr', hle'⟩ :=
                consumeVar_preserves_flags_self hnd hca hgz0
              rw [hgetm] at hgetm'; cases hgetm'
              exact ⟨vz0, rfl, hnrm.trans hnr', hprm.trans hpr', Nat.le_trans hlem hle'⟩

private theorem applyArgs_consumeVar_owned_pos {ctx ctx1 : RcCtx} {as : List LcArg}
    {borrows : List Bool} {y : Nat} {vy : RcVar}
    (hnd : (ctx.vars.map RcVar.id).Nodup)
    (happ : ctx.applyArgs as borrows = .ok ctx1)
    (hlen : as.length = borrows.length)
    (hlast_a : as.getLast? = some (.var y)) (hlast_b : borrows.getLast? = some false)
    (hgety : ctx.get? y = some vy) (hnr : vy.noRc = false) (hpr : vy.persistent = false) :
    0 < vy.owned := by
  induction as generalizing ctx borrows vy with
  | nil => simp at hlast_a
  | cons a rest ih =>
    cases borrows with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : rest.length = bs.length := by simpa using hlen
      cases rest with
      | nil =>
        cases bs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast_a hlast_b
          subst hlast_a; subst hlast_b
          change (do let c1 ← ctx.consumeArg (.var y); c1.applyArgs [] []) = .ok ctx1 at happ
          by_cases hlt : vy.owned < 1
          · have herr : ∃ e, ctx.consumeArg (.var y) = .error e := by
              unfold RcCtx.consumeArg RcCtx.consumeVar
              simp only [hgety, hnr, Bool.false_or, hpr, Bool.false_eq_true, ↓reduceIte, hlt]
              exact ⟨_, rfl⟩
            rcases herr with ⟨e, he⟩
            rw [he] at happ
            change Except.error e = .ok ctx1 at happ
            cases happ
          · omega
        | cons _ _ => simp at hlen'
      | cons a2 rest2 =>
        cases bs with
        | nil => simp at hlen'
        | cons b2 bs2 =>
          have ha2 : (a2 :: rest2).getLast? = some (.var y) := by
            simpa [List.getLast?_cons_cons] using hlast_a
          have hb2 : (b2 :: bs2).getLast? = some false := by
            simpa [List.getLast?_cons_cons] using hlast_b
          by_cases hb : b = true
          · subst hb
            change (do let _ ← ctx.checkArgLive a; ctx.applyArgs (a2 :: rest2) (b2 :: bs2)) =
              .ok ctx1 at happ
            cases hchk : ctx.checkArgLive a with
            | error e =>
              rw [hchk] at happ
              change Except.error e = .ok ctx1 at happ
              cases happ
            | ok _ =>
              rw [hchk] at happ
              change ctx.applyArgs (a2 :: rest2) (b2 :: bs2) = .ok ctx1 at happ
              exact ih hnd happ hlen' ha2 hb2 hgety hnr hpr
          · have hbf : b = false := Bool.eq_false_iff.mpr hb
            subst hbf
            change (do let cm ← ctx.consumeArg a; cm.applyArgs (a2 :: rest2) (b2 :: bs2)) =
              .ok ctx1 at happ
            cases a with
            | erased =>
              change ctx.applyArgs (a2 :: rest2) (b2 :: bs2) = .ok ctx1 at happ
              exact ih hnd happ hlen' ha2 hb2 hgety hnr hpr
            | var z =>
              cases hca : ctx.consumeVar z 1 with
              | error e =>
                have hce : ctx.consumeArg (.var z) = .error e := by simp [RcCtx.consumeArg, hca]
                rw [hce] at happ
                change Except.error e = .ok ctx1 at happ
                cases happ
              | ok cm =>
                have hca' : ctx.consumeArg (.var z) = .ok cm := by simp [RcCtx.consumeArg, hca]
                rw [hca'] at happ
                change cm.applyArgs (a2 :: rest2) (b2 :: bs2) = .ok ctx1 at happ
                have hndm := consumeVar_nodup hnd hca
                obtain ⟨vy_m, hget_m, hnr_m, hpr_m, hle_m⟩ :=
                  consumeVar_preserves_flags_self hnd hca hgety
                have hpos_m := ih hndm happ hlen' ha2 hb2 hget_m
                  (by rw [hnr_m]; exact hnr) (by rw [hpr_m]; exact hpr)
                omega

private theorem localHandlesExcept_put_fresh_count_le {vs : List RcVar}
    (hnd : (vs.map RcVar.id).Nodup) {vx : RcVar}
    (hfr : ∀ v ∈ vs, v.id = vx.id → ∀ envH, varHandles envH v = [])
    {envH envH' : HValEnv} (henv : ∀ y, y ≠ vx.id → envH' y = envH y) {tgt : Nat} :
    ∀ a, List.count a
        (((RcCtx.put.go vx vs).filter (·.id != tgt)).map (varHandles envH')).flatten ≤
      List.count a (varHandles envH' vx) +
        List.count a ((vs.filter (·.id != tgt)).map (varHandles envH)).flatten := by
  induction vs with
  | nil =>
    intro a
    have hdef : RcCtx.put.go vx [] = [vx] := rfl
    rw [hdef]
    simp only [List.filter_cons, List.filter_nil, List.map_nil, List.flatten_nil,
      List.count_nil, Nat.add_zero]
    split <;> simp
  | cons hd tl ih =>
    intro a
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hdef : RcCtx.put.go vx (hd :: tl) =
        if (hd.id == vx.id) = true then vx :: tl else hd :: RcCtx.put.go vx tl := rfl
    rw [hdef]
    by_cases heq : hd.id = vx.id
    · have hb : (hd.id == vx.id) = true := by simp [heq]
      simp only [hb, ↓reduceIte]
      have htl_map : (tl.filter (·.id != tgt)).map (varHandles envH') =
          (tl.filter (·.id != tgt)).map (varHandles envH) := by
        apply List.map_congr_left
        intro u hu
        have hu_tl := (List.mem_filter.mp hu).1
        have hne : u.id ≠ vx.id := fun he => hnd.1 (heq ▸ he ▸ List.mem_map.mpr ⟨u, hu_tl, rfl⟩)
        exact varHandles_congr_env (henv u.id hne)
      have hhd0 : varHandles envH hd = [] := hfr hd (.head _) heq envH
      by_cases ht1 : (vx.id != tgt) = true
      · have ht2 : (hd.id != tgt) = true := by rw [heq]; exact ht1
        simp [ht1, ht2, htl_map, hhd0]
      · have h1f : (vx.id != tgt) = false := Bool.eq_false_iff.mpr ht1
        have h2f : (hd.id != tgt) = false := by rw [heq]; exact h1f
        simp [h1f, h2f, htl_map]
    · have hbf : (hd.id == vx.id) = false := by simp [heq]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hih := ih hnd.2 (fun v hv => hfr v (.tail _ hv)) a
      have hhd_eq : varHandles envH' hd = varHandles envH hd :=
        varHandles_congr_env (henv hd.id heq)
      by_cases ht : (hd.id != tgt) = true
      · simp [ht, hhd_eq] at hih ⊢; omega
      · have htf : (hd.id != tgt) = false := Bool.eq_false_iff.mpr ht
        simp [htf] at hih ⊢; exact hih

private theorem cleanVar_bindOwned_default (x : Nat) (ty : LcTy) :
    CleanVar (let noRc := !ty.needsRc;
      { id := x, ty := ty, noRc := noRc,
        persistent := if noRc then false else false,
        owned := if (noRc || false) then 0 else 1,
        excl := if (noRc || false) then false else false,
        resetTok := if (noRc || false) then false else false }) := by
  simpa using cleanVar_bindOwned x ty false false

private theorem list_set_map_incRc_eq {objs : List LcnfObj}
    (hnd : (objs.map LcnfObj.addr).Nodup) {idx : Nat} (hidx : idx < objs.length) :
    objs.set idx (objs[idx].withRc (incRcVal objs[idx].rc)) =
      objs.map fun q => if q.addr = objs[idx].addr then q.withRc (incRcVal q.rc) else q := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hj : j < objs.length := by simpa using hj1
    by_cases hji : j = idx
    · subst hji; simp
    · have hne : objs[j].addr ≠ objs[idx].addr :=
        fun heq => hji (nodup_map_getElem_inj hnd hj hidx heq)
      simp [Ne.symm hji, hne]

private def oobRetTyCompat (ctx : RcCtx) (ty : LcTy) (as : List LcArg) : Bool :=
  match as with
  | a :: rest =>
    match rest with
    | [] =>
      match a with
      | .erased => ty == .tagged
      | .var y => match ctx.get? y with | some vy => vy.ty == ty | none => false
    | _ :: _ => false
  | [] => false

private theorem objRep_valRep_of_nonScalar {pv : PVal} {bv : BitVec 64} {objs : List LcnfObj}
    {srcTy dstTy : LcTy}
    (hsrc_ns : srcTy.isScalar = false) (hdst_ns : dstTy.isScalar = false)
    (hrep : ValRep srcTy pv (Word.i64 bv) objs)
    (hcompat : dstTy = .tobject ∨ srcTy = dstTy) :
    ValRep dstTy pv (Word.i64 bv) objs := by
  unfold ValRep at hrep ⊢
  simp only [hsrc_ns, hdst_ns, Bool.false_eq_true, ↓reduceIte] at hrep ⊢
  rcases hrep with ⟨bvp, hwp, hobj, heven, hodd⟩
  rcases hcompat with rfl | rfl
  · exact ⟨bvp, hwp, hobj, (fun h => LcTy.noConfusion h), (fun h => LcTy.noConfusion h)⟩
  · exact ⟨bvp, hwp, hobj, heven, hodd⟩

private theorem oob_maxObjRc_lt {objs : List LcnfObj} {idx rcr : Nat}
    {o : LcnfObj} {rc' : BitVec 32}
    (hidx : idx < objs.length) (hget_idx : objs[idx] = o) (howf : o.Wf)
    (hrc0 : o.rc = 0#32 → rc' = 0#32)
    (hrcpos : 0 < o.rc.toInt → rc' = o.rc + BitVec.ofNat 32 1)
    (hrcr1 : 1 ≤ rcr) (hlt : Nat.max 1 (maxObjRc objs) + rcr < 2 ^ 31 - 1) :
    Nat.max 1 (maxObjRc (objs.set idx (o.withRc rc'))) + (rcr - 1) < 2 ^ 31 - 1 := by
  by_cases hpos : 0 < o.rc.toInt
  · have hrc_eq : o.withRc rc' = objs[idx].withRc (objs[idx].rc + BitVec.ofNat 32 1) := by
      rw [hget_idx]; simp [hrcpos hpos]
    rw [hrc_eq]; exact maxObjRc_set_inc_lt hidx hrcr1 hlt
  · have h0i : o.rc.toInt = (0#32).toInt := by
      have := howf.2.2.1; simp only [BitVec.toInt_zero]; omega
    have h0 : o.rc = 0#32 := BitVec.eq_of_toInt_eq h0i
    have h0' := hrc0 h0
    have hle := maxObjRc_set_le objs idx (o.withRc rc') (fun _ => by
      rw [hget_idx]; simp [LcnfObj.withRc, h0, h0'])
    have hle2 : Nat.max 1 (maxObjRc (objs.set idx (o.withRc rc'))) ≤
        Nat.max 1 (maxObjRc objs) :=
      Nat.max_le.mpr ⟨Nat.le_max_left 1 _, Nat.le_trans hle (Nat.le_max_right 1 _)⟩
    exact Nat.lt_of_le_of_lt (Nat.add_le_add hle2 (Nat.sub_le rcr 1)) hlt

private theorem oob_handlesRcSound_step {objs objs' : List LcnfObj} {fh fh' : List (BitVec 64)}
    {idx : Nat} {o : LcnfObj} {rc' : BitVec 32} {bv : BitVec 64}
    (hwf_all : ∀ q ∈ objs, q.Wf) (hnodup_objs : (objs.map LcnfObj.addr).Nodup)
    (hsound : HandlesRcSound fh objs) (ho : o ∈ objs) (haddr : o.addr = bv)
    (hidx : idx < objs.length) (hget_idx : objs[idx] = o) (howf : o.Wf)
    (hrc0 : o.rc = 0#32 → rc' = 0#32)
    (hrcpos : 0 < o.rc.toInt → rc'.toNat = o.rc.toNat + 1)
    (hflag : o.rc = 0#32 ↔ rc' = 0#32)
    (hobjs' : objs' = objs.set idx (o.withRc rc'))
    (hmap' : ∀ q ∈ objs, q.Wf → ∃ q' ∈ objs',
      ObjDataEq q q' ∧ (q.rc = 0#32 → q'.rc = 0#32) ∧
      (0 < q.rc.toInt → 0 < q'.rc.toInt) ∧ (q'.rc = 0#32 → q.rc = 0#32))
    (hnpre' : ∀ a, nonPersistRefs objs' a = nonPersistRefs objs a)
    (hcnt_f : ∀ a, List.count a fh' = List.count a fh + (if a = bv then 1 else 0)) :
    HandlesRcSound fh' objs' := by
  have haddr_idx : objs[idx].addr = bv := hget_idx.symm ▸ haddr
  refine ⟨?_, ?_⟩
  · intro p' hp' hp'0 f hf hevf
    rw [hobjs', list_mem_set_iff hidx] at hp'
    have ⟨p, hp, hpcf, hp0⟩ : ∃ p ∈ objs, p.childFields = p'.childFields ∧ p.rc = 0#32 := by
      rcases hp' with rfl | ⟨j, hj, _, hget_j⟩
      · have : rc' = 0#32 := by simpa [LcnfObj.withRc] using hp'0
        exact ⟨o, ho, rfl, hflag.mpr this⟩
      · exact ⟨p', hget_j ▸ List.getElem_mem hj, rfl, hp'0⟩
    rw [← hpcf] at hf
    obtain ⟨q, hq, hqa, hq0⟩ := hsound.1 p hp hp0 f hf hevf
    obtain ⟨q', hq', hqdeq, hq0', _⟩ := hmap' q hq (hwf_all q hq)
    exact ⟨q', hq', hqdeq.1.trans hqa, hq0' hq0⟩
  · intro y' hy' hy'pos
    rw [hnpre' y'.addr]
    rw [hobjs', list_mem_set_iff hidx] at hy'
    rcases hy' with rfl | ⟨j, hj, hjne, hget_j⟩
    · have hy'pos' : 0 < rc'.toInt := by simpa [LcnfObj.withRc] using hy'pos
      have hopos : 0 < o.rc.toInt := by
        by_cases hpos : 0 < o.rc.toInt
        · exact hpos
        · exfalso; have h0i : o.rc.toInt = (0#32).toInt := by
            have := howf.2.2.1; simp only [BitVec.toInt_zero]; omega
          have h0' := hrc0 (BitVec.eq_of_toInt_eq h0i)
          simp [h0'] at hy'pos'
      have hrc_eq : rc'.toNat = o.rc.toNat + 1 := hrcpos hopos
      have hbase := hsound.2 o ho hopos
      have hcnt_y := hcnt_f o.addr
      simp only [LcnfObj.withRc]
      rw [haddr] at hcnt_y hbase ⊢
      simp only [ite_true] at hcnt_y
      rw [hcnt_y, hrc_eq]; omega
    · have hy_mem : y' ∈ objs := hget_j ▸ List.getElem_mem hj
      have hne_bv : y'.addr ≠ bv := fun heq => hjne <|
        nodup_map_getElem_inj hnodup_objs hj hidx (by rw [hget_j, heq, haddr_idx])
      have hbase := hsound.2 y' hy_mem hy'pos
      have hcnt_y := hcnt_f y'.addr
      simp only [hne_bv, ite_false, Nat.add_zero] at hcnt_y
      rw [hcnt_y]; exact hbase

private theorem oob_vars_step {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    {objs' : List LcnfObj} {x y idx : Nat} {ty : LcTy} {vy : RcVar}
    {bv : BitVec 64} {pv : PVal} {o : LcnfObj} {rc' : BitVec 32}
    (hinv : RcInv rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hpcb : ParentChildBacked rf σ.objs) (hfr : binderFreshOwned rf.ctx x = true)
    (hvy_mem : vy ∈ rf.ctx.vars) (hvy_id : vy.id = y) (hlive_y : vy.isLive = true)
    (hns_y : vy.ty.isScalar = false) (hnex_y : vy.excl = false)
    (hhy : rf.envH y = some (vy.ty, Word.i64 bv)) (hvr : ValRep ty pv (Word.i64 bv) σ.objs)
    (hidx : idx < σ.objs.length) (hget_idx : σ.objs[idx] = o) (haddr : o.addr = bv)
    (hobjs' : objs' = σ.objs.set idx (o.withRc rc'))
    (hmap' : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ objs',
      ObjDataEq q q' ∧ (q.rc = 0#32 → q'.rc = 0#32) ∧
      (0 < q.rc.toInt → 0 < q'.rc.toInt) ∧ (q'.rc = 0#32 → q.rc = 0#32))
    (hmap_rc : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ objs',
      q'.addr = q.addr ∧ q'.childFields = q.childFields ∧
      (q.rc = 0#32 → q'.rc = 0#32) ∧ (0 < q.rc.toInt → q'.rc ≠ 0#32))
    {ctx' : RcCtx}
    (hvx_eq : ctx' = rf.ctx.put
      { id := x, ty := ty, noRc := false, persistent := false, owned := 1,
        borrowed := false, parent? := none, excl := false, resetTok := false })
    (hback_frame : ∀ a, Backed σ.objs (frameHandles rf) a →
      Backed objs' (frameHandles
        ⟨ctx', rf.envP.set x pv, rf.envH.set x ty (Word.i64 bv), rf.extH, rf.ghostH⟩) a)
    (hback_ext : ∀ a, Backed σ.objs (rf.extH ++ rf.ghostH) a →
      Backed objs' (rf.extH ++ rf.ghostH) a) :
    let rf' : RcFrame :=
      ⟨ctx', rf.envP.set x pv, rf.envH.set x ty (Word.i64 bv), rf.extH, rf.ghostH⟩
    ∀ u ∈ ctx'.vars, VarInv u rf' objs' := by
  intro rf' u hu hulive
  obtain ⟨hheap, hnodup, hsound, hvars, hsp⟩ := hinv
  have hwf_all := hheap.1.2.1
  let vx : RcVar :=
    { id := x, ty := ty, noRc := false, persistent := false, owned := 1,
      borrowed := false, parent? := none, excl := false, resetTok := false }
  rw [hvx_eq, RcCtx.put_mem_iff hnodup] at hu
  rcases hu with rfl | ⟨hu_mem, hu_ne⟩
  · have hrep' : ValRep vx.ty pv (Word.i64 bv) objs' := by
      refine valRep_mono_pred (P := fun _ => True) (fun q hq hqwf _ => ?_)
        (fun _ _ _ _ _ _ _ => trivial) hvr (fun _ _ _ _ => trivial)
      obtain ⟨q', hq', hdeq, _⟩ := hmap' q hq hqwf
      exact ⟨q', hq', hdeq⟩
    refine ⟨pv, Word.i64 bv, by simp [rf', PValEnv.set], by simp [rf', HValEnv.set],
      hrep', fun _ => ⟨bv, rfl, fun h => by simp at h,
        fun h => by simp at h, fun h => by simp at h,
        fun _ _ h => by simp at h⟩⟩
  · have huid_ne : u.id ≠ x := by simpa [vx] using hu_ne
    obtain ⟨pu, wu, hp, hh, hrep, hnon⟩ := hvars u hu_mem hulive
    have hrep' : ValRep u.ty pu wu objs' := by
      refine valRep_mono_pred (P := fun _ => True) (fun q hq hqwf _ => ?_)
        (fun _ _ _ _ _ _ _ => trivial) hrep (fun _ _ _ _ => trivial)
      obtain ⟨q', hq', hdeq, _⟩ := hmap' q hq hqwf
      exact ⟨q', hq', hdeq⟩
    refine ⟨pu, wu, by simp [rf', PValEnv.set, huid_ne, hp],
      by simp [rf', HValEnv.set, huid_ne, hh], hrep', fun hns => ?_⟩
    obtain ⟨bvu, hwu, hno_u, hpers_u, hex_u, hbor_u⟩ := hnon hns
    refine ⟨bvu, hwu, hno_u, fun hp' hev' => ?_, fun hex' => ?_, fun h1 h2 h3 hevu => ?_⟩
    · obtain ⟨q, hq, hqa, hq0⟩ := hpers_u hp' hev'
      obtain ⟨q', hq', hdeq, h0', _⟩ := hmap' q hq (hwf_all q hq)
      exact ⟨q', hq', hdeq.1.trans hqa, h0' hq0⟩
    · obtain ⟨hxno, hxpers, hxown, hxo⟩ := hex_u hex'
      refine ⟨hxno, hxpers, hxown, fun hevu => ?_⟩
      obtain ⟨o_u, ho_u, ho_ua, ho_urc⟩ := hxo (by simpa [rf', HValEnv.set, huid_ne] using hevu)
      have ho_uwf : o_u.Wf := hwf_all o_u ho_u
      obtain ⟨_, _, _, hlive_ne, _⟩ := excl_disjoint_facts
        ⟨hheap, hnodup, hsound, hvars, hsp⟩ hcl hpo hpcb hu_mem
        hxno hxpers (hcl u hu_mem).2.2.2.2 hxown (hwu ▸ hh) ho_u ho_uwf ho_ua ho_urc
      have hvid_ne : vy.id ≠ u.id := by
        intro h
        have heq_u : vy = u := rcVar_eq_of_mem_nodup hnodup hvy_mem hu_mem h
        rw [← heq_u, hnex_y] at hex'; cases hex'
      have hne_bv : bv ≠ o_u.addr := by
        have := hlive_ne vy hvy_mem hvid_ne hlive_y (by simp [hns_y]) bv (hvy_id ▸ hhy)
        simpa [ho_ua] using this
      obtain ⟨j, hj, hget_j⟩ := obj_mem_idx ho_u
      have hjne : j ≠ idx := fun hjeq => hne_bv (by
        subst hjeq
        exact haddr.symm.trans (congrArg LcnfObj.addr (hget_idx.symm.trans hget_j)))
      refine ⟨o_u, ?_, ho_ua, ho_urc⟩
      rw [hobjs']
      exact (list_mem_set_iff hidx).mpr (Or.inr ⟨j, hj, hjne, hget_j⟩)
    · obtain ⟨hbk1, hbk2⟩ := hbor_u h1 h2 h3 hevu
      refine ⟨hback_frame bvu hbk1, ?_⟩
      cases hpar : u.parent? with
      | none => rw [hpar] at hbk2; exact hback_ext bvu hbk2
      | some p =>
        rw [hpar] at hbk2
        obtain ⟨pv0, hpv_mem, hpv_id, hpv_no, hpv_pers, hpv_pos, hpv_bk⟩ := hbk2
        have hpx : p ≠ x := fun h => binderFreshOwned_parent_ne hfr hu_mem (by rw [hpar, h])
        have hpv_ne : pv0.id ≠ vx.id := by simpa [vx, hpv_id] using hpx
        have hbk' := backed_mono_rc_pos hmap_rc hwf_all (fun _ hr => hr) hpv_bk
        refine ⟨pv0, (by dsimp only [rf']; rw [hvx_eq]
                         exact (RcCtx.put_mem_iff hnodup).mpr (Or.inr ⟨hpv_mem, hpv_ne⟩)),
          hpv_id, hpv_no, hpv_pers, hpv_pos, ?_⟩
        dsimp only [rf']
        simpa [HValEnv.set, hpx] using hbk'

private theorem oob_sharedPred_step {rt : BitVec 64} {rf : RcFrame} {σ : HState}
    {objs' : List LcnfObj} {x y idx : Nat} {ty : LcTy} {vy : RcVar}
    {bv : BitVec 64} {pv : PVal} {o : LcnfObj} {rc' : BitVec 32}
    (hinv : RcInv rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hpcb : ParentChildBacked rf σ.objs) (hfr : binderFreshOwned rf.ctx x = true)
    (hgety : rf.ctx.get? y = some vy) (hlive_y : vy.isLive = true) (hvy_nr : vy.noRc = false)
    (hpers_fact : vy.persistent = true → bv &&& 1#64 = 0#64 →
      ∃ q ∈ σ.objs, q.addr = bv ∧ q.rc = 0#32)
    (hsh_y : ∀ p ∈ rf.ctx.sharedPreds, ∀ vb,
      rf.ctx.get? p.1 = some vb → vb.isLive = true → p.2 = y →
      vy.noRc = true ∨ vy.persistent = true ∨ vy.owned = 0)
    (hhy : rf.envH y = some (vy.ty, Word.i64 bv)) (heven : bv &&& 1#64 = 0#64)
    (hidx : idx < σ.objs.length) (hget_idx : σ.objs[idx] = o) (haddr : o.addr = bv)
    (howf : o.Wf) (hrcpos : 0 < o.rc.toInt → rc'.toNat = o.rc.toNat + 1)
    (hobjs' : objs' = σ.objs.set idx (o.withRc rc'))
    (hnodup_objs' : (objs'.map LcnfObj.addr).Nodup)
    (hmap' : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ objs',
      ObjDataEq q q' ∧ (q.rc = 0#32 → q'.rc = 0#32) ∧
      (0 < q.rc.toInt → 0 < q'.rc.toInt) ∧ (q'.rc = 0#32 → q.rc = 0#32))
    (hnpre' : ∀ a, nonPersistRefs objs' a = nonPersistRefs σ.objs a)
    {ctx' : RcCtx} (hsp_eq : ctx'.sharedPreds = rf.ctx.sharedPreds)
    (hvx_eq : ctx' = rf.ctx.put
      { id := x, ty := ty, noRc := false, persistent := false, owned := 1,
        borrowed := false, parent? := none, excl := false, resetTok := false })
    (hnodup' : (ctx'.vars.map RcVar.id).Nodup)
    (hcnt_f : ∀ a,
      List.count a (frameHandles
        ⟨ctx', rf.envP.set x pv, rf.envH.set x ty (Word.i64 bv), rf.extH, rf.ghostH⟩) =
      List.count a (frameHandles rf) + (if a = bv then 1 else 0)) :
    SharedPredInv
      ⟨ctx', rf.envP.set x pv, rf.envH.set x ty (Word.i64 bv), rf.extH, rf.ghostH⟩ objs' := by
  let rf' : RcFrame :=
    ⟨ctx', rf.envP.set x pv, rf.envH.set x ty (Word.i64 bv), rf.extH, rf.ghostH⟩
  let vx : RcVar :=
    { id := x, ty := ty, noRc := false, persistent := false, owned := 1,
      borrowed := false, parent? := none, excl := false, resetTok := false }
  obtain ⟨hheap, hnodup, hsound, hvars, hsp⟩ := hinv
  have hwf_all := hheap.1.2.1
  have hnodup_objs := hheap.2
  have hvy_id := (RcCtx.get?_mem hgety).2
  have haddr_idx : σ.objs[idx].addr = bv := hget_idx.symm ▸ haddr
  intro p hp vb vs hgb hgs hblive hsno hspers
  have hp_old : p ∈ rf.ctx.sharedPreds := hsp_eq ▸ hp
  have hpreds : p.1 ≠ x ∧ p.2 ≠ x := binderFreshOwned_pred_ne hfr hp_old
  have hgb_old : rf.ctx.get? p.1 = some vb := by
    dsimp only [rf'] at hgb
    rw [hvx_eq, RcCtx.put_get? hnodup, show (p.1 == vx.id) = false by
      simp [vx, hpreds.1]] at hgb
    exact hgb
  have hgs_old : rf.ctx.get? p.2 = some vs := by
    dsimp only [rf'] at hgs
    rw [hvx_eq, RcCtx.put_get? hnodup, show (p.2 == vx.id) = false by
      simp [vx, hpreds.2]] at hgs
    exact hgs
  have hep1 : rf'.envP p.1 = rf.envP p.1 := by simp [rf', PValEnv.set, hpreds.1]
  have heh2 : rf'.envH p.2 = rf.envH p.2 := by simp [rf', HValEnv.set, hpreds.2]
  have hsp_old := hsp p hp_old vb vs hgb_old hgs_old hblive hsno hspers
  refine ⟨fun htag => ?_, fun htag hspos => ?_⟩
  · obtain ⟨bvs, henvs, hevs, hrest⟩ := hsp_old.1 (hep1 ▸ htag)
    refine ⟨bvs, heh2.trans henvs, hevs, fun hspos => ?_⟩
    obtain ⟨hc0, o_s, ho_s, ho_sa, ho_src⟩ := hrest hspos
    have hpy : p.2 ≠ y := by
      intro heq
      have hvs_eq : vs = vy := by rw [heq, hgety] at hgs_old; cases hgs_old; rfl
      rcases hsh_y p hp_old vb hgb_old hblive heq with h1 | h2 | h3
      · rw [← hvs_eq, hsno] at h1; cases h1
      · rw [← hvs_eq, hspers] at h2; cases h2
      · rw [← hvs_eq] at h3; omega
    have hne_bv : bv ≠ bvs := by
      by_cases hyp : vy.persistent = true
      · obtain ⟨q, hq, hqa, hq0⟩ := hpers_fact hyp heven
        intro heq
        have : q = o_s := obj_eq_of_addr_nodup hnodup_objs hq ho_s (by rw [hqa, ho_sa, heq])
        subst this; simp [hq0] at ho_src; omega
      · have hyp_f : vy.persistent = false := Bool.eq_false_iff.mpr hyp
        exact inc_bv_ne_shared_zero ⟨hheap, hnodup, hsound, hvars, hsp⟩ hcl hpo hpcb
          hgety hlive_y hvy_nr hyp_f (hvy_id ▸ hhy) heven hp_old hpy
          hgb_old hgs_old hblive hsno hspers (hep1 ▸ htag) hspos henvs
    have hcnt_ex : List.count bvs (localHandlesExcept ctx' rf'.envH p.2) =
        List.count bvs (localHandlesExcept rf.ctx rf.envH p.2) := by
      have hvs_mem := (RcCtx.get?_mem hgs).1
      have hvs_id := (RcCtx.get?_mem hgs).2
      have hvs0_mem := (RcCtx.get?_mem hgs_old).1
      have hvs0_id := (RcCtx.get?_mem hgs_old).2
      have hperm1 := (localHandles_perm_filter hnodup rf.envH vs hvs0_mem).count_eq bvs
      have hperm2 := (localHandles_perm_filter hnodup' rf'.envH vs hvs_mem).count_eq bvs
      have hvh_vs : varHandles rf'.envH vs = varHandles rf.envH vs :=
        varHandles_congr_env (by dsimp only [rf']; rw [hvs_id]; simp [HValEnv.set, hpreds.2])
      have hfc := hcnt_f bvs
      unfold frameHandles at hfc
      simp only [List.count_append, hne_bv.symm, ↓reduceIte, Nat.add_zero] at hfc
      rw [List.count_append] at hperm1 hperm2
      rw [hvs0_id] at hperm1
      rw [hvs_id] at hperm2
      rw [hperm1, hperm2, hvh_vs] at hfc
      omega
    refine ⟨?_, o_s, ?_, ho_sa, ho_src⟩
    · rw [hnpre' bvs, List.count_append, List.count_append, hcnt_ex]
      rw [List.count_append, List.count_append] at hc0; exact hc0
    · rw [hobjs']
      exact obj_set_mem_of_ne hidx _ ho_s (by rw [ho_sa, haddr_idx]; exact hne_bv.symm)
  · obtain ⟨bvs, henvs, hevs, o_s, ho_s, ho_sa, horc⟩ := hsp_old.2 (hep1 ▸ htag) hspos
    refine ⟨bvs, heh2.trans henvs, hevs, ?_⟩
    obtain ⟨o_s', ho_s', hdeq, h0, _, _⟩ := hmap' o_s ho_s (hwf_all o_s ho_s)
    refine ⟨o_s', ho_s', hdeq.1.trans ho_sa, ?_⟩
    rcases horc with h0eq | hlt
    · exact Or.inl (h0 h0eq)
    · right
      obtain ⟨j, hj, hget_j⟩ := List.getElem_of_mem ho_s
      by_cases hji : j = idx
      · subst j
        have hoeq : o_s = o := hget_j.symm.trans hget_idx
        have hmem_o' : o.withRc rc' ∈ objs' := by
          rw [hobjs']
          have hmem_idx : (σ.objs.set idx (o.withRc rc'))[idx]'(by simp [hidx]) ∈
              σ.objs.set idx (o.withRc rc') := List.getElem_mem (by simp [hidx])
          rwa [List.getElem_set_self] at hmem_idx
        have ho_seq : o_s' = o.withRc rc' :=
          obj_eq_of_addr_nodup hnodup_objs' ho_s' hmem_o' (hdeq.1.trans (by rw [hoeq]; rfl))
        have hopos : 0 < o.rc.toInt := by
          have hne0 : o.rc ≠ 0#32 := fun h0' => by
            rw [hoeq, h0'] at hlt
            change vs.owned < (0#32).toNat at hlt; simp at hlt
          exact rc_toInt_pos_of_ne_zero howf.2.2.1 hne0
        have hrc_eq := hrcpos hopos
        rw [hoeq] at hlt
        rw [ho_seq, LcnfObj.withRc, hrc_eq]; omega
      · have ho_s_eq : o_s' = o_s := by
          apply obj_eq_of_addr_nodup hnodup_objs' ho_s' _ hdeq.1
          rw [hobjs']
          exact (list_mem_set_iff hidx).mpr (Or.inr ⟨j, hj, hji, hget_j⟩)
        rw [ho_s_eq]; exact hlt

private theorem outOfBounds_heap_step_invs {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x y rem wr rcr : Nat} {ty : LcTy}
    {vy : RcVar} {bv : BitVec 64} {pv : PVal}
    (hinv : RcInv rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hep : EntryPres rf0 σ0 rf σ) (hsbp : SharedBoolPreds rf.ctx)
    (hex : ExclCtorHeap rf) (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hres : ResStateInv σ rem wr rcr) (hrcr1 : 1 ≤ rcr)
    (hfr : binderFreshOwned rf.ctx x = true)
    (htynrc : ty.needsRc = true) (_htyns : ty.isScalar = false)
    (hgety : rf.ctx.get? y = some vy) (hlive_y : vy.isLive = true)
    (hns_y : vy.ty.isScalar = false) (hnex_y : vy.excl = false)
    (hsh_y : ∀ p ∈ rf.ctx.sharedPreds, ∀ vb,
      rf.ctx.get? p.1 = some vb → vb.isLive = true → p.2 = y →
      vy.noRc = true ∨ vy.persistent = true ∨ vy.owned = 0)
    (hhy : rf.envH y = some (vy.ty, Word.i64 bv))
    (heven : bv &&& 1#64 = 0#64) (hvr : ValRep ty pv (Word.i64 bv) σ.objs) :
    let objs' :=
      σ.objs.map fun q => if q.addr = bv then q.withRc (incRcVal q.rc) else q
    let σ' : HState := { σ with objs := objs' }
    let ctx' := rf.ctx.bindOwned x ty
    let rf' : RcFrame :=
      ⟨ctx', rf.envP.set x pv, rf.envH.set x ty (Word.i64 bv), rf.extH, rf.ghostH⟩
    RcInv rt rf' σ' ∧ CleanVars ctx' ∧ ParentsOwned ctx' ∧ NoRcCorrect ctx' ∧
      ParentChildBacked rf' σ'.objs ∧ SharedTargetsHeap rf' ∧
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs ∧ EntryPres rf0 σ0 rf' σ' ∧
      SharedBoolVars ctx' ∧ SharedBoolPreds ctx' ∧ ExclCtorHeap rf' ∧
      ShadowOk (sm.filter (·.1 != x)) ctx' (ρP.set x pv) rf'.envP ∧
      ResStateInv σ' rem wr (rcr - 1) := by
  intro objs' σ' ctx' rf'
  obtain ⟨hheap, hnodup, hsound, hvars, hsp⟩ := hinv
  have hwf_all := hheap.1.2.1
  have hnodup_objs := hheap.2
  have hvy_mem := (RcCtx.get?_mem hgety).1
  have hvy_id := (RcCtx.get?_mem hgety).2
  obtain ⟨_, wy, _, hwy_env, hrep_y, hns_facts⟩ := hvars vy hvy_mem hlive_y
  rw [hvy_id, hhy] at hwy_env; cases hwy_env
  obtain ⟨bv_y, hbv_eq, hno_fact, hpers_fact, _, _⟩ := hns_facts (by simp [hns_y])
  have hbv_eq' : bv = bv_y := by simpa [Word.i64] using hbv_eq
  subst hbv_eq'
  have hvy_nr : vy.noRc = false := by
    cases h : vy.noRc
    · rfl
    · exact absurd heven (by simpa using hno_fact h)
  have hvy_obj : ∃ o ∈ σ.objs, o.addr = bv := by
    unfold ValRep at hrep_y
    simp only [hns_y, Bool.false_eq_true, ↓reduceIte] at hrep_y
    rcases hrep_y with ⟨bv0, hweq, hobj0, _⟩
    have : bv = bv0 := by simpa [Word.i64] using hweq
    subst this; exact objRep_even_mem hobj0 heven
  obtain ⟨o, ho, haddr⟩ := hvy_obj
  obtain ⟨idx, hidx, hget_idx⟩ := List.getElem_of_mem ho
  have haddr_idx : σ.objs[idx].addr = bv := hget_idx.symm ▸ haddr
  have howf : o.Wf := hwf_all o ho
  let rc' := incRcVal o.rc
  have hobjs'_eq : objs' = σ.objs.set idx (o.withRc rc') := by
    dsimp only [objs', rc']
    rw [← haddr, ← hget_idx, list_set_map_incRc_eq hnodup_objs hidx]
  have hrc'_props : (o.rc = 0#32 → rc' = 0#32) ∧
      (0 < o.rc.toInt → rc' = o.rc + 1#32 ∧ rc'.toNat = o.rc.toNat + 1 ∧
        rc'.toNat < 2 ^ 31 - 1 ∧ 0 < rc'.toInt) ∧
      0 ≤ rc'.toInt ∧ rc'.toNat < 2 ^ 31 - 1 := by
    by_cases hpos : 0 < o.rc.toInt
    · have ho_le : o.rc.toNat ≤ maxObjRc σ.objs := le_maxObjRc_of_mem ho
      have hmax_le : o.rc.toNat ≤ Nat.max 1 (maxObjRc σ.objs) :=
        Nat.le_trans ho_le (Nat.le_max_right 1 _)
      have hres_rc := hres.2.2
      have hbd1 : o.rc.toNat + 1 < 2 ^ 31 - 1 := by omega
      have ho_lt_bound : o.rc.toNat < 2 ^ 31 - 1 := hheap.1.2.2.2.2 o ho
      have hlt_int : o.rc.toInt < 2147483647 := by
        have := howf.2.2.1; have := (rc_lt_bound_of_toNat ho_lt_bound).2; omega
      have hrc'_def : rc' = o.rc + 1#32 := by
        dsimp only [rc', incRcVal]; rw [ite_eq_left ⟨hpos, hlt_int⟩]
      obtain ⟨heq, hlt⟩ := rc_add_nat_eq hbd1
      obtain ⟨hnn, htoInt⟩ := rc_lt_bound_of_toNat hlt
      have hne0 : o.rc ≠ 0#32 := fun h0 => by simp [h0] at hpos
      have ho_pos : 0 < o.rc.toNat := by
        have := (rc_lt_bound_of_toNat ho_lt_bound).2; omega
      rw [← hrc'_def] at heq hlt hnn htoInt
      exact ⟨fun h0 => absurd h0 hne0, fun _ => ⟨hrc'_def, heq, hlt, by omega⟩, hnn, hlt⟩
    · have h0i : o.rc.toInt = (0#32).toInt := by
        have := howf.2.2.1; simp only [BitVec.toInt_zero]; omega
      have h0 : o.rc = 0#32 := BitVec.eq_of_toInt_eq h0i
      have hrc0 : rc' = 0#32 := by
        dsimp only [rc', incRcVal]; rw [h0]; decide
      refine ⟨fun _ => hrc0, fun hp => absurd hp hpos,
        by rw [hrc0]; decide, by rw [hrc0]; decide⟩
  have hflag : o.rc = 0#32 ↔ rc' = 0#32 := by
    constructor
    · exact hrc'_props.1
    · intro h0
      by_cases hne0 : o.rc = 0#32
      · exact hne0
      · exfalso
        have hpos := rc_toInt_pos_of_ne_zero howf.2.2.1 hne0
        have hpos' := (hrc'_props.2.1 hpos).2.2.2
        simp [h0] at hpos'
  have hσ'_objs : σ'.objs = σ.objs.set idx (o.withRc rc') := hobjs'_eq
  have hidx_flag : σ.objs[idx].rc = 0#32 ↔ rc' = 0#32 := by rw [hget_idx]; exact hflag
  have hidx_pos : 0 < σ.objs[idx].rc.toInt → 0 < rc'.toInt := fun hp => by
    rw [hget_idx] at hp; exact (hrc'_props.2.1 hp).2.2.2
  obtain ⟨hheap', hmap, hnpre_eq⟩ :=
    heapClean_set_withRc hheap hidx hrc'_props.2.2.1 hrc'_props.2.2.2 hidx_flag hidx_pos
  have hheap_σ' : HeapClean rt σ' := by
    have hσ'_set : σ' = { σ with objs := σ.objs.set idx (σ.objs[idx].withRc rc') } := by
      simp [σ', hobjs'_eq, hget_idx]
    rw [hσ'_set]; exact hheap'
  have hmap' : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ σ'.objs,
      ObjDataEq q q' ∧ (q.rc = 0#32 → q'.rc = 0#32) ∧
      (0 < q.rc.toInt → 0 < q'.rc.toInt) ∧ (q'.rc = 0#32 → q.rc = 0#32) := by
    intro q hq hqwf
    obtain ⟨q', hq', hrest⟩ := hmap q hq hqwf
    exact ⟨q', by rw [hσ'_objs, ← hget_idx]; exact hq', hrest⟩
  have hnpre' : ∀ a, nonPersistRefs σ'.objs a = nonPersistRefs σ.objs a := by
    intro a; rw [hσ'_objs, ← hget_idx]; exact hnpre_eq a
  let vx : RcVar :=
    { id := x, ty := ty, noRc := false, persistent := false, owned := 1,
      borrowed := false, parent? := none, excl := false, resetTok := false }
  have hvx_eq : ctx' = rf.ctx.put vx := by
    simp [ctx', RcCtx.bindOwned, show (!ty.needsRc) = false by simp [htynrc], vx]
  have hcv : CleanVar vx := by simpa [vx, show (!ty.needsRc) = false by simp [htynrc]]
    using cleanVar_bindOwned_default x ty
  have hnodup' : (ctx'.vars.map RcVar.id).Nodup := by
    rw [hvx_eq]; exact RcCtx.put_nodup hnodup vx
  have hclean' : CleanVars ctx' := by
    rw [hvx_eq]; exact cleanVars_put hnodup hcl hcv
  have hpo' : ParentsOwned ctx' := parentsOwned_bindOwned hnodup hpo hfr ty false false false
  have hno' : NoRcCorrect ctx' := noRcCorrect_bindOwned hnodup hno x ty false false false
  have hvh_vx : varHandles rf'.envH vx = [bv] := by
    unfold varHandles
    dsimp only [rf', vx]
    rw [show (rf.envH.set x ty (Word.i64 bv)) x = some (ty, Word.i64 bv) by simp [HValEnv.set]]
    p_reduce_opt_match
    rw [show (Word.i64 bv).toBV64? = some bv from rfl]
    p_reduce_opt_match
    rw [ite_eq_right (by decide), ite_eq_left (beq_iff_eq.mpr heven)]
    rfl
  have hotherH : ∀ z, z ≠ x → rf'.envH z = rf.envH z := fun z hz => by
    simp [rf', HValEnv.set, hz]
  have hcnt_f : ∀ a, List.count a (frameHandles rf') =
      List.count a (frameHandles rf) + (if a = bv then 1 else 0) := by
    intro a
    have hperm := localHandles_put_perm hnodup rf'.envH vx
    have hxid : vx.id = x := rfl
    rw [← hvx_eq, hxid, localHandlesExcept_congr_env (ctx := rf.ctx) x hotherH] at hperm
    have hp2 := hperm.trans ((localHandlesExcept_fresh_perm hnodup hfr).append_left _)
    rw [hvh_vx] at hp2
    have hp3 : (frameHandles rf').Perm (bv :: frameHandles rf) := by
      unfold frameHandles
      exact (hp2.append_right rf.extH).append_right rf.ghostH
    rw [hp3.count_eq, List.count_cons]
    by_cases hab : a = bv
    · subst hab; simp only [beq_self_eq_true, ↓reduceIte]
    · rw [ite_eq_right hab, beq_false_of_ne (Ne.symm hab)]
      simp only [Bool.false_eq_true, ↓reduceIte]
  have hsound' : HandlesRcSound (frameHandles rf') σ'.objs :=
    oob_handlesRcSound_step hwf_all hnodup_objs hsound ho haddr hidx hget_idx howf
      hrc'_props.1 (fun hp => (hrc'_props.2.1 hp).2.1) hflag hσ'_objs hmap' hnpre' hcnt_f
  have hmap_rc : ∀ q ∈ σ.objs, q.Wf → ∃ q' ∈ σ'.objs,
      q'.addr = q.addr ∧ q'.childFields = q.childFields ∧
      (q.rc = 0#32 → q'.rc = 0#32) ∧ (0 < q.rc.toInt → q'.rc ≠ 0#32) := by
    intro q hq hqwf
    obtain ⟨q', hq', hdeq, h0, hpos, _⟩ := hmap' q hq hqwf
    exact ⟨q', hq', hdeq.1, objDataEq_childFields hdeq, h0, fun hp h0' => by
      have := hpos hp; simp [h0'] at this⟩
  have hback_frame : ∀ a, Backed σ.objs (frameHandles rf) a →
      Backed σ'.objs (frameHandles rf') a := by
    intro a hb
    refine backed_mono_rc_pos hmap_rc hwf_all (fun r hr => ?_) hb
    have hpos : 0 < List.count r (frameHandles rf) := List.count_pos_iff.mpr hr
    have := hcnt_f r
    exact List.count_pos_iff.mp (by omega)
  have hback_ext : ∀ a, Backed σ.objs (rf.extH ++ rf.ghostH) a →
      Backed σ'.objs (rf'.extH ++ rf'.ghostH) a :=
    fun a hb => backed_mono_rc_pos hmap_rc hwf_all (fun _ hr => hr) hb
  have hvars' : ∀ u ∈ ctx'.vars, VarInv u rf' σ'.objs :=
    oob_vars_step ⟨hheap, hnodup, hsound, hvars, hsp⟩ hcl hpo hpcb hfr hvy_mem hvy_id
      hlive_y hns_y hnex_y hhy hvr hidx hget_idx haddr hσ'_objs hmap' hmap_rc
      hvx_eq hback_frame hback_ext
  have hsp' : SharedPredInv rf' σ'.objs :=
    oob_sharedPred_step ⟨hheap, hnodup, hsound, hvars, hsp⟩ hcl hpo hpcb hfr hgety hlive_y
      hvy_nr hpers_fact hsh_y hhy heven hidx hget_idx haddr howf
      (fun hp => (hrc'_props.2.1 hp).2.1) hσ'_objs hheap_σ'.2 hmap' hnpre'
      (by simp [ctx', RcCtx.bindOwned, RcCtx.put]) hvx_eq hnodup' hcnt_f
  have hpcb' : ParentChildBacked rf' σ'.objs := by
    intro u hu hulive huno hupers hubor q hpar bvu henvu hevu
    dsimp only [rf'] at hu
    rw [hvx_eq, RcCtx.put_mem_iff hnodup] at hu
    rcases hu with rfl | ⟨hu_mem, hu_ne⟩
    · simp [vx] at hubor
    · have huid_ne : u.id ≠ x := by simpa [vx] using hu_ne
      have henvu0 : rf.envH u.id = some (u.ty, Word.i64 bvu) := by
        simpa [rf', HValEnv.set, huid_ne] using henvu
      rcases hpcb u hu_mem hulive huno hupers hubor q hpar bvu henvu0 hevu with hext | hch
      · exact Or.inl (hback_ext bvu hext)
      · right
        obtain ⟨wp, o_p, hwp_env, hqaddr, ho_p, o_mid, hom_m, hreach_mid, hcf⟩ := hch
        have hqx : q ≠ x := fun h => binderFreshOwned_parent_ne hfr hu_mem (by rw [hpar, h])
        obtain ⟨o_p', ho_p', hdeq, _⟩ := hmap' o_p ho_p (hwf_all o_p ho_p)
        obtain ⟨o_mid', hom'm, hdeq_m, _⟩ := hmap' o_mid hom_m (hwf_all o_mid hom_m)
        have hreach' := nonPersistReach_mono_rc_pos hmap_rc hwf_all hreach_mid
        exact ⟨wp, o_p', by simpa [rf', HValEnv.set, hqx] using hwp_env,
          hdeq.1.symm ▸ hqaddr, ho_p', o_mid', hom'm, by rw [hdeq.1, hdeq_m.1]; exact hreach',
          by simpa [objDataEq_childFields hdeq_m] using hcf⟩
  have hsth' : SharedTargetsHeap rf' := by
    change SharedTargetsHeap ⟨ctx', _, _, _, _⟩; rw [hvx_eq]
    exact sharedTargetsHeap_put_fresh hnodup hsth hfr (v := vx) rfl (fun p hp => hp)
  have hhih' : HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs := by
    intro a ha
    obtain ⟨q, hq, hqa⟩ := hhih a ha
    obtain ⟨q', hq', hdeq, _⟩ := hmap' q hq (hwf_all q hq)
    exact ⟨q', hq', hdeq.1.trans hqa⟩
  have hhs_step : HeapStepRel (rf0.extH ++ rf0.ghostH) σ σ' := by
    refine ⟨by dsimp only [σ']; simp [RtC0State.PreservesCallMeta], rfl, rfl,
      fun q hq hqwf _ => ?_, fun a hb => ?_⟩
    · obtain ⟨q', hq', hdeq, h0, hpos, _⟩ := hmap' q hq hqwf
      exact ⟨q', hq', hdeq, h0, hpos⟩
    · exact backed_mono_rc_pos hmap_rc hwf_all (fun _ hr => hr) hb
  have hep' : EntryPres rf0 σ0 rf' σ' := by
    have hmem_set : ∀ q ∈ σ.objs, q.addr ≠ bv → q ∈ σ'.objs := by
      intro q hq hqne; rw [hσ'_objs]
      exact obj_set_mem_of_ne hidx _ hq (haddr_idx ▸ hqne)
    change EntryPres rf0 σ0 ⟨ctx', _, _, _, _⟩ σ'; rw [hvx_eq]
    exact entryPres_avoid hep hhs_step rfl rfl hmem_set (fun a _ => hnpre' a)
      (fun a hiso _ u hu hulive huns w hw => by
        rw [RcCtx.put_mem_iff hnodup] at hu
        rcases hu with rfl | ⟨hu_mem, hu_ne⟩
        · have heq_w : w = Word.i64 bv := by simpa [HValEnv.set, vx] using hw.symm
          subst heq_w
          intro hbw; dsimp only [Word.toBV64?, Word.i64] at hbw; cases hbw
          exact hiso.1 vy hvy_mem hlive_y (by simp [hns_y]) (Word.i64 bv) (hvy_id ▸ hhy) rfl
        · have huid_ne : u.id ≠ x := by simpa [vx] using hu_ne
          exact hiso.1 u hu_mem hulive huns w (by simpa [HValEnv.set, huid_ne] using hw))
      (fun a hiso heq => hiso.1 vy hvy_mem hlive_y (by simp [hns_y]) (Word.i64 bv)
        (hvy_id ▸ hhy) (by subst heq; rfl))
  have hsbp' : SharedBoolPreds ctx' := hvx_eq ▸
    sharedBoolPreds_put_fresh hnodup hsbp (fun p hp => (binderFreshOwned_mem_false hfr p hp).1)
  have hsbv' := sharedBoolPreds_vars hsbp'
  have hexcl' : ExclCtorHeap rf' := by
    change ExclCtorHeap ⟨ctx', _, _, _, _⟩; rw [hvx_eq]
    exact exclCtorHeap_put_nonExcl hnodup hex (vx := vx) rfl (by simp [vx])
  have hshd' : ShadowOk (sm.filter (·.1 != x)) ctx' (ρP.set x pv) rf'.envP := by
    change ShadowOk _ ctx' (ρP.set x pv) (rf.envP.set x pv); rw [hvx_eq]
    exact shadowOk_put_same hnodup hsh (vx := vx) rfl (pv := pv)
  have hres' : ResStateInv σ' rem wr (rcr - 1) :=
    ⟨hres.1, by simp [σ', hobjs'_eq, hres.2.1],
      hσ'_objs ▸ oob_maxObjRc_lt hidx hget_idx howf hrc'_props.1
        (fun h => (hrc'_props.2.1 h).1) hrcr1 hres.2.2⟩
  exact ⟨⟨hheap_σ', hnodup', hsound', hvars', hsp'⟩, hclean', hpo', hno', hpcb', hsth', hhih',
    hep', hsbv', hsbp', hexcl', hshd', hres'⟩

private theorem propagateMark_step_invs {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState}
    {sm : List (Nat × Nat × List Bool)} {ρP : PValEnv} {x y : Nat} {ty : LcTy}
    {as : List LcArg} {borrows : List Bool} {ctx1 : RcCtx} {vy : RcVar} {bv : BitVec 64}
    {pv : PVal}
    (hrc : RcInv rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hep : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx) (hsbp : SharedBoolPreds rf.ctx)
    (hex : ExclCtorHeap rf) (hsh : ShadowOk sm rf.ctx ρP rf.envP)
    (hfr : binderFreshOwned rf.ctx x = true)
    (happ : rf.ctx.applyArgs as borrows = .ok ctx1)
    (hnost : argsNoSharedTarget rf.ctx as borrows = true)
    (htynrc : ty.needsRc = true)
    (hgety : rf.ctx.get? y = some vy) (hlive_y : vy.isLive = true)
    (hns_y : ¬vy.ty.isScalar = true)
    (hlen : as.length = borrows.length)
    (hlast_a : as.getLast? = some (.var y)) (hlast_b : borrows.getLast? = some false)
    (hhy : rf.envH y = some (vy.ty, Word.i64 bv))
    (heven : bv &&& 1#64 = 0#64)
    (hvr : ValRep ty pv (Word.i64 bv) σ.objs) :
    let ctx' := ctx1.bindOwned x ty
    let rf' : RcFrame :=
      ⟨ctx', rf.envP.set x pv, rf.envH.set x ty (Word.i64 bv), rf.extH, rf.ghostH⟩
    RcInv rt rf' σ ∧ CleanVars ctx' ∧ ParentsOwned ctx' ∧ NoRcCorrect ctx' ∧
      ParentChildBacked rf' σ.objs ∧ SharedTargetsHeap rf' ∧
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ.objs ∧ EntryPres rf0 σ0 rf' σ ∧
      SharedBoolVars ctx' ∧ SharedBoolPreds ctx' ∧ ExclCtorHeap rf' ∧
      ShadowOk (sm.filter (·.1 != x)) ctx' (ρP.set x pv) rf'.envP := by
  have rc1 := rcInv_applyArgs_step hrc hcl hpo happ hnost
  rcases rc1 with ⟨hperm, hrc1, hcl1, hpo1⟩
  have hnd1 := applyArgs_nodup hrc.2.1 happ
  have hfr1 := binderFreshOwned_applyArgs hrc.2.1 hcl happ hfr
  let rf1 : RcFrame := { rf with ctx := ctx1 }
  let vx : RcVar :=
    let noRc := !ty.needsRc
    ⟨x, ty, noRc, if noRc then false else false, if (noRc || false) then 0 else 1,
      false, none, if (noRc || false) then false else false,
      if (noRc || false) then false else false⟩
  let ctx' := ctx1.bindOwned x ty
  let rf' : RcFrame :=
    ⟨ctx', rf.envP.set x pv, rf.envH.set x ty (Word.i64 bv), rf.extH, rf.ghostH⟩
  have hvy_nr : vy.noRc = false := by
    obtain ⟨_, _, _, hvy_h, _, hvy_ns⟩ := hrc.2.2.2.1 vy (RcCtx.get?_mem hgety).1 hlive_y
    obtain ⟨bv0, hbw0, hnr0, _⟩ := hvy_ns hns_y
    rw [(RcCtx.get?_mem hgety).2, hhy] at hvy_h
    cases hvy_h
    have hbv_eq : bv = bv0 := by simpa [Word.i64] using hbw0
    subst hbv_eq
    cases h : vy.noRc
    · rfl
    · exact absurd heven (hnr0 h)
  have hvx_vh : varHandles rf'.envH vx = [bv] := by
    have hno : (!ty.needsRc) = false := by rw [htynrc]; rfl
    have hvx_eq : vx = ⟨x, ty, false, false, 1, false, none, false, false⟩ := by
      dsimp only [vx]; rw [hno]; rfl
    refine (congrArg (varHandles rf'.envH) hvx_eq).trans ?_
    unfold varHandles
    dsimp only [rf']
    rw [show (rf.envH.set x ty (Word.i64 bv)) x = some (ty, Word.i64 bv) by simp [HValEnv.set]]
    p_reduce_opt_match
    rw [show (Word.i64 bv).toBV64? = some bv from rfl]
    p_reduce_opt_match
    rw [ite_eq_right (by decide), ite_eq_left (beq_iff_eq.mpr heven)]
    rfl
  have hvi_x : VarInv vx rf' σ.objs := by
    intro _
    refine ⟨pv, Word.i64 bv, by simp [vx, rf', PValEnv.set], by simp [vx, rf', HValEnv.set],
      hvr, fun _ => ?_⟩
    refine ⟨bv, rfl, fun h => by simp [vx, htynrc] at h, fun h => by simp [vx] at h,
      fun h => by simp [vx] at h, fun _ _ h => by simp [vx] at h⟩
  have hhrs : HandlesRcSound
      (varHandles rf'.envH vx ++ localHandles ctx1 rf.envH ++ rf.extH ++ rf.ghostH) σ.objs := by
    rw [hvx_vh]
    by_cases hpr : vy.persistent = true
    · obtain ⟨_, _, _, hvy_h, _, hvy_ns⟩ := hrc.2.2.2.1 vy (RcCtx.get?_mem hgety).1 hlive_y
      obtain ⟨bv0, hbw0, _, hpr0, _⟩ := hvy_ns hns_y
      rw [(RcCtx.get?_mem hgety).2, hhy] at hvy_h
      cases hvy_h
      have hbv_eq : bv = bv0 := by simpa [Word.i64] using hbw0
      subst hbv_eq
      obtain ⟨o0, ho0, ha0, hrc0⟩ := hpr0 hpr heven
      refine ⟨hrc1.2.2.1.1, fun q hq hpos => ?_⟩
      have hne : q.addr ≠ bv := by
        intro heq
        have hqe := obj_addr_inj_nodup hrc.1.2 hq ho0 (heq.trans ha0.symm)
        subst hqe; simp [hrc0] at hpos
      have hc0 := hrc1.2.2.1.2 q hq hpos
      simpa [frameHandles, rf1, List.count_cons, List.count_append, hne.symm] using hc0
    · have hpr_f : vy.persistent = false := Bool.eq_false_iff.mpr hpr
      have howned_y :=
        applyArgs_consumeVar_owned_pos hrc.2.1 happ hlen hlast_a hlast_b hgety hvy_nr hpr_f
      have hcv : bv ∈ consumeVarHandles rf y 1 := by
        unfold consumeVarHandles
        rw [hgety]; p_reduce_opt_match
        rw [hvy_nr, hpr_f, ite_eq_right (by decide), hhy]
        p_reduce_opt_match
        rw [show (Word.i64 bv).toBV64? = some bv from rfl]
        p_reduce_opt_match
        rw [ite_eq_left (beq_iff_eq.mpr heven)]
        exact List.mem_cons_self
      have hm_app := mem_applyArgsHandles_of_getLast hlen hlast_a hlast_b hcv
      have hle_cnt : ∀ a, List.count a ([bv] ++ localHandles ctx1 rf.envH) ≤
          List.count a (localHandles rf.ctx rf.envH) := by
        intro a
        rw [hperm.count_eq]
        simpa using count_cons_le_add bv (localHandles ctx1 rf.envH)
          (applyArgsHandles rf as borrows) hm_app a
      refine ⟨hrc.2.2.1.1, fun q hq hpos => ?_⟩
      have hc := hrc.2.2.1.2 q hq hpos
      have hle_q := hle_cnt q.addr
      rw [List.count_append] at hle_q
      simp only [frameHandles, List.count_append] at hc ⊢
      omega
  have hbk_f : ∀ a, Backed σ.objs (frameHandles rf1) a → Backed σ.objs (frameHandles rf') a := by
    intro a ha
    rcases ha with h0 | ⟨r, hr, hreach⟩
    · exact Or.inl h0
    · refine Or.inr ⟨r, ?_, hreach⟩
      simp only [frameHandles, rf1, rf', List.mem_append] at hr ⊢
      rcases hr with (hrl | hre) | hrg
      · left; left
        unfold localHandles at hrl ⊢
        rw [List.mem_flatten] at hrl ⊢
        rcases hrl with ⟨vh, hvh_m, hr_vh⟩
        rcases List.mem_map.mp hvh_m with ⟨u, hu, rfl⟩
        have hne_u : u.id ≠ x := by
          intro heq
          have hempty := binderFresh_varHandles_empty hnd1 (envH := rf.envH) hfr1 u hu heq
          rw [hempty] at hr_vh; cases hr_vh
        have hgetu' : ctx'.get? u.id = some u := by
          change (ctx1.bindOwned x ty).get? u.id = some u
          rw [get?_bindOwned_ne ctx1 hnd1 hne_u]
          exact get?_of_mem_nodup hnd1 hu
        refine ⟨varHandles rf'.envH u, List.mem_map.mpr ⟨u, (RcCtx.get?_mem hgetu').1, rfl⟩, ?_⟩
        rw [varHandles_congr_env (envH := rf.envH)
          (by dsimp only [rf']; simp [HValEnv.set, hne_u])]
        exact hr_vh
      · left; right; exact hre
      · right; exact hrg
  have hspi : SharedPredInv rf' σ.objs := by
    intro p hp vb vt hgb hgt hlv htnr htpr
    have hp1 : p ∈ ctx1.sharedPreds := hp
    have hfr_p : p.1 ≠ x ∧ p.2 ≠ x := binderFreshOwned_pred_ne hfr1 hp1
    have hgb1 : ctx1.get? p.1 = some vb := by
      change (ctx1.bindOwned x ty).get? p.1 = some vb at hgb
      rwa [get?_bindOwned_ne ctx1 hnd1 hfr_p.1] at hgb
    have hgt1 : ctx1.get? p.2 = some vt := by
      change (ctx1.bindOwned x ty).get? p.2 = some vt at hgt
      rwa [get?_bindOwned_ne ctx1 hnd1 hfr_p.2] at hgt
    have hspi1 := hrc1.2.2.2.2 p hp1 vb vt hgb1 hgt1 hlv htnr htpr
    dsimp only [rf']
    simp only [PValEnv.set, HValEnv.set, hfr_p.1, hfr_p.2, ↓reduceIte]
    refine ⟨fun htag0 => ?_, hspi1.2⟩
    obtain ⟨bvt, hh_t, hev_t, hrest_t⟩ := hspi1.1 htag0
    refine ⟨bvt, hh_t, hev_t, fun ho => ?_⟩
    obtain ⟨hcnt0, o_t, ho_t, ha_t, hrc_t⟩ := hrest_t ho
    refine ⟨?_, o_t, ho_t, ha_t, hrc_t⟩
    have hne_bv : bv ≠ bvt := by
      intro heq; subst heq
      by_cases hpr : vy.persistent = true
      · obtain ⟨_, _, _, hvy_h, _, hvy_ns⟩ := hrc.2.2.2.1 vy (RcCtx.get?_mem hgety).1 hlive_y
        obtain ⟨bv0, hbw0, _, hpr0, _⟩ := hvy_ns hns_y
        rw [(RcCtx.get?_mem hgety).2, hhy] at hvy_h
        cases hvy_h
        have hbv_eq : bv = bv0 := by simpa [Word.i64] using hbw0
        subst hbv_eq
        obtain ⟨o0, ho0, ha0, hrc0⟩ := hpr0 hpr heven
        have heqo := obj_addr_inj_nodup hrc.1.2 ho0 ho_t (ha0.trans ha_t.symm)
        subst heqo; simp [hrc0] at hrc_t; omega
      · have hpr_f : vy.persistent = false := Bool.eq_false_iff.mpr hpr
        have howned_y :=
          applyArgs_consumeVar_owned_pos hrc.2.1 happ hlen hlast_a hlast_b hgety hvy_nr hpr_f
        have hp0 : p ∈ rf.ctx.sharedPreds := (applyArgs_ctx_props hrc.2.1 happ).2.1 p hp1
        have hne_yt : y ≠ p.2 := by
          unfold argsNoSharedTarget at hnost
          simp only [List.all_eq_true] at hnost
          have hmem_zip : ((.var y : LcArg), false) ∈ as.zip borrows :=
            mem_zip_of_getLast? hlen hlast_a hlast_b
          have hnost_y := hnost ((.var y : LcArg), false) hmem_zip
          simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, bne_iff_ne] at hnost_y
          exact Ne.symm (hnost_y p hp0)
        obtain ⟨vb0, hgb0, hlb0, _⟩ := applyArgs_get?_live_back hrc.2.1 hcl happ p.1 hgb1 hlv
        obtain ⟨vt0, hgt0, nr_t0, pr_t0, o_le0⟩ := applyArgs_preserves_flags hrc.2.1 happ hgt1
        have hspi0 := hrc.2.2.2.2 p hp0 vb0 vt0 hgb0 hgt0 hlb0
          (by rw [← nr_t0]; exact htnr) (by rw [← pr_t0]; exact htpr)
        obtain ⟨bvt', hh0', _, hrest0⟩ := hspi0.1 htag0
        obtain ⟨hcnt_rf0, _⟩ := hrest0 (by omega)
        dsimp only [rf1] at hh_t
        rw [hh_t] at hh0'
        have hbv_eq : Word.i64 bv = Word.i64 bvt' := congrArg Prod.snd (Option.some.inj hh0')
        have hbv_t : bvt' = bv := by simpa [Word.i64] using hbv_eq.symm
        rw [hbv_t] at hcnt_rf0
        have hvy_vh : bv ∈ varHandles rf.envH vy :=
          varHandles_mem_of_owned hvy_nr hpr_f (hcl vy (RcCtx.get?_mem hgety).1).2.2.2.2
            howned_y ⟨(vy.ty, Word.i64 bv), by rw [(RcCtx.get?_mem hgety).2]; exact hhy, rfl⟩
            heven
        have hmem_loc : bv ∈ localHandlesExcept rf.ctx rf.envH p.2 := by
          unfold localHandlesExcept
          rw [List.mem_flatten]
          refine ⟨varHandles rf.envH vy, List.mem_map.mpr ⟨vy, ?_, rfl⟩, hvy_vh⟩
          rw [List.mem_filter]
          exact ⟨(RcCtx.get?_mem hgety).1, by simp [(RcCtx.get?_mem hgety).2, hne_yt]⟩
        have hpos_cnt :
            0 < List.count bv (localHandlesExcept rf.ctx rf.envH p.2 ++ rf.extH ++ rf.ghostH) :=
          List.count_pos_iff.mpr
            (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hmem_loc))))
        omega
    have hcnt_le : List.count bvt (localHandlesExcept ctx' rf'.envH p.2) ≤
        List.count bvt (varHandles rf'.envH vx) +
          List.count bvt (localHandlesExcept ctx1 rf.envH p.2) :=
      localHandlesExcept_put_fresh_count_le hnd1 (vx := vx)
        (fun v hv hid e =>
          binderFresh_varHandles_empty hnd1 (envH := e) hfr1 v hv (by simpa [vx] using hid))
        (envH := rf.envH) (envH' := rf'.envH)
        (fun z hz => by
          dsimp only [rf']; simp [HValEnv.set, show z ≠ x from by simpa [vx] using hz])
        (tgt := p.2) bvt
    have hcnt_vx : List.count bvt (varHandles rf'.envH vx) = 0 := by
      rw [hvx_vh]
      simp [List.count_eq_zero, Ne.symm hne_bv]
    rw [hcnt_vx, Nat.zero_add] at hcnt_le
    dsimp only [rf'] at hcnt_le
    simp only [List.count_append] at hcnt0 hcnt_le ⊢
    omega
  have hrci := rcInv_put_fresh hrc1 hcl1 hfr1 rfl (cleanVar_bindOwned_default x ty) hrc.1
    (fun o ho hwf => ⟨o, ho, objDataEq_refl o hwf, rfl⟩) hvi_x hhrs hbk_f (fun _ h => h) hspi
  refine ⟨hrci.1, hrci.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu p hp
    have hgetu := get?_of_mem_nodup hrci.1.2.1 hu
    have hne : u.id ≠ x := by
      intro heq
      have hgetx : (ctx1.bindOwned x ty).get? x = some u := by
        change (ctx1.bindOwned x ty).get? u.id = some u at hgetu
        rwa [heq] at hgetu
      dsimp only [RcCtx.bindOwned] at hgetx
      rw [get?_put_self ctx1 hnd1 _] at hgetx
      cases hgetx; simp at hp
    change (ctx1.bindOwned x ty).get? u.id = some u at hgetu
    rw [get?_bindOwned_ne ctx1 hnd1 hne] at hgetu
    obtain ⟨vp, hvpm, hidvp, hnrp, hprp, hovp, hbrp⟩ := hpo1 u (RcCtx.get?_mem hgetu).1 p hp
    have hnep : p ≠ x := fun heq =>
      binderFreshOwned_parent_ne hfr1 (RcCtx.get?_mem hgetu).1 (heq ▸ hp)
    have hgetvp' := get?_of_mem_nodup hnd1 hvpm
    rw [hidvp] at hgetvp'
    have hgetvp'' : (ctx1.bindOwned x ty).get? p = some vp := by
      rw [get?_bindOwned_ne ctx1 hnd1 hnep]; exact hgetvp'
    exact ⟨vp, (RcCtx.get?_mem hgetvp'').1, hidvp, hnrp, hprp, hovp, hbrp⟩
  · exact noRcCorrect_bindOwned hnd1 (noRcCorrect_applyArgs hrc.2.1 hno as borrows happ)
      x ty false false false
  · have hpcb1 := parentChildBacked_applyArgs hrc.2.1 hcl happ hpcb
    intro u hu hlive hunr hupr hubr p hp bv0 hb0 hev0
    have hgetu := get?_of_mem_nodup hrci.1.2.1 hu
    have hne : u.id ≠ x := by
      intro heq
      have hgetx : (ctx1.bindOwned x ty).get? x = some u := by
        change (ctx1.bindOwned x ty).get? u.id = some u at hgetu
        rwa [heq] at hgetu
      dsimp only [RcCtx.bindOwned] at hgetx
      rw [get?_put_self ctx1 hnd1 _] at hgetx
      cases hgetx; simp at hubr
    change (ctx1.bindOwned x ty).get? u.id = some u at hgetu
    rw [get?_bindOwned_ne ctx1 hnd1 hne] at hgetu
    have hnep : p ≠ x := fun heq =>
      binderFreshOwned_parent_ne hfr1 (RcCtx.get?_mem hgetu).1 (heq ▸ hp)
    simp only [HValEnv.set, hne, ↓reduceIte] at hb0
    have hres0 := hpcb1 u (RcCtx.get?_mem hgetu).1 hlive hunr hupr hubr p hp bv0 hb0 hev0
    simpa [HValEnv.set, hnep] using hres0
  · exact sharedTargetsHeap_applyArgs_bindOwned hrc.2.1 hcl hsth happ hfr
  · simpa [rf'] using hhih
  · have hep1 := entryPres_applyArgs hrc.2.1 hcl happ hep
    refine ⟨hep1.1, fun a ha hiso => ?_, hep1.2.2.1, hep1.2.2.2⟩
    obtain ⟨hiso_rf, _⟩ := hep.2.1 a ha hiso
    obtain ⟨hiso1, hobj1⟩ := hep1.2.1 a ha hiso
    refine ⟨⟨fun u hu hlive hns w hw => ?_, hiso1.2.1, hiso1.2.2⟩, hobj1⟩
    by_cases heq : u.id = x
    · simp only [HValEnv.set, heq, ↓reduceIte] at hw
      cases hw
      exact hiso_rf.1 vy (RcCtx.get?_mem hgety).1 hlive_y (by simp [hns_y])
        (Word.i64 bv) (by rw [(RcCtx.get?_mem hgety).2]; exact hhy)
    · have hgetu := get?_of_mem_nodup hrci.1.2.1 hu
      change (ctx1.bindOwned x ty).get? u.id = some u at hgetu
      rw [get?_bindOwned_ne ctx1 hnd1 heq] at hgetu
      simp only [HValEnv.set, heq, ↓reduceIte] at hw
      exact hiso1.1 u (RcCtx.get?_mem hgetu).1 hlive hns w hw
  · exact (sharedBool_applyArgs_bindOwned hrc.2.1 hsbv hsbp happ hfr ty).1
  · exact (sharedBool_applyArgs_bindOwned hrc.2.1 hsbv hsbp happ hfr ty).2
  · exact exclCtorHeap_applyArgs_bindOwned (x := x) (ty := ty) (pv := pv) (w := Word.i64 bv)
      hrc.2.1 hex happ
  · exact shadowOk_applyArgs_bindOwned (x := x) (ty := ty) (pv := pv) hrc.2.1 hsh happ

private theorem propagateMark_sig_args {ctx : RcCtx} {f : String} {as : List LcArg}
    {borrows : List Bool}
    (hpw : perceusPrimWf f as.length = true)
    (hsig : primRcSig f as.length = some (borrows, .owned))
    (hpaw : perceusPrimArgsWf ctx f as = true)
    (hpm : (f == "Array.propagateMark" || f == "ByteArray.propagateMark" ||
        f == "String.propagateMark") = true) :
    borrows.getLast? = some false ∧
      (as.all fun a => match a with
        | .erased => true
        | .var x => match ctx.get? x with
          | some v => !v.ty.isScalar | none => false) = true := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hpm
  rcases hpm with (rfl | rfl) | rfl
  · have hsp : splitDot "Array.propagateMark" = ["Array", "propagateMark"] := rfl
    have has4 : as.length = 4 := by
      unfold perceusPrimWf perceusPrimWf.match_15 perceusPrimWf.match_3 at hpw
      rw [hsp] at hpw; try dsimp only at hpw
      repeat (first | rw [dite_eq_left rfl] at hpw | rw [dite_eq_right (by decide)] at hpw)
      by_cases h4 : as.length = 4
      · exact h4
      · rw [dite_eq_right h4] at hpw; cases hpw
    have hbr : borrows = [true, true, true, false] := by
      unfold primRcSig primRcSig.match_21 primRcSig.match_13 at hsig
      rw [hsp, has4] at hsig; try dsimp only at hsig
      repeat (first | rw [dite_eq_left rfl] at hsig | rw [dite_eq_right (by decide)] at hsig)
      cases hsig; rfl
    subst hbr
    rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | tl⟩⟩⟩⟩ <;> simp at has4
    unfold perceusPrimArgsWf at hpaw; rw [hsp] at hpaw; dsimp only [uintWidth?] at hpaw
    exact ⟨rfl, hpaw⟩
  · have hsp : splitDot "ByteArray.propagateMark" = ["ByteArray", "propagateMark"] := rfl
    have has2 : as.length = 2 := by
      unfold perceusPrimWf perceusPrimWf.match_15 perceusPrimWf.match_5 at hpw
      rw [hsp] at hpw; try dsimp only at hpw
      repeat (first | rw [dite_eq_left rfl] at hpw | rw [dite_eq_right (by decide)] at hpw)
      by_cases h2 : as.length = 2
      · exact h2
      · rw [dite_eq_right h2] at hpw; cases hpw
    have hbr : borrows = [true, false] := by
      unfold primRcSig primRcSig.match_21 primRcSig.match_15 at hsig
      rw [hsp, has2] at hsig; try dsimp only at hsig
      repeat (first | rw [dite_eq_left rfl] at hsig | rw [dite_eq_right (by decide)] at hsig)
      cases hsig; rfl
    subst hbr
    rcases as with _ | ⟨a0, _ | ⟨a1, _ | tl⟩⟩ <;> simp at has2
    unfold perceusPrimArgsWf at hpaw; rw [hsp] at hpaw; dsimp only [uintWidth?] at hpaw
    exact ⟨rfl, hpaw⟩
  · have hsp : splitDot "String.propagateMark" = ["String", "propagateMark"] := rfl
    have has2 : as.length = 2 := by
      unfold perceusPrimWf perceusPrimWf.match_15 perceusPrimWf.match_7 at hpw
      rw [hsp] at hpw; try dsimp only at hpw
      repeat (first | rw [dite_eq_left rfl] at hpw | rw [dite_eq_right (by decide)] at hpw)
      by_cases h2 : as.length = 2
      · exact h2
      · rw [dite_eq_right h2] at hpw; cases hpw
    have hbr : borrows = [true, false] := by
      unfold primRcSig primRcSig.match_21 primRcSig.match_11 at hsig
      rw [hsp, has2] at hsig; try dsimp only at hsig
      repeat (first | rw [dite_eq_left rfl] at hsig | rw [dite_eq_right (by decide)] at hsig)
      cases hsig; rfl
    subst hbr
    rcases as with _ | ⟨a0, _ | ⟨a1, _ | tl⟩⟩ <;> simp at has2
    unfold perceusPrimArgsWf at hpaw; rw [hsp] at hpaw; dsimp only [uintWidth?] at hpaw
    exact ⟨rfl, hpaw⟩

private theorem splitDot_go_singleton (cs acc : List Char) (s : String)
    (h : splitDot.go cs acc = [s]) :
    String.ofList (acc.reverse ++ cs) = s := by
  induction cs generalizing acc with
  | nil => simpa [splitDot.go] using h
  | cons c cs ih =>
    have hstep : splitDot.go (c :: cs) acc =
        if (c == '.') = true then String.ofList acc.reverse :: splitDot.go cs []
        else splitDot.go cs (c :: acc) := rfl
    rw [hstep] at h
    by_cases hc : (c == '.') = true
    · simp only [hc, ↓reduceIte, List.cons.injEq] at h
      have hne : splitDot.go cs [] ≠ [] := by
        have hgo : ∀ l a, splitDot.go l a ≠ [] := by
          intro l
          induction l with
          | nil => intro a; simp [splitDot.go]
          | cons d ds ihd =>
            intro a
            have hs : splitDot.go (d :: ds) a =
                if (d == '.') = true then String.ofList a.reverse :: splitDot.go ds []
                else splitDot.go ds (d :: a) := rfl
            rw [hs]; split
            · simp
            · exact ihd (d :: a)
        exact hgo cs []
      exact False.elim (hne h.2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      simpa [List.reverse_cons, List.append_assoc] using ih (c :: acc) h

private theorem splitDot_go_pair (cs acc : List Char) (a b : String)
    (h : splitDot.go cs acc = [a, b]) :
    String.ofList (acc.reverse ++ cs) = a ++ "." ++ b := by
  induction cs generalizing acc with
  | nil => simp [splitDot.go] at h
  | cons c cs ih =>
    have hstep : splitDot.go (c :: cs) acc =
        if (c == '.') = true then String.ofList acc.reverse :: splitDot.go cs []
        else splitDot.go cs (c :: acc) := rfl
    rw [hstep] at h
    by_cases hc : (c == '.') = true
    · simp only [hc, ↓reduceIte, List.cons.injEq] at h
      rcases h with ⟨rfl, hb⟩
      have hcb : c = '.' := beq_iff_eq.mp hc
      subst hcb
      have hbs := splitDot_go_singleton cs [] b hb
      simp only [List.reverse_nil, List.nil_append] at hbs
      rw [← hbs, ← String.ofList_toList (s := String.ofList acc.reverse ++ "." ++ String.ofList cs)]
      simp [String.toList_append]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      simpa [List.reverse_cons, List.append_assoc] using ih (c :: acc) h

private theorem splitDot_eq_pair {f a b : String} (h : splitDot f = [a, b]) :
    f = a ++ "." ++ b :=
  by simpa using splitDot_go_pair f.toList [] a b h

private theorem HVal_wp_fap {Δ : HEnv} {rt : BitVec 64} {ρ : HValEnv} {ty : LcTy}
    {f : String} {as : List LcArg} {ws : List Word} {K : HPost} {X : HXPost} {σ : HState}
    (hev : ρ.evalArgsOwn as = some ws) (hp : isPrimName f = true) :
    HVal.wp Δ rt ρ ty (.fap f as) K X σ = HPrim.wp rt f ws K X σ := by
  simp [HVal.wp, hev, hp]

private theorem dite_opt_imp {α : Type} {c : Prop} [Decidable c]
    {t : c → Option α} {e : ¬c → Option α} {v : α} {P : Prop}
    (ht : ∀ hc : c, t hc = some v → P) (he : ∀ hnc : ¬c, e hnc = some v → P) :
    dite c t e = some v → P := by
  intro h
  by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

local macro "sig_elim" hsig:ident : tactic =>
  `(tactic| (
    repeat (first
      | dsimp only [RcCtx.applyArgs._sparseCasesOn_1, RcCtx.applyArgs._sparseCasesOn_2]
          at $hsig:ident
      | rw [dite_eq_left rfl] at $hsig:ident
      | focus (rw [dite_eq_right] at $hsig:ident; rotate_left; decide))
    revert $hsig:ident
    repeat (
      first
      | refine dite_opt_imp ?_ ?_
      | (intro heq h
         first
         | (exfalso; exact absurd heq (by decide))
         | (exfalso; exact absurd (by decide) heq)
         | ((try subst heq)
            repeat (first
              | dsimp only [RcCtx.applyArgs._sparseCasesOn_1, RcCtx.applyArgs._sparseCasesOn_2]
                  at h
              | rw [dite_eq_left rfl] at h
              | focus (rw [dite_eq_right] at h; rotate_left; decide))
            revert h))
      | (intro h; cases h <;>
         first
         | exact ⟨rfl, fun hp => PrimRetKind.noConfusion hp,
             fun _ hb => PrimRetKind.noConfusion hb⟩
         | exact ⟨List.length_replicate, fun hp => PrimRetKind.noConfusion hp,
             fun _ hb => PrimRetKind.noConfusion hb⟩
         | exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ hb => PrimRetKind.noConfusion hb⟩
         | exact ⟨rfl, fun hp => PrimRetKind.noConfusion hp,
             fun _ hb => (by cases hb; exact Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
         | exact ⟨rfl, fun hp => PrimRetKind.noConfusion hp,
             fun _ hb => (by cases hb; exact Or.inr (Or.inl rfl))⟩
         | exact ⟨rfl, fun hp => PrimRetKind.noConfusion hp,
             fun _ hb => (by cases hb; exact Or.inr (Or.inr rfl))⟩)
      | (intro _ h; cases h))))

private theorem primRcSig_some_spec {f : String} {n : Nat} {borrows : List Bool}
    {rk : PrimRetKind} (hsig : primRcSig f n = some (borrows, rk)) :
    borrows.length = n ∧
    (rk = .persistent → splitDot f = ["ByteArray", "empty"] ∧ n = 0) ∧
    (∀ idx, rk = .borrowed idx →
      (splitDot f = ["Array", "get!InternalBorrowed"] ∧ n = 4 ∧ idx = 2 ∧
        borrows = [true, true, true, true]) ∨
      splitDot f = ["Array", "getInternalBorrowed"] ∨
      splitDot f = ["Array", "ugetBorrowed"]) := by
  unfold primRcSig primRcSig.match_21 at hsig
  cases hsp : splitDot f with
  | nil => rw [hsp] at hsig; dsimp only at hsig; cases hsig
  | cons p0 rest =>
    by_cases hstr : p0 = "String"
    · subst hstr; unfold primRcSig.match_11 at hsig; rw [hsp] at hsig
      rcases rest with _ | ⟨s0, _ | ⟨s1, _ | _⟩⟩ <;> sig_elim hsig
    · by_cases hnat : p0 = "Nat"
      · subst hnat; unfold primRcSig.match_1 at hsig; rw [hsp] at hsig
        rcases rest with _ | ⟨p1, _ | _⟩ <;> sig_elim hsig
      · by_cases hint : p0 = "Int"
        · subst hint; unfold primRcSig.match_3 at hsig; rw [hsp] at hsig
          rcases rest with _ | ⟨p1, _ | _⟩ <;> sig_elim hsig
        · by_cases hi64 : p0 = "Int64"
          · subst hi64; unfold primRcSig.match_5 at hsig; rw [hsp] at hsig
            rcases rest with _ | ⟨p1, _ | _⟩ <;> sig_elim hsig
          · by_cases hch : p0 = "Char"
            · subst hch; unfold primRcSig.match_7 at hsig; rw [hsp] at hsig
              rcases rest with _ | ⟨p1, _ | _⟩ <;> sig_elim hsig
            · by_cases hfl : p0 = "Float"
              · subst hfl; unfold primRcSig.match_9 at hsig; rw [hsp] at hsig
                rcases rest with _ | ⟨p1, _ | _⟩ <;> sig_elim hsig
              · by_cases harr : p0 = "Array"
                · subst harr; unfold primRcSig.match_13 at hsig; rw [hsp] at hsig
                  rcases rest with _ | ⟨p1, _ | _⟩ <;> sig_elim hsig
                · by_cases hba : p0 = "ByteArray"
                  · subst hba; unfold primRcSig.match_15 at hsig; rw [hsp] at hsig
                    rcases rest with _ | ⟨p1, _ | _⟩ <;> sig_elim hsig
                  · by_cases hgot : p0 = "getObjTagNat"
                    · subst hgot; rw [hsp] at hsig
                      rcases rest with _ | ⟨_, _ | _⟩
                      · sig_elim hsig
                      · dsimp only [RcCtx.applyArgs._sparseCasesOn_1,
                          RcCtx.applyArgs._sparseCasesOn_2] at hsig
                        repeat (first
                          | rw [dite_eq_left rfl] at hsig
                          | focus (rw [dite_eq_right] at hsig; rotate_left; decide))
                        rw [show uintWidth? "getObjTagNat" = none from rfl] at hsig
                        dsimp only at hsig; cases hsig
                      · sig_elim hsig
                    · by_cases hsys : p0 = "System"
                      · subst hsys; rw [hsp] at hsig
                        rcases rest with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> sig_elim hsig
                      · by_cases hoob0 : p0 = "outOfBounds"
                        · subst hoob0; rw [hsp] at hsig
                          rcases rest with _ | ⟨p1, _ | _⟩
                          · sig_elim hsig
                          · dsimp only [RcCtx.applyArgs._sparseCasesOn_1,
                              RcCtx.applyArgs._sparseCasesOn_2,
                              isPrimName._sparseCasesOn_1,
                              isPrimName._sparseCasesOn_2] at hsig
                            repeat (first
                              | rw [dite_eq_left rfl] at hsig
                              | rw [dite_eq_right (by decide)] at hsig)
                            by_cases hp1 : p1 = "_redArg"
                            · subst hp1
                              rw [dite_eq_left rfl] at hsig
                              try dsimp only [RcCtx.applyArgs._sparseCasesOn_1] at hsig
                              by_cases h1 : n = 1
                              · subst h1
                                simp only [beq_self_eq_true, ↓reduceIte] at hsig
                                cases hsig
                                exact ⟨rfl, fun hp => PrimRetKind.noConfusion hp,
                                  fun _ hb => PrimRetKind.noConfusion hb⟩
                              · simp only [beq_iff_eq, h1, ↓reduceIte] at hsig
                                cases hsig
                            · rw [dite_eq_right hp1] at hsig
                              try dsimp only [RcCtx.applyArgs._sparseCasesOn_1] at hsig
                              rw [show uintWidth? "outOfBounds" = none from rfl] at hsig
                              dsimp only at hsig; cases hsig
                          · sig_elim hsig
                        · unfold primRcSig.match_17 primRcSig.match_19 at hsig
                          rw [hsp] at hsig
                          dsimp only [RcCtx.applyArgs._sparseCasesOn_1,
                            RcCtx.applyArgs._sparseCasesOn_2,
                            isPrimName._sparseCasesOn_1,
                            isPrimName._sparseCasesOn_2] at hsig
                          rw [dite_eq_right hnat, dite_eq_right hint, dite_eq_right hi64,
                            dite_eq_right hch, dite_eq_right hfl, dite_eq_right hstr,
                            dite_eq_right harr, dite_eq_right hba, dite_eq_right hgot,
                            dite_eq_right hsys, dite_eq_right hoob0] at hsig
                          rcases rest with _ | ⟨p1, _ | _⟩
                          · dsimp only [RcCtx.applyArgs._sparseCasesOn_2] at hsig
                            cases hsig
                          · dsimp only [RcCtx.applyArgs._sparseCasesOn_2,
                              RcCtx.applyArgs._sparseCasesOn_1] at hsig
                            cases hu : uintWidth? p0 with
                            | none => rw [hu] at hsig; dsimp only at hsig; cases hsig
                            | some w =>
                              rw [hu] at hsig
                              dsimp only [Option.rec] at hsig
                              by_cases hp1 : p1 = "ofBitVec"
                              · subst hp1; rw [dite_eq_left rfl] at hsig
                                by_cases h1 : n = 1
                                · subst h1; rw [dite_eq_left rfl] at hsig; cases hsig
                                  exact ⟨rfl, fun hp => PrimRetKind.noConfusion hp,
                                    fun _ hb => PrimRetKind.noConfusion hb⟩
                                · rw [dite_eq_right h1] at hsig; cases hsig
                                  exact ⟨List.length_replicate,
                                    fun hp => PrimRetKind.noConfusion hp,
                                    fun _ hb => PrimRetKind.noConfusion hb⟩
                              · rw [dite_eq_right hp1] at hsig; cases hsig
                                exact ⟨List.length_replicate,
                                  fun hp => PrimRetKind.noConfusion hp,
                                  fun _ hb => PrimRetKind.noConfusion hb⟩
                          · dsimp only [RcCtx.applyArgs._sparseCasesOn_2] at hsig
                            cases hsig

private theorem primRcSig_not_persistent {f : String} {n : Nat} {borrows : List Bool}
    (hpw : perceusPrimWf f n = true) (hsig : primRcSig f n = some (borrows, .persistent)) :
    False := by
  obtain ⟨hsp, hn⟩ := (primRcSig_some_spec hsig).2.1 rfl
  subst hn
  unfold perceusPrimWf perceusPrimWf.match_15 perceusPrimWf.match_5 at hpw
  rw [hsp] at hpw
  dsimp only at hpw
  repeat (first | rw [dite_eq_left rfl] at hpw | rw [dite_eq_right (by decide)] at hpw)
  cases hpw

private theorem primRcSig_borrowed_is_arr {f : String} {n idx : Nat} {borrows : List Bool}
    (hpw : perceusPrimWf f n = true) (hsig : primRcSig f n = some (borrows, .borrowed idx)) :
    f = "Array.get!InternalBorrowed" ∧ n = 4 ∧ idx = 2 ∧ borrows = [true, true, true, true] := by
  rcases (primRcSig_some_spec hsig).2.2 idx rfl with
    ⟨hsp, rfl, rfl, rfl⟩ | hsp | hsp
  · exact ⟨by simpa using splitDot_eq_pair hsp, rfl, rfl, rfl⟩
  · unfold perceusPrimWf perceusPrimWf.match_15 perceusPrimWf.match_3 at hpw
    rw [hsp] at hpw; dsimp only at hpw
    repeat (first | rw [dite_eq_left rfl] at hpw | rw [dite_eq_right (by decide)] at hpw)
    cases hpw
  · unfold perceusPrimWf perceusPrimWf.match_15 perceusPrimWf.match_3 at hpw
    rw [hsp] at hpw; dsimp only at hpw
    repeat (first | rw [dite_eq_left rfl] at hpw | rw [dite_eq_right (by decide)] at hpw)
    cases hpw

private theorem primRcSig_len {f : String} {n : Nat} {borrows : List Bool} {rk : PrimRetKind}
    (hsig : primRcSig f n = some (borrows, rk)) :
    borrows.length = n :=
  (primRcSig_some_spec hsig).1

private theorem applyArgs_borrow_singleton {ctx ctx1 : RcCtx} {a0 : LcArg}
    (h : ctx.applyArgs [a0] [true] = .ok ctx1) : ctx1 = ctx := by
  unfold RcCtx.applyArgs at h
  cases hck : ctx.checkArgLive a0 with
  | error e =>
    simp only [hck, ↓reduceIte, Bind.bind, Except.bind] at h; cases h
  | ok u =>
    simp only [hck, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure, RcCtx.applyArgs]
      at h
    cases h; rfl

private theorem outOfBounds_step_case {Δh : HEnv}
    {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState} {sm : List (Nat × Nat × List Bool)}
    {ρP : PValEnv} {rem wr rcr x : Nat} {ty : LcTy} {as : List LcArg}
    {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv} {jumps : List (Nat × RcCtx)}
    {ctx' : RcCtx} {K : PResPost} {Kh : HPost} {Xh : HXPost} {pvs : List PVal}
    (hfr : binderFreshOwned rf.ctx x = true)
    (hpw : perceusPrimWf "outOfBounds._redArg" as.length = true)
    (hprw : perceusPrimRetWf "outOfBounds._redArg" ty = true)
    (hpaw : perceusPrimArgsWf rf.ctx "outOfBounds._redArg" as = true)
    (hpm_ty : ty = .tobject ∨ oobRetTyCompat rf.ctx ty as = true)
    (hoob_guards : argsNoExclBorrow rf.ctx as [true] = true ∧
      (rf.ctx.sharedPreds.all fun p =>
        match rf.ctx.get? p.1, rf.ctx.get? p.2 with
        | some vb, some vt =>
          if !vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 then true
          else as.all (· != .var p.2)
        | _, _ => true) = true)
    (hctx' : ctx' = rf.ctx.bindOwned x ty)
    (hpr : ∃ dv, pvs = [dv] ∧ 1 ≤ rcr ∧ K dv rem wr (rcr - 1))
    (ws : List Word)
    (hlive : ∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧ v.isLive = true)
    (hevp_rf : rf.envP.evalArgs as = some pvs)
    (hevh : rf.envH.evalArgsOwn as = some ws)
    (hjok : JpsOk rt rf0 σ0 Jp Jh jpsOk rf ρP jumps)
    (hrc : RcInv rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hep : EntryPres rf0 σ0 rf σ) (_hsbv : SharedBoolVars rf.ctx) (hsbp : SharedBoolPreds rf.ctx)
    (hex : ExclCtorHeap rf) (hsh : ShadowOk sm rf.ctx ρP rf.envP) (hsmwf : ShadowSmWf sm)
    (hres : ResStateInv σ rem wr rcr) (hjsc : JpsScopeIn (jpsOk.map JpEntry.info) rf.ctx)
    (hcont : ∀ {rf' : RcFrame} {σ' : HState} {sm' : List (Nat × Nat × List Bool)}
      {ρP' : PValEnv} {rem' wr' rcr' : Nat} {jpsOk' : List JpEntry} {pv : PVal} {rw : Word},
      K pv rem' wr' rcr' →
      rf'.ctx = ctx' → rf'.envH = rf.envH.set x ty rw → ρP' = ρP.set x pv →
      sm' = sm.filter (·.1 != x) →
      RcInv rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx → NoRcCorrect rf'.ctx →
      ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → SharedBoolPreds rf'.ctx → ExclCtorHeap rf' →
      ShadowSmWf sm' → ShadowOk sm' rf'.ctx ρP' rf'.envP →
      ResStateInv σ' rem' wr' rcr' →
      JpsScopeIn (jpsOk'.map JpEntry.info) rf'.ctx →
      JpsOk rt rf0 σ0 Jp Jh jpsOk' rf' ρP' jumps →
      jpsOk' = jpsOk.map (fun e => { e with mutVars := x :: e.mutVars }) →
      Kh rw σ') :
    HVal.wp Δh rt rf.envH ty (.fap "outOfBounds._redArg" as) Kh Xh σ := by
  have has1 : as.length = 1 := by
    have hsp : splitDot "outOfBounds._redArg" = ["outOfBounds", "_redArg"] := rfl
    unfold perceusPrimWf perceusPrimWf.match_15 at hpw
    rw [hsp] at hpw; p_step_str hpw
    exact beq_iff_eq.mp hpw
  rcases as with _ | ⟨a0, _ | _⟩ <;> simp at has1
  rcases hpr with ⟨dv, rfl, hrcr1, hK⟩
  have hws1 : ws.length = 1 := by
    rcases ws with _ | ⟨_, _ | _⟩ <;>
      first | rfl | (cases ha : rf.envH.evalArgOwn a0 <;> simp [HValEnv.evalArgsOwn, ha] at hevh)
  rcases ws with _ | ⟨w0, _ | _⟩ <;> simp at hws1
  have hty_rt : ty.needsRc = true ∨ ty = .tagged := by
    have hsp : splitDot "outOfBounds._redArg" = ["outOfBounds", "_redArg"] := rfl
    unfold perceusPrimRetWf at hprw; rw [hsp] at hprw; p_step_str hprw
    exact ((Bool.or_eq_true ..).mp hprw).imp id beq_iff_eq.mp
  have htyns : ty.isScalar = false := by
    rcases hty_rt with h | rfl
    · cases ty <;> simp_all [LcTy.needsRc, LcTy.isScalar]
    · rfl
  have hres1 : ResStateInv σ rem wr (rcr - 1) := ⟨hres.1, hres.2.1, by have := hres.2.2; omega⟩
  have hnd : (rf.ctx.vars.map RcVar.id).Nodup := hrc.2.1
  have finishNonPtr : ∀ {bv : BitVec 64} (hweq : w0 = Word.i64 bv) (hodd : bv &&& 1#64 ≠ 0#64)
      (hvr : ValRep ty dv (Word.i64 bv) σ.objs),
      HVal.wp Δh rt rf.envH ty (.fap "outOfBounds._redArg" [a0]) Kh Xh σ := by
    intro bv hweq hodd hvr
    subst hweq
    have hip : isPrimName "outOfBounds._redArg" = true := rfl
    rw [HVal_wp_fap hevh hip]
    refine outOfBounds_sim hrc.2.2.2.1 hrc.1.1.2.1 hpw hpaw hlive hevp_rf hevh ?_
    dsimp only
    rw [show (Word.i64 bv).toBV64? = some bv from rfl]
    dsimp only
    rw [ite_eq_left (Or.inr hodd)]
    have hsteps := bind_nonPtr_step_invs hrc hcl hpo hno hpcb hsth hhih hep hsbp hex hsh hfr hvr
      (fun _ => ⟨bv, rfl, hodd⟩)
    rcases hsteps with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    let rf' : RcFrame :=
      ⟨rf.ctx.bindOwned x ty, rf.envP.set x dv, rf.envH.set x ty (Word.i64 bv), rf.extH, rf.ghostH⟩
    have hjsc' : JpsScopeIn ((jpsOk.map fun e =>
        { e with mutVars := x :: e.mutVars }).map JpEntry.info) rf'.ctx := by
      simp [rf', RcCtx.bindOwned]; exact jpsScopeIn_put hnd hjsc
    have hjok' := jpsOk_let_step (rf' := rf') (ρP' := ρP.set x dv) hjok
      ⟨fun z hz => by
        have hgb := get?_bindOwned_ne rf.ctx hnd hz ty
        simp only [rf', hgb]
        exact ⟨trivial, fun h => h⟩,
      fun p hp _ => ⟨hp, (binderFreshOwned_mem_false hfr p hp).2⟩⟩
      (fun z hz => by simp [rf', PValEnv.set, HValEnv.set, hz]) rfl
    exact hcont hK hctx'.symm rfl rfl rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      (shadowSmWf_filter_ne hsmwf) h12 hres1 hjsc' hjok' rfl
  cases a0 with
  | erased =>
    have hdv_er : dv = .erased :=
      Eq.symm (by simpa [PValEnv.evalArgs, PValEnv.evalArg] using hevp_rf)
    have hw0_eq : w0 = Word.i64 1#64 :=
      Eq.symm (by simpa [HValEnv.evalArgsOwn, HValEnv.evalArgOwn] using hevh)
    subst hdv_er
    have hvr : ValRep ty .erased (Word.i64 1#64) σ.objs := by
      rcases hpm_ty with rfl | htag
      · unfold ValRep; rw [ite_eq_right (by decide)]
        exact ⟨1#64, rfl, by simp [ObjRep], (fun h => LcTy.noConfusion h),
          (fun h => LcTy.noConfusion h)⟩
      · have hteq : ty = .tagged := by
          dsimp only [oobRetTyCompat] at htag
          exact beq_iff_eq.mp htag
        subst hteq
        unfold ValRep; rw [ite_eq_right (by decide)]
        exact ⟨1#64, rfl, by simp [ObjRep], (fun h => LcTy.noConfusion h), (fun _ => by decide)⟩
    exact finishNonPtr hw0_eq (by decide) hvr
  | var y =>
    have hpaw' : (match rf.ctx.get? y with | some v => !v.ty.isScalar | none => false) = true := by
      have hsp : splitDot "outOfBounds._redArg" = ["outOfBounds", "_redArg"] := rfl
      unfold perceusPrimArgsWf at hpaw; rw [hsp] at hpaw; p_step_str hpaw
      exact ((Bool.and_eq_true ..).mp hpaw).1
    cases hgety : rf.ctx.get? y with
    | none => rw [hgety] at hpaw'; cases hpaw'
    | some vy =>
      have hns_y : vy.ty.isScalar = false := by
        rw [hgety] at hpaw'; dsimp only at hpaw'
        cases hsc : vy.ty.isScalar
        · rfl
        · rw [hsc] at hpaw'; cases hpaw'
      have hlive_y : vy.isLive = true := by
        rcases hlive (.var y) List.mem_cons_self with h | ⟨z', v', hq, hg', hl'⟩
        · cases h
        · cases hq; rw [hgety] at hg'; cases hg'; exact hl'
      obtain ⟨py, wy, hpy_env, hwy_env, hrep_y, _⟩ :=
        hrc.2.2.2.1 vy (RcCtx.get?_mem hgety).1 hlive_y
      rw [(RcCtx.get?_mem hgety).2] at hpy_env hwy_env
      have hdv_eq : py = dv := by
        simpa [PValEnv.evalArgs, PValEnv.evalArg, hpy_env] using hevp_rf
      have hw_eq : wy = w0 := by
        simpa [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, hwy_env] using hevh
      subst hdv_eq hw_eq
      obtain ⟨bv, rfl, _⟩ := by
        simpa [ValRep, hns_y] using hrep_y
      have hcompat : ty = .tobject ∨ vy.ty = ty := by
        rcases hpm_ty with rfl | hvb
        · exact Or.inl rfl
        · right
          dsimp only [oobRetTyCompat] at hvb
          rw [hgety] at hvb; dsimp only at hvb
          exact beq_iff_eq.mp hvb
      have hvr : ValRep ty py (Word.i64 bv) σ.objs :=
        objRep_valRep_of_nonScalar hns_y htyns hrep_y hcompat
      by_cases heven : bv &&& 1#64 = 0#64
      · have hty_nrc : ty.needsRc = true := by
          rcases hty_rt with h | rfl
          · exact h
          · obtain ⟨bvp, hwp, _, hodd⟩ := by simpa [ValRep] using hvr
            have : bv = bvp := by simpa [Word.i64] using hwp
            subst this
            exact False.elim (hodd heven)
        have hnex_y : vy.excl = false := by
          have h := hoob_guards.1
          unfold argsNoExclBorrow at h
          dsimp only [List.zip, List.zipWith, List.all] at h
          rw [ite_eq_right (by decide), hgety] at h; p_reduce_opt_match at h
          have h1 := ((Bool.and_eq_true ..).mp h).1
          cases he : vy.excl
          · rfl
          · rw [he] at h1; cases h1
        have hsh_y : ∀ p ∈ rf.ctx.sharedPreds, ∀ vb,
            rf.ctx.get? p.1 = some vb → vb.isLive = true → p.2 = y →
            vy.noRc = true ∨ vy.persistent = true ∨ vy.owned = 0 := by
          intro p hp vb hgb hbl hpeq
          have hall := List.all_eq_true.mp hoob_guards.2 p hp
          rw [hpeq, hgb, hgety] at hall
          dsimp only at hall
          have hfal : ([LcArg.var y].all (· != LcArg.var y)) = false := by simp
          by_cases hcond : (!vb.isLive || vy.noRc || vy.persistent || vy.owned == 0) = true
          · simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, hbl, Bool.true_eq_false,
              false_or] at hcond
            simpa [or_assoc] using hcond
          · rw [ite_eq_right hcond, hfal] at hall
            cases hall
        have hip : isPrimName "outOfBounds._redArg" = true := rfl
        rw [HVal_wp_fap hevh hip]
        refine outOfBounds_sim hrc.2.2.2.1 hrc.1.1.2.1 hpw hpaw hlive hevp_rf hevh ?_
        have hne_or : ¬(bv = 0#64 ∨ bv &&& 1#64 ≠ 0#64) := by
          intro h; rcases h with rfl | hne
          · have hobj_mem : ObjRep py 0#64 σ.objs := by
              have hv' := hvr
              unfold ValRep at hv'
              simp only [htyns, Bool.false_eq_true, ↓reduceIte] at hv'
              rcases hv' with ⟨bvp, hwp, hobj, _⟩
              have : bvp = 0#64 := by simpa [Word.i64] using hwp.symm
              exact this ▸ hobj
            obtain ⟨o, ho_mem, ha⟩ := objRep_even_mem hobj_mem heven
            exact (hrc.1.1.2.1 o ho_mem).1 ha
          · exact hne heven
        dsimp only
        rw [show (Word.i64 bv).toBV64? = some bv from rfl]
        dsimp only
        rw [ite_eq_right hne_or]
        have hsteps := outOfBounds_heap_step_invs hrc hcl hpo hno hpcb hsth hhih hep hsbp hex hsh
          hres hrcr1 hfr hty_nrc htyns hgety hlive_y hns_y hnex_y hsh_y hwy_env heven hvr
        rcases hsteps with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
        let objs' :=
          σ.objs.map fun q => if q.addr = bv then q.withRc (incRcVal q.rc) else q
        let σ' : HState := { σ with objs := objs' }
        let rf' : RcFrame :=
          ⟨rf.ctx.bindOwned x ty, rf.envP.set x py, rf.envH.set x ty (Word.i64 bv),
            rf.extH, rf.ghostH⟩
        have hjsc' : JpsScopeIn ((jpsOk.map fun e =>
            { e with mutVars := x :: e.mutVars }).map JpEntry.info) rf'.ctx := by
          simp [rf', RcCtx.bindOwned]; exact jpsScopeIn_put hnd hjsc
        have hjok' := jpsOk_let_step (rf' := rf') (ρP' := ρP.set x py) hjok
          ⟨fun z hz => by
            have hgb := get?_bindOwned_ne rf.ctx hnd hz ty
            simp only [rf', hgb]
            exact ⟨trivial, fun h => h⟩,
          fun p hp _ => ⟨hp, (binderFreshOwned_mem_false hfr p hp).2⟩⟩
          (fun z hz => by simp [rf', PValEnv.set, HValEnv.set, hz]) rfl
        exact hcont hK hctx'.symm rfl rfl rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
          (shadowSmWf_filter_ne hsmwf) h12 h13 hjsc' hjok' rfl
      · exact finishNonPtr rfl heven hvr

public theorem prim_step {m : LcModule} {Δr : PResEnv} {Δh : HEnv}
    {rt : BitVec 64} {rf0 rf : RcFrame} {σ0 σ : HState} {sm : List (Nat × Nat × List Bool)}
    {ρP : PValEnv} {rem wr rcr x : Nat} {ty : LcTy} {f : String} {as : List LcArg}
    {jpsOk : List JpEntry} {Jp : PResJEnv} {Jh : HJEnv} {jumps : List (Nat × RcCtx)}
    {ctx' : RcCtx} {K : PResPost} {Xp : PResXPost} {Kh : HPost} {Xh : HXPost}
    (hnone : (mkRcModEnv m).decls.find? (·.1 == f) = none)
    (hpvwf : perceusValWf (mkRcModEnv m) rf.ctx x ty (.fap f as) = true)
    (hinit : ∀ a ∈ as, argScalarInit sm a = true)
    (hcv : checkVal (mkRcModEnv m) rf.ctx x ty (.fap f as) = .ok ctx')
    (hpr : PRValWp (mkRcModEnv m) Δr ρP ty (.fap f as) rem wr rcr K Xp)
    (hjok : JpsOk rt rf0 σ0 Jp Jh jpsOk rf ρP jumps)
    (hrc : RcInv rt rf σ) (hcl : CleanVars rf.ctx) (hpo : ParentsOwned rf.ctx)
    (hno : NoRcCorrect rf.ctx) (hpcb : ParentChildBacked rf σ.objs)
    (hsth : SharedTargetsHeap rf) (hhih : HandlesInHeap (rf.extH ++ rf.ghostH) σ.objs)
    (hep : EntryPres rf0 σ0 rf σ) (hsbv : SharedBoolVars rf.ctx) (hsbp : SharedBoolPreds rf.ctx)
    (hex : ExclCtorHeap rf) (hsh : ShadowOk sm rf.ctx ρP rf.envP) (hsmwf : ShadowSmWf sm)
    (hres : ResStateInv σ rem wr rcr) (hjsc : JpsScopeIn (jpsOk.map JpEntry.info) rf.ctx)
    (hcont : ∀ {rf' : RcFrame} {σ' : HState} {sm' : List (Nat × Nat × List Bool)}
      {ρP' : PValEnv} {rem' wr' rcr' : Nat} {jpsOk' : List JpEntry} {pv : PVal} {rw : Word},
      K pv rem' wr' rcr' →
      rf'.ctx = ctx' → rf'.envH = rf.envH.set x ty rw → ρP' = ρP.set x pv →
      sm' = sm.filter (·.1 != x) →
      RcInv rt rf' σ' → CleanVars rf'.ctx → ParentsOwned rf'.ctx → NoRcCorrect rf'.ctx →
      ParentChildBacked rf' σ'.objs → SharedTargetsHeap rf' →
      HandlesInHeap (rf'.extH ++ rf'.ghostH) σ'.objs → EntryPres rf0 σ0 rf' σ' →
      SharedBoolVars rf'.ctx → SharedBoolPreds rf'.ctx → ExclCtorHeap rf' →
      ShadowSmWf sm' → ShadowOk sm' rf'.ctx ρP' rf'.envP →
      ResStateInv σ' rem' wr' rcr' →
      JpsScopeIn (jpsOk'.map JpEntry.info) rf'.ctx →
      JpsOk rt rf0 σ0 Jp Jh jpsOk' rf' ρP' jumps →
      jpsOk' = jpsOk.map (fun e => { e with mutVars := x :: e.mutVars }) →
      Kh rw σ')
    (_hx : ∀ {c rem' wr' rcr' : Nat} {σ' : HState},
      Xp c rem' wr' rcr' → Xh (BitVec.ofNat 64 c) σ') :
    HVal.wp Δh rt rf.envH ty (.fap f as) Kh Xh σ := by
  have hpvwf' := hpvwf
  unfold perceusValWf at hpvwf'
  p_reduce_opt_match at hpvwf'
  rw [hnone] at hpvwf'; p_reduce_opt_match at hpvwf'
  obtain ⟨hfr, h_w1⟩ := (Bool.and_eq_true ..).mp hpvwf'
  obtain ⟨h_w2, hsig_m⟩ := (Bool.and_eq_true ..).mp h_w1
  obtain ⟨h_w3, hoob_guards⟩ := (Bool.and_eq_true ..).mp h_w2
  obtain ⟨h_w4, hpm_ty⟩ := (Bool.and_eq_true ..).mp h_w3
  obtain ⟨h_w5, hpaw⟩ := (Bool.and_eq_true ..).mp h_w4
  obtain ⟨hpw, hprw⟩ := (Bool.and_eq_true ..).mp h_w5
  cases hsig : primRcSig f as.length with
  | none => rw [hsig] at hsig_m; p_reduce_opt_match at hsig_m; cases hsig_m
  | some sr =>
    rcases sr with ⟨borrows, retKind⟩
    rw [hsig] at hsig_m; p_reduce_opt_match at hsig_m
    have hnost : argsNoSharedTarget rf.ctx as borrows = true := hsig_m
    have hfind_f : (List.find? (fun x => x.fst == f) (mkRcModEnv m).decls).isSome = false := by
      rw [hnone]; rfl
    unfold PRValWp at hpr
    p_reduce_opt_match at hpr
    cases hevp : ρP.evalArgs as with
    | none => rw [hevp] at hpr; p_reduce_opt_match at hpr; exact False.elim hpr
    | some pvs =>
      rw [hevp] at hpr; p_reduce_opt_match at hpr
      have heval_step : ∀ {ctx1 : RcCtx}, rf.ctx.applyArgs as borrows = .ok ctx1 →
          ∃ ws, (∀ a ∈ as, a = .erased ∨ ∃ z v, a = .var z ∧ rf.ctx.get? z = some v ∧
              v.isLive = true) ∧
            rf.envP.evalArgs as = some pvs ∧ rf.envH.evalArgsOwn as = some ws := by
        intro ctx1 happ
        have hlive := applyArgs_var_live hrc.2.1 hcl happ
        have hl_eval : ∀ a ∈ as, match a with
            | .erased => True
            | .var z => ∃ v, rf.ctx.get? z = some v ∧ v.isLive = true := fun a ha => by
          rcases hlive a ha with rfl | ⟨z, v, rfl, hgz, hlv⟩
          · trivial
          · exact ⟨v, hgz, hlv⟩
        have hevp_rf : rf.envP.evalArgs as = some pvs := by
          rw [← shadowOk_evalArgs_init hsh hinit hl_eval]; exact hevp
        obtain ⟨ws, hevh, _⟩ := evalArgsOwn_sim hrc.2.2.2.1 hl_eval hevp_rf
        exact ⟨ws, hlive, hevp_rf, hevh⟩
      by_cases hoob : f = "outOfBounds._redArg"
      · subst hoob
        rw [ite_eq_left (by decide)] at hpr
        cases happ : rf.ctx.applyArgs as borrows with
        | error e =>
          unfold checkVal at hcv; p_reduce_opt_match at hcv
          rw [hnone] at hcv; p_reduce_opt_match at hcv
          rw [hsig] at hcv; p_reduce_opt_match at hcv
          rw [happ] at hcv; p_reduce_opt_match at hcv; cases hcv
        | ok ctx1 =>
          obtain ⟨ws, hlive, hevp_rf, hevh⟩ := heval_step happ
          have has1 : as.length = 1 := by
            have hsp : splitDot "outOfBounds._redArg" = ["outOfBounds", "_redArg"] := rfl
            unfold perceusPrimWf perceusPrimWf.match_15 at hpw
            rw [hsp] at hpw; p_step_str hpw
            exact beq_iff_eq.mp hpw
          rcases as with _ | ⟨a0, _ | _⟩ <;> simp at has1
          have hsig1 : borrows = [true] ∧ retKind = .owned := by
            have hsp : splitDot "outOfBounds._redArg" = ["outOfBounds", "_redArg"] := rfl
            unfold primRcSig primRcSig.match_21 at hsig; rw [hsp] at hsig; p_step_str hsig
            dsimp only [List.length] at hsig
            rw [ite_eq_left (by decide)] at hsig; cases hsig; exact ⟨rfl, rfl⟩
          rcases hsig1 with ⟨rfl, rfl⟩
          have hctx1 : ctx1 = rf.ctx := applyArgs_borrow_singleton happ
          subst hctx1
          have hctx'_eq : ctx' = rf.ctx.bindOwned x ty := by
            unfold checkVal at hcv; p_reduce_opt_match at hcv
            rw [hnone] at hcv; p_reduce_opt_match at hcv
            rw [hsig] at hcv; p_reduce_opt_match at hcv
            rw [happ] at hcv; p_reduce_opt_match at hcv; cases hcv; rfl
          have hpm_ty' : ty = .tobject ∨ oobRetTyCompat rf.ctx ty [a0] = true := by
            cases hty_o : ty == .tobject
            · rw [ite_eq_right (by decide), ite_eq_left (by decide), hty_o, Bool.false_or] at hpm_ty
              cases a0 <;> exact Or.inr hpm_ty
            · exact Or.inl (beq_iff_eq.mp hty_o)
          have hoob_guards' : argsNoExclBorrow rf.ctx [a0] [true] = true ∧
              (rf.ctx.sharedPreds.all fun p =>
                match rf.ctx.get? p.1, rf.ctx.get? p.2 with
                | some vb, some vt =>
                  if !vb.isLive || vt.noRc || vt.persistent || vt.owned == 0 then true
                  else ([a0] : List LcArg).all (· != .var p.2)
                | _, _ => true) = true := by
            rw [ite_eq_left (by decide)] at hoob_guards
            exact (Bool.and_eq_true ..).mp hoob_guards
          have hpr' : ∃ dv, pvs = [dv] ∧ 1 ≤ rcr ∧ K dv rem wr (rcr - 1) := by
            rcases pvs with _ | ⟨dv, _ | _⟩
            · exact False.elim hpr
            · exact ⟨dv, rfl, hpr⟩
            · exact False.elim hpr
          exact outOfBounds_step_case hfr hpw hprw hpaw hpm_ty' hoob_guards' hctx'_eq hpr' ws
            hlive hevp_rf hevh hjok hrc hcl hpo hno hpcb hsth hhih hep hsbv hsbp hex hsh hsmwf
            hres hjsc hcont
      · have hne_oob : (f == "outOfBounds._redArg") = false := by simp [hoob]
        rw [ite_eq_right (by rw [hne_oob]; decide), ite_eq_right (by rw [hfind_f]; decide)] at hpr
        rcases hpr with ⟨hpprim, hprim_m⟩
        cases hpval : primP f pvs with
        | none => rw [hpval] at hprim_m; p_reduce_opt_match at hprim_m; exact False.elim hprim_m
        | some pv_res =>
          rw [hpval] at hprim_m; p_reduce_opt_match at hprim_m
          rcases hprim_m with ⟨hsafe, hK⟩
          cases happ : rf.ctx.applyArgs as borrows with
          | error e =>
            unfold checkVal at hcv; p_reduce_opt_match at hcv
            rw [hnone] at hcv; p_reduce_opt_match at hcv
            rw [hsig] at hcv; p_reduce_opt_match at hcv
            rw [happ] at hcv; p_reduce_opt_match at hcv; cases hcv
          | ok ctx1 =>
            obtain ⟨ws, hlive, hevp_rf, hevh⟩ := heval_step happ
            have his_prim : isPrimName f = true := hpprim
            have hpm_cond : (f == "Array.propagateMark" || f == "ByteArray.propagateMark" ||
                f == "String.propagateMark") = true →
                ty = .tobject ∨ ∃ y vy, as.getLast? = some (.var y) ∧
                  rf.ctx.get? y = some vy ∧ vy.ty = .object := by
              intro hpm
              rw [ite_eq_left hpm] at hpm_ty
              rcases (Bool.or_eq_true ..).mp hpm_ty with hto | hm_last
              · left; exact (lcTy_beq_iff _ _).mp hto
              · right
                cases hlst : as.getLast? with
                | none => rw [hlst] at hm_last; p_reduce_opt_match at hm_last; cases hm_last
                | some al =>
                  rw [hlst] at hm_last; p_reduce_opt_match at hm_last
                  cases al with
                  | erased => p_reduce_opt_match at hm_last; cases hm_last
                  | var y =>
                    p_reduce_opt_match at hm_last
                    cases hgy : rf.ctx.get? y with
                    | none => rw [hgy] at hm_last; p_reduce_opt_match at hm_last; cases hm_last
                    | some vy =>
                      rw [hgy] at hm_last; p_reduce_opt_match at hm_last
                      exact ⟨y, vy, rfl, hgy, (lcTy_beq_iff _ _).mp hm_last⟩
            simp only [HVal.wp, hevh, his_prim, ↓reduceIte]
            refine primP_sim hrc.2.2.2.1 hrc.1.1.2.1 hpw hprw hpaw hlive hevp_rf hevh hsafe hpval
              hpm_cond (fun {rw} hvr hpost => ?_)
            cases retKind with
            | persistent => exact False.elim (primRcSig_not_persistent hpw hsig)
            | borrowed idx =>
              obtain ⟨hf_arr, _, rfl, rfl⟩ := primRcSig_borrowed_is_arr hpw hsig
              subst hf_arr
              simp only [beq_self_eq_true, ↓reduceIte] at hpost
              rcases hpost with ⟨o_src, bv, ha2, rfl, arrObj, pv_arr, w_arr, hho, rfl, ho_mem, hch⟩
              unfold checkVal at hcv
              p_reduce_opt_match at hcv
              rw [hnone] at hcv; p_reduce_opt_match at hcv
              rw [hsig] at hcv; p_reduce_opt_match at hcv
              rw [happ] at hcv; p_reduce_opt_match at hcv
              rw [ha2] at hcv; p_reduce_opt_match at hcv
              change (Except.bind (ctx1.projBacking o_src) fun bp =>
                Except.ok (ctx1.bindBorrowed x ty bp.1 bp.2)) = Except.ok ctx' at hcv
              cases hpb : ctx1.projBacking o_src with
              | error e => rw [hpb] at hcv; cases hcv
              | ok bp =>
                rcases bp with ⟨p?, pers⟩
                rw [hpb] at hcv
                have hctx'_eq : ctx' = ctx1.bindBorrowed x ty p? pers := by
                  cases hcv; rfl
                subst hctx'_eq
                have rc1 := rcInv_applyArgs_step hrc hcl hpo happ hnost
                rcases rc1 with ⟨_, hrc1, hcl1, hpo1⟩
                have hnd1 := applyArgs_nodup hrc.2.1 happ
                have hfr1 := binderFreshOwned_applyArgs hrc.2.1 hcl happ hfr
                have hty_nrc : ty.needsRc = true := by
                  have hsp : splitDot "Array.get!InternalBorrowed" =
                      ["Array", "get!InternalBorrowed"] := rfl
                  unfold perceusPrimRetWf at hprw
                  rw [hsp] at hprw
                  have hty_o : ty = .tobject := (lcTy_beq_iff _ _).mp hprw
                  subst hty_o; rfl
                have hlive_src : ∃ v_src, ctx1.get? o_src = some v_src ∧ v_src.isLive = true := by
                  unfold RcCtx.projBacking at hpb
                  cases hg : ctx1.get? o_src with
                  | none => simp [hg] at hpb
                  | some v_src =>
                    rw [hg] at hpb
                    dsimp only at hpb
                    by_cases hlv : v_src.isLive = true
                    · exact ⟨v_src, rfl, hlv⟩
                    · have hnb : (!v_src.isLive) = true := by
                        cases h_b : v_src.isLive
                        · rfl
                        · exact absurd h_b hlv
                      rw [ite_eq_left hnb] at hpb
                      cases hpb
                rcases hlive_src with ⟨v_src, hg_src, hl_src⟩
                obtain ⟨v_src0, hg_src0, _, _, _, hty_src0, _⟩ :=
                  applyArgs_get?_live_back hrc.2.1 hcl happ o_src hg_src hl_src
                have hns_src : ¬v_src.ty.isScalar = true := by
                  have ha2_mem : (.var o_src : LcArg) ∈ as :=
                    (List.getElem?_eq_some_iff.mp ha2).2 ▸
                      List.getElem_mem (List.getElem?_eq_some_iff.mp ha2).1
                  have has4 : as.length = 4 := (primRcSig_len hsig).symm
                  have hall : (as.all fun a => match a with
                      | .erased => true
                      | .var x => match rf.ctx.get? x with
                        | some v => !v.ty.isScalar | none => false) = true := by
                    rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;>
                      simp at has4
                    dsimp only [perceusPrimArgsWf, splitDot, uintWidth?] at hpaw
                    exact hpaw
                  have hmem_c := List.all_eq_true.mp hall (.var o_src) ha2_mem
                  dsimp only at hmem_c; rw [hg_src0] at hmem_c; dsimp only at hmem_c
                  rw [← hty_src0]
                  intro hsc; rw [hsc] at hmem_c; cases hmem_c
                obtain ⟨_, w_src0, _, hh_src0, _⟩ :=
                  hrc1.2.2.2.1 v_src (RcCtx.get?_mem hg_src).1 hl_src
                rw [(RcCtx.get?_mem hg_src).2, hho] at hh_src0
                cases hh_src0
                have hpcb1 := parentChildBacked_applyArgs hrc.2.1 hcl happ hpcb
                have hno1 := noRcCorrect_applyArgs hrc.2.1 hno as [true, true, true, true] happ
                have hsth1 := sharedTargetsHeap_applyArgs hrc.2.1 hsth happ
                have hsb1 := sharedBool_applyArgs hrc.2.1 hsbv hsbp happ
                have hex1 := exclCtorHeap_applyArgs hrc.2.1 hex happ
                have hsh1 := shadowOk_applyArgs hrc.2.1 hsh happ
                have hsteps := bind_borrowed_step_invs hrc1 hcl1 hpo1 hno1 hpcb1 hsth1 hhih
                  (entryPres_applyArgs hrc.2.1 hcl happ hep) hsb1.2 hex1 hsh1 hfr1 hty_nrc hpb
                  hg_src hns_src hho ho_mem rfl hvr hch
                rcases hsteps with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
                let ctx' := ctx1.bindBorrowed x ty p? pers
                let rf' : RcFrame :=
                  ⟨ctx', rf.envP.set x pv_res, rf.envH.set x ty (Word.i64 bv), rf.extH, rf.ghostH⟩
                have hjsc' : JpsScopeIn
                    ((jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map
                      JpEntry.info) ctx' := by
                  simp; exact jpsScopeIn_put hnd1 (jpsScopeIn_applyArgs hrc.2.1 happ hjsc)
                have hjok' := jpsOk_let_step (rf' := rf') (ρP' := ρP.set x pv_res) hjok
                  ⟨fun z hz => by
                    change Option.map RcVar.ty ((ctx1.bindBorrowed x ty p? pers).get? z) =
                        Option.map RcVar.ty (rf.ctx.get? z) ∧
                      (Option.map RcVar.isLive ((ctx1.bindBorrowed x ty p? pers).get? z) =
                          some true →
                        Option.map RcVar.isLive (rf.ctx.get? z) = some true)
                    rw [get?_bindBorrowed_ne ctx1 hnd1 hz ty p? pers]
                    exact (applyArgs_ctx_props hrc.2.1 happ).1 z,
                  fun p hp _ => by
                    have hp0 := (applyArgs_ctx_props hrc.2.1 happ).2.1 p hp
                    exact ⟨hp0, (binderFreshOwned_pred_ne hfr hp0).2⟩⟩
                  (fun z hz => by simp [rf', PValEnv.set, HValEnv.set, hz]) rfl
                exact hcont (rf' := rf') (ρP' := ρP.set x pv_res) (pv := pv_res) (rw := Word.i64 bv)
                  hK rfl rfl rfl rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
                  (shadowSmWf_filter_ne hsmwf) h12 hres hjsc' hjok' rfl
            | owned =>
              have hctx'_eq : ctx' = ctx1.bindOwned x ty := by
                unfold checkVal at hcv
                p_reduce_opt_match at hcv
                rw [hnone] at hcv; p_reduce_opt_match at hcv
                rw [hsig] at hcv; p_reduce_opt_match at hcv
                rw [happ] at hcv; p_reduce_opt_match at hcv
                cases hcv; rfl
              subst hctx'_eq
              have hnot_arr : (f == "Array.get!InternalBorrowed") = false := by
                by_cases heq : f = "Array.get!InternalBorrowed"
                · have hsp : splitDot "Array.get!InternalBorrowed" =
                      ["Array", "get!InternalBorrowed"] := rfl
                  generalize hlen : as.length = ar at hsig
                  unfold primRcSig primRcSig.match_21 primRcSig.match_13 at hsig
                  rw [heq, hsp] at hsig
                  try dsimp only [RcCtx.applyArgs._sparseCasesOn_1,
                    RcCtx.applyArgs._sparseCasesOn_2, isPrimName._sparseCasesOn_1,
                    isPrimName._sparseCasesOn_2] at hsig
                  repeat (first
                    | rw [dite_eq_left rfl] at hsig
                    | rw [dite_eq_right (by decide)] at hsig)
                  try dsimp only [RcCtx.applyArgs._sparseCasesOn_1,
                    RcCtx.applyArgs._sparseCasesOn_2, isPrimName._sparseCasesOn_1,
                    isPrimName._sparseCasesOn_2] at hsig
                  by_cases h4 : ar = 4
                  · subst h4; rw [dite_eq_left rfl] at hsig; dsimp only at hsig; cases hsig
                  · rw [dite_eq_right h4] at hsig; cases hsig
                · simp [heq]
              simp only [hnot_arr, Bool.false_eq_true, ↓reduceIte] at hpost
              have hjsc' : JpsScopeIn ((jpsOk.map fun e => { e with mutVars := x :: e.mutVars }).map
                  JpEntry.info) (ctx1.bindOwned x ty) := by
                simp; exact jpsScopeIn_put (applyArgs_nodup hrc.2.1 happ)
                  (jpsScopeIn_applyArgs hrc.2.1 happ hjsc)
              have hjok_of : ∀ (rw' : Word),
                  let rf' : RcFrame :=
                    ⟨ctx1.bindOwned x ty, rf.envP.set x pv_res, rf.envH.set x ty rw',
                      rf.extH, rf.ghostH⟩
                  JpsOk rt rf0 σ0 Jp Jh
                    (jpsOk.map fun e => { e with mutVars := x :: e.mutVars })
                    rf' (ρP.set x pv_res) jumps := fun rw' =>
                jpsOk_let_step (rf' := ⟨ctx1.bindOwned x ty, rf.envP.set x pv_res,
                    rf.envH.set x ty rw', rf.extH, rf.ghostH⟩)
                  (ρP' := ρP.set x pv_res) hjok
                  (ctx_step_props_applyArgs_bindOwned hrc.2.1 happ hfr ty)
                  (fun z hz => by simp [PValEnv.set, HValEnv.set, hz]) rfl
              have hnonPtr : ∀ {rw' : Word},
                  (¬ty.isScalar = true → ∃ bv, rw' = Word.i64 bv ∧ bv &&& 1#64 ≠ 0#64) →
                  ValRep ty pv_res rw' σ.objs → Kh rw' σ := @fun rw' htag hvr' => by
                have rc1 := rcInv_applyArgs_step hrc hcl hpo happ hnost
                have hsteps := bind_nonPtr_step_invs rc1.2.1 rc1.2.2.1 rc1.2.2.2
                  (noRcCorrect_applyArgs hrc.2.1 hno as borrows happ)
                  (parentChildBacked_applyArgs hrc.2.1 hcl happ hpcb)
                  (sharedTargetsHeap_applyArgs hrc.2.1 hsth happ) hhih
                  (entryPres_applyArgs hrc.2.1 hcl happ hep)
                  (sharedBool_applyArgs hrc.2.1 hsbv hsbp happ).2
                  (exclCtorHeap_applyArgs hrc.2.1 hex happ)
                  (shadowOk_applyArgs hrc.2.1 hsh happ)
                  (binderFreshOwned_applyArgs hrc.2.1 hcl happ hfr)
                  hvr' htag
                rcases hsteps with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
                exact hcont (rf' := ⟨ctx1.bindOwned x ty, rf.envP.set x pv_res,
                    rf.envH.set x ty rw', rf.extH, rf.ghostH⟩)
                  (ρP' := ρP.set x pv_res) (pv := pv_res) (rw := rw')
                  hK rfl rfl rfl rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
                  (shadowSmWf_filter_ne hsmwf) h12 hres hjsc' (hjok_of rw') rfl
              by_cases hpm : (f == "Array.propagateMark" || f == "ByteArray.propagateMark" ||
                  f == "String.propagateMark") = true
              · simp only [hpm, ↓reduceIte] at hpost
                have hty_nrc : ty.needsRc = true := by
                  unfold perceusPrimRetWf at hprw
                  simp only [Bool.or_eq_true, beq_iff_eq] at hpm
                  rcases hpm with (rfl | rfl) | rfl <;> exact hprw
                cases hlast_a : as.getLast? with
                | none =>
                  cases as with
                  | nil =>
                    have he0 : rf.envH.evalArgsOwn [] = some [] := rfl
                    rw [he0] at hevh; cases hevh; simp at hpost
                  | cons hd tl => simp [List.getLast?] at hlast_a
                | some a_last =>
                  have hev_last := evalArgsOwn_getLast? hevh hlast_a hpost
                  cases a_last with
                  | erased =>
                    have hrw : rw = Word.i64 1#64 := by
                      change some (Word.i64 1#64) = some rw at hev_last; cases hev_last; rfl
                    subst hrw; exact hnonPtr (fun _ => ⟨1#64, rfl, by decide⟩) hvr
                  | var y =>
                    have hmem_last : (.var y : LcArg) ∈ as := List.mem_of_getLast? hlast_a
                    rcases hlive (.var y) hmem_last with h_abs | ⟨z, vy, heq_y, hgety, hlive_y⟩
                    · cases h_abs
                    · cases heq_y
                      have hsig_pm := propagateMark_sig_args hpw hsig hpaw hpm
                      have hns_y : ¬vy.ty.isScalar = true := by
                        have hm := List.all_eq_true.mp hsig_pm.2 (.var y) hmem_last
                        dsimp only at hm; rw [hgety] at hm; dsimp only at hm
                        intro hsc; rw [hsc] at hm; cases hm
                      obtain ⟨_, w_y, _, hhy, hvr_y, _⟩ :=
                        hrc.2.2.2.1 vy (RcCtx.get?_mem hgety).1 hlive_y
                      rw [(RcCtx.get?_mem hgety).2] at hhy
                      have hw_eq : w_y = rw := by simpa [HValEnv.evalArgOwn, hhy] using hev_last
                      subst hw_eq
                      unfold ValRep at hvr_y
                      simp only [Bool.eq_false_iff.mpr hns_y, Bool.false_eq_true, ↓reduceIte]
                        at hvr_y
                      rcases hvr_y with ⟨bv, rfl, _⟩
                      by_cases hev_bv : bv &&& 1#64 = 0#64
                      · have hlast_b : borrows.getLast? = some false := hsig_pm.1
                        have hsteps := propagateMark_step_invs hrc hcl hpo hno hpcb hsth hhih hep
                          hsbv hsbp hex hsh hfr happ hnost hty_nrc hgety hlive_y hns_y
                          (primRcSig_len hsig).symm hlast_a hlast_b hhy hev_bv hvr
                        rcases hsteps with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
                        exact hcont (rf' := ⟨ctx1.bindOwned x ty, rf.envP.set x pv_res,
                            rf.envH.set x ty (Word.i64 bv), rf.extH, rf.ghostH⟩)
                          (ρP' := ρP.set x pv_res) (pv := pv_res)
                          (rw := Word.i64 bv) hK rfl rfl rfl rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
                          (shadowSmWf_filter_ne hsmwf) h12 hres hjsc' (hjok_of (Word.i64 bv)) rfl
                      · exact hnonPtr (fun _ => ⟨bv, rfl, hev_bv⟩) hvr
              · simp only [hpm, Bool.false_eq_true, ↓reduceIte] at hpost
                exact hnonPtr hpost hvr
