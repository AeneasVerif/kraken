module

public import LeanQbe.T.LeanLCNF.Passes.Control.JpSubst

/-!
# Verified LCNF Join-Point Elimination & Single-Use Inlining Pass (`JpInline`)

Implements and proves sound (`<= std3` directly against `LeanLCNF.LExprSem`, without `NoPanic`):
- **`UnusedJpElim`**: eliminates dead join points (`.jp j ps b k` where `countJmp j k == 0`).
- **`JoinPointInline`**: inlines single-use non-recursive join points (`countJmp j k == 1` and
  `countJmp j b == 0`) directly into their unique `.jmp j as` site with fresh binder
  alpha-renaming and alpha-safe variable substitution (`substVarCode`).
- Control-flow metrics (`jpCount`, `jmpCount`, `casesCount`, `casesAltCount`, `letCount`) across
  `LcCode`, `LcDecl`, and `LcModule`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.Control

open LeanQbe.T
open LeanQbe.T.Frontend.C0
  (LExpr LVar LArg LOp LFlatCtx TFlatFn VEnv JEnv evalArgs lBlockIds lBlockSig)
open LeanQbe.T.LeanLCNF

/-! ## 1. Control-Flow Metrics and Join-Point / Variable Queries -/

mutual
/-- Number of `.jp` declarations in `LcCode`. -/
@[expose] def jpCount : LcCode → Nat
  | .jp _ _ b k => 1 + jpCount b + jpCount k
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k | .del _ k => jpCount k
  | .cases _ alts => jpCountAlts alts
  | .jmp _ _ | .ret _ | .unreach => 0

@[expose] def jpCountAlts : List (LcPat × LcCode) → Nat
  | [] => 0
  | (_, b) :: rest => jpCount b + jpCountAlts rest
end

mutual
/-- Number of `.jmp` sites in `LcCode`. -/
@[expose] def jmpCount : LcCode → Nat
  | .jmp _ _ => 1
  | .jp _ _ b k => jmpCount b + jmpCount k
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k | .del _ k => jmpCount k
  | .cases _ alts => jmpCountAlts alts
  | .ret _ | .unreach => 0

@[expose] def jmpCountAlts : List (LcPat × LcCode) → Nat
  | [] => 0
  | (_, b) :: rest => jmpCount b + jmpCountAlts rest
end

mutual
/-- Number of `.cases` dispatches in `LcCode`. -/
@[expose] def casesCount : LcCode → Nat
  | .cases _ alts => 1 + casesCountAlts alts
  | .jp _ _ b k => casesCount b + casesCount k
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k | .del _ k => casesCount k
  | .jmp _ _ | .ret _ | .unreach => 0

@[expose] def casesCountAlts : List (LcPat × LcCode) → Nat
  | [] => 0
  | (_, b) :: rest => casesCount b + casesCountAlts rest
end

mutual
/-- Total number of `.cases` alternative branches across `LcCode`. -/
@[expose] def casesAltCount : LcCode → Nat
  | .cases _ alts => alts.length + casesAltCountAlts alts
  | .jp _ _ b k => casesAltCount b + casesAltCount k
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k | .del _ k => casesAltCount k
  | .jmp _ _ | .ret _ | .unreach => 0

@[expose] def casesAltCountAlts : List (LcPat × LcCode) → Nat
  | [] => 0
  | (_, b) :: rest => casesAltCount b + casesAltCountAlts rest
end

mutual
/-- Number of `.let_` bindings in `LcCode`. -/
@[expose] def letCount : LcCode → Nat
  | .let_ _ _ _ k => 1 + letCount k
  | .jp _ _ b k => letCount b + letCount k
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k | .del _ k => letCount k
  | .cases _ alts => letCountAlts alts
  | .jmp _ _ | .ret _ | .unreach => 0

@[expose] def letCountAlts : List (LcPat × LcCode) → Nat
  | [] => 0
  | (_, b) :: rest => letCount b + letCountAlts rest
end

/-- Module-level sum of `.jp` counts. -/
@[expose] def moduleJpCount (m : LcModule) : Nat :=
  m.decls.foldl (fun acc d => acc + jpCount d.body) 0

/-- Module-level sum of `.jmp` counts. -/
@[expose] def moduleJmpCount (m : LcModule) : Nat :=
  m.decls.foldl (fun acc d => acc + jmpCount d.body) 0

/-- Module-level sum of `.cases` counts. -/
@[expose] def moduleCasesCount (m : LcModule) : Nat :=
  m.decls.foldl (fun acc d => acc + casesCount d.body) 0

/-- Module-level sum of `.cases` alternative counts. -/
@[expose] def moduleCasesAltCount (m : LcModule) : Nat :=
  m.decls.foldl (fun acc d => acc + casesAltCount d.body) 0

/-- Module-level sum of `.let_` counts. -/
@[expose] def moduleLetCount (m : LcModule) : Nat :=
  m.decls.foldl (fun acc d => acc + letCount d.body) 0

mutual
/-- Sink `.jp j ps' b'` down `k` right onto its unique `.jmp j as` site (proof intermediate). -/
def sinkJpToJmp (j : Nat) (ps' : List LcParam) (b' : LcCode) : LcCode → Option LcCode
  | .jmp j' as =>
    if j == j' then
      if as.length == ps'.length then some (.jp j ps' b' (.jmp j as)) else none
    else none
  | .let_ x ty v k₁ =>
    if codeUsesVar x b' then none
    else (sinkJpToJmp j ps' b' k₁).map (.let_ x ty v ·)
  | .jp j' ps₁ b₁ k₁ =>
    if j == j' || !(countJmp j' b' == 0) then none
    else if countJmp j b₁ == 1 && countJmp j k₁ == 0 then
      if ps₁.all (fun p => !codeUsesVar p.id b') then
        (sinkJpToJmp j ps' b' b₁).map (.jp j' ps₁ · k₁)
      else none
    else if countJmp j b₁ == 0 && countJmp j k₁ == 1 then
      (sinkJpToJmp j ps' b' k₁).map (.jp j' ps₁ b₁ ·)
    else none
  | .cases x alts => (sinkJpToJmpAlts j ps' b' alts).map (.cases x ·)
  | .oset x i y k₁ => (sinkJpToJmp j ps' b' k₁).map (.oset x i y ·)
  | .uset x i y k₁ => (sinkJpToJmp j ps' b' k₁).map (.uset x i y ·)
  | .sset x n o y t k₁ => (sinkJpToJmp j ps' b' k₁).map (.sset x n o y t ·)
  | .setTag x c k₁ => (sinkJpToJmp j ps' b' k₁).map (.setTag x c ·)
  | .inc x n c k₁ => (sinkJpToJmp j ps' b' k₁).map (.inc x n c ·)
  | .dec x n c k₁ => (sinkJpToJmp j ps' b' k₁).map (.dec x n c ·)
  | .del x k₁ => (sinkJpToJmp j ps' b' k₁).map (.del x ·)
  | .ret _ | .unreach => none

def sinkJpToJmpAlts (j : Nat) (ps' : List LcParam) (b' : LcCode) :
    List (LcPat × LcCode) → Option (List (LcPat × LcCode))
  | [] => none
  | (p, b₁) :: rest =>
    if countJmp j b₁ == 1 && countJmpAlts j rest == 0 then
      (sinkJpToJmp j ps' b' b₁).map fun b₁' => (p, b₁') :: rest
    else if countJmp j b₁ == 0 then
      (sinkJpToJmpAlts j ps' b' rest).map fun rest' => (p, b₁) :: rest'
    else none
end

mutual
/-- Inline `(ps', b')` directly into the unique `.jmp j as` site inside `k`. -/
@[expose] def inlineJmpSite (j : Nat) (ps' : List LcParam) (b' : LcCode) : LcCode → Option LcCode
  | .jmp j' as =>
    if j == j' then
      if as.length == ps'.length then some (bindParams ps' as b') else none
    else none
  | .let_ x ty v k₁ =>
    if codeUsesVar x b' then none
    else (inlineJmpSite j ps' b' k₁).map (mkLetKeepTail x ty v k₁ ·)
  | .jp j' ps₁ b₁ k₁ =>
    if j == j' || !(countJmp j' b' == 0) then none
    else if countJmp j b₁ == 1 && countJmp j k₁ == 0 then
      if ps₁.all (fun p => !codeUsesVar p.id b') then
        (inlineJmpSite j ps' b' b₁).map (.jp j' ps₁ · k₁)
      else none
    else if countJmp j b₁ == 0 && countJmp j k₁ == 1 then
      (inlineJmpSite j ps' b' k₁).map (.jp j' ps₁ b₁ ·)
    else none
  | .cases x alts => (inlineJmpSiteAlts j ps' b' alts).map (.cases x ·)
  | .oset x i y k₁ => (inlineJmpSite j ps' b' k₁).map (.oset x i y ·)
  | .uset x i y k₁ => (inlineJmpSite j ps' b' k₁).map (.uset x i y ·)
  | .sset x n o y t k₁ => (inlineJmpSite j ps' b' k₁).map (.sset x n o y t ·)
  | .setTag x c k₁ => (inlineJmpSite j ps' b' k₁).map (.setTag x c ·)
  | .inc x n c k₁ => (inlineJmpSite j ps' b' k₁).map (.inc x n c ·)
  | .dec x n c k₁ => (inlineJmpSite j ps' b' k₁).map (.dec x n c ·)
  | .del x k₁ => (inlineJmpSite j ps' b' k₁).map (.del x ·)
  | .ret _ | .unreach => none

@[expose] def inlineJmpSiteAlts (j : Nat) (ps' : List LcParam) (b' : LcCode) :
    List (LcPat × LcCode) → Option (List (LcPat × LcCode))
  | [] => none
  | (p, b₁) :: rest =>
    if countJmp j b₁ == 1 && countJmpAlts j rest == 0 then
      (inlineJmpSite j ps' b' b₁).map fun b₁' => (p, b₁') :: rest
    else if countJmp j b₁ == 0 then
      (inlineJmpSiteAlts j ps' b' rest).map fun rest' => (p, b₁) :: rest'
    else none
end

mutual
/-- Bottom-up dead join-point elimination (`UnusedJpElim`) and single-use non-recursive join-point
inlining (`JoinPointInline`) across `LcCode`. -/
@[expose] def jpInline : LcCode → LcCode
  | .let_ x ty v k => mkLetKeepTail x ty v k (jpInline k)
  | .jp j ps b k =>
    let b_opt := jpInline b
    let k_opt := jpInline k
    if countJmp j k_opt == 0 then
      k_opt
    else if countJmp j k_opt == 1 && countJmp j b_opt == 0 && paramsDistinct ps then
      let base := Nat.max j (Nat.max (maxIdParams ps)
        (Nat.max (maxIdCode b_opt) (maxIdCode k_opt))) + 1
      let (ps', σ₀, next₀) := freshParams [] base ps
      let (b', _) := alphaRenameCode σ₀ [] next₀ b_opt
      match inlineJmpSite j ps' b' k_opt with
      | some inlined => inlined
      | none => .jp j ps b_opt k_opt
    else
      .jp j ps b_opt k_opt
  | .jmp j as => .jmp j as
  | .cases x alts => .cases x (jpInlineAlts alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i y k => .oset x i y (jpInline k)
  | .uset x i y k => .uset x i y (jpInline k)
  | .sset x n o y t k => .sset x n o y t (jpInline k)
  | .setTag x c k => .setTag x c (jpInline k)
  | .inc x n c k => .inc x n c (jpInline k)
  | .dec x n c k => .dec x n c (jpInline k)
  | .del x k => .del x (jpInline k)

/-- Apply `jpInline` across `cases` alternatives. -/
@[expose] def jpInlineAlts : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest => (p, jpInline b) :: jpInlineAlts rest
end

/-- Apply `jpInline` to one declaration. -/
@[expose] def jpInlineDecl (d : LcDecl) : LcDecl :=
  { d with body := jpInline d.body }

/-- Apply `jpInline` across a whole module. -/
@[expose] def jpInlineModule (m : LcModule) : LcModule :=
  { m with decls := m.decls.map jpInlineDecl }

/-! ## 2. `JpSim.sink_jp_to_jmp`, `sinkJpToJmp_to_inlineJmpSite`, and `jpInline_sound` -/

private theorem lmBind_mp {α β : Type} {m : LM α} {f : α → LM β} {n : Nat} {r : β × Nat}
    (h : (m >>= f).run n = .ok r) : ∃ a n₁, m.run n = .ok (a, n₁) ∧ (f a).run n₁ = .ok r := by
  dsimp only [StateT.run, Bind.bind, StateT.bind, Except.bind] at h
  cases hm : m.run n with
  | error e => rw [show m n = .error e from hm] at h; cases h
  | ok p => rw [show m n = .ok p from hm] at h; exact ⟨p.1, p.2, rfl, h⟩

private theorem lmBind_mpr {α β : Type} {m : LM α} {f : α → LM β} {n : Nat} {r : β × Nat}
    {a : α} {n₁ : Nat} (hm : m.run n = .ok (a, n₁)) (hf : (f a).run n₁ = .ok r) :
    (m >>= f).run n = .ok r := by
  dsimp only [StateT.run, Bind.bind, StateT.bind, Except.bind]
  rw [show m n = .ok (a, n₁) from hm]; exact hf

private theorem lmPure_eq {α : Type} {a b : α} {n m : Nat}
    (h : (pure a : LM α).run n = .ok (b, m)) : a = b ∧ n = m :=
  Prod.mk.inj (Except.ok.inj h)

private theorem lmFresh_eq {a n m : Nat} (h : fresh.run n = .ok (a, m)) : n = a ∧ n + 1 = m :=
  Prod.mk.inj (Except.ok.inj h)

private theorem ne_of_beq_false {a b : Nat} (h : (a == b) = false) : a ≠ b :=
  fun he => by rw [he, beq_self_eq_true] at h; cases h

private def wrapIg (cfg : Option (Nat × List LVar × LExpr)) (act : LM LExpr) : LM LExpr :=
  act >>= fun e => pure (optIg cfg e)

private theorem wrapIg_run_mp {cfg} {act : LM LExpr} {m : Nat} {e : LExpr} {m' : Nat}
    (hw : (wrapIg cfg act).run m = .ok (e, m')) :
    ∃ e₁, act.run m = .ok (e₁, m') ∧ optIg cfg e₁ = e := by
  obtain ⟨e₁, s, h1, hp⟩ := lmBind_mp hw
  obtain ⟨rfl, rfl⟩ := lmPure_eq hp
  exact ⟨e₁, h1, rfl⟩

private theorem wrapIg_track {cfg} {env : LEnv} {c : LCtx} {code : LcCode} {base u : Nat}
    (hbu : base ≤ u) :
    LMTrack cfg base u (lowerCode env c code) (wrapIg cfg (lowerCode env c code)) := by
  intro _ _ e₁ u' h
  obtain ⟨hle, hge⟩ := lowerCode_bindersGe env code c u h
  exact ⟨hle, lExprBindersGe_mono hbu e₁ hge, lmBind_mpr h rfl⟩

private theorem lm_wrapIg_of_track {cfg} {base m : Nat} {act₁ act₂ : LM LExpr}
    (hcfg : optIgBelow cfg base) (hbm : base ≤ m) (ht : LMTrack cfg base m act₁ act₂) :
    ∀ {e m'}, (wrapIg cfg act₁).run m = .ok (e, m') → act₂.run m = .ok (e, m') := by
  intro e m' hw
  obtain ⟨e₁, h1, rfl⟩ := wrapIg_run_mp hw
  exact (ht hcfg hbm h1).2.2

private theorem LMSim.of_left_ok_imp {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₁' a₂ : LM LExpr}
    (himp : ∀ {e m'}, a₁.run n₁ = .ok (e, m') → a₁'.run n₁ = .ok (e, m'))
    (hs : LMSim false P n₁ n₂ a₁' a₂) : LMSim false P n₁ n₂ a₁ a₂ :=
  fun h => hs (himp h)

private theorem LMSim.of_sim_left_imp {P : EnvPred} {n₁ n₂ : Nat} {a₁ a₁' a₂ : LM LExpr}
    (hs : LMSim false P n₁ n₂ a₁' a₂)
    (himp : ∀ {e m'}, a₁.run n₁ = .ok (e, m') → a₁'.run n₁ = .ok (e, m')) :
    LMSim false P n₁ n₂ a₁ a₂ :=
  fun h => hs (himp h)

private theorem mapM_param_freshVar_eq :
    ∀ ps : List LcParam,
      (ps.mapM fun p => freshVar p.ty.toTTy) = (ps.map (·.ty.toTTy)).mapM freshVar
  | [] => rfl
  | _ :: ps => by simp only [List.map_cons, List.mapM_cons, mapM_param_freshVar_eq ps]

private theorem mapM_param_freshVar_run (ps : List LcParam) (m : Nat) :
    (ps.mapM fun p => freshVar p.ty.toTTy).run m =
      .ok (mkFreshVars (ps.map (·.ty.toTTy)) m, m + (ps.map (·.ty.toTTy)).length) := by
  rw [mapM_param_freshVar_eq ps]; exact mapM_freshVar_run _ m

private theorem map_ty_toTTy_eq :
    ∀ ps : List LcParam, (ps.map (·.ty)).map LcTy.toTTy = ps.map (·.ty.toTTy)
  | [] => rfl
  | _ :: ps => by simp only [List.map_cons, map_ty_toTTy_eq ps]

private theorem bindAll_jps_loop :
    ∀ (qs : List LcParam) (rs : List LArg) (ctx : LCtx),
      (ctx.bindAll qs rs).jps = ctx.jps ∧ (ctx.bindAll qs rs).loop? = ctx.loop?
  | [], _, _ | _ :: _, [], _ => ⟨rfl, rfl⟩
  | q :: qs, r :: rs, ctx => bindAll_jps_loop qs rs (ctx.bind q.id r q.ty)

private theorem bindAll_jps_cons (entry : Nat × Nat × List LcTy) :
    ∀ (qs : List LcParam) (rs : List LArg) (ctx : LCtx),
      ({ ctx with jps := entry :: ctx.jps }).bindAll qs rs =
      { ctx.bindAll qs rs with jps := entry :: (ctx.bindAll qs rs).jps }
  | [], _, _ | _ :: _, [], _ => rfl
  | q :: qs, r :: rs, ctx => bindAll_jps_cons entry qs rs (ctx.bind q.id r q.ty)

private theorem bindAll_fields_eq :
    ∀ (qs : List LcParam) (as₀ : List LArg) (ca : LCtx),
      (ca.bindAll qs as₀).jps = ca.jps ∧ (ca.bindAll qs as₀).fn = ca.fn ∧
      (ca.bindAll qs as₀).rt = ca.rt ∧ (ca.bindAll qs as₀).retTy = ca.retTy ∧
      (ca.bindAll qs as₀).params = ca.params ∧ (ca.bindAll qs as₀).loop? = ca.loop?
  | [], _, _ | _ :: _, [], _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | q :: qs, a₀ :: as₀, ca => bindAll_fields_eq qs as₀ (ca.bind q.id a₀ q.ty)

private theorem mapM_zip_argAt_eq_of_fn_vars {c₁ c₂ : LCtx}
    (hfn : c₁.fn = c₂.fn) (hvars : c₁.vars = c₂.vars) :
    ∀ (as₀ : List LcArg) (tys₀ : List LcTy),
      ((as₀.zip tys₀).mapM fun (a, t) => argAt c₁ a t) =
      ((as₀.zip tys₀).mapM fun (a, t) => argAt c₂ a t)
  | [], _ | _ :: _, [] => rfl
  | a₀ :: as₀, t₀ :: tys₀ => by
    simp only [List.zip_cons_cons, List.mapM_cons]
    have ha₀ : argAt c₁ a₀ t₀ = argAt c₂ a₀ t₀ := by
      cases a₀ with
      | erased => rfl
      | var z => dsimp only [argAt, LCtx.var]; rw [hfn, hvars]
    rw [ha₀, mapM_zip_argAt_eq_of_fn_vars hfn hvars as₀ tys₀]

private theorem freshParams_next_le :
    ∀ (ps : List LcParam) (s : List (Nat × Nat)) (m : Nat), m ≤ (freshParams s m ps).2.2
  | [], _, _ => Nat.le_refl _
  | p :: ps, s, m => by
    dsimp only [freshParams]
    exact Nat.le_trans (Nat.le_succ m) (freshParams_next_le ps ((p.id, m) :: s) (m + 1))

private theorem selfTailJump?_some_eq {c : LCtx} {x : Nat} {ty : LcTy} {v : LcVal} {k : LcCode}
    {jump : LM LExpr} (hst : selfTailJump? c (.let_ x ty v k) = some jump) :
    ∃ lbl f as, c.loop? = some lbl ∧ v = .fap f as ∧
      jump = ((as.zip c.params).mapM fun (a, t) => argAt c a t) >>=
        fun args => pure (.jump lbl (c.params.map LcTy.toTTy) args) := by
  cases v with
  | fap f as =>
    dsimp only [selfTailJump?] at hst
    cases hl : c.loop? with
    | none => rw [hl] at hst; cases hst
    | some lbl =>
      rw [hl] at hst; dsimp only at hst
      by_cases his : isSelfTail c.fn c.params.length (.let_ x ty (.fap f as) k) = true
      · rw [ite_eq_left his] at hst; injection hst with hj
        exact ⟨lbl, f, as, rfl, rfl, hj.symm⟩
      · rw [ite_eq_right his] at hst; cases hst
  | _ => cases hst

private theorem track_bind_cvar {cfg : Option (Nat × List LVar × LExpr)} {base m : Nat}
    {c : LCtx} {x : Nat} {f₁ f₂ : LArg × LcTy → LM LExpr}
    (hf : ∀ p, LMTrack cfg base m (f₁ p) (f₂ p)) :
    LMTrack cfg base m (c.var x >>= f₁) (c.var x >>= f₂) := by
  intro hcfg hbm e₁ m' h
  obtain ⟨p, s, hxv, h1⟩ := lmBind_mp h
  obtain ⟨rfl, _⟩ := cvar_run_eq c x m hxv
  obtain ⟨hle, hge, h1'⟩ := hf p hcfg hbm h1
  exact ⟨hle, hge, lmBind_mpr hxv h1'⟩

private theorem track_bind_argAt {cfg : Option (Nat × List LVar × LExpr)} {base m : Nat}
    {c : LCtx} {y : LcArg} {t : LcTy} {f₁ f₂ : LArg → LM LExpr}
    (hf : ∀ ya, LMTrack cfg base m (f₁ ya) (f₂ ya)) :
    LMTrack cfg base m (argAt c y t >>= f₁) (argAt c y t >>= f₂) := by
  intro hcfg hbm e₁ m' h
  obtain ⟨ya, s, hyv, h1⟩ := lmBind_mp h
  obtain ⟨rfl, _⟩ := argAt_run_eq c y t m hyv
  obtain ⟨hle, hge, h1'⟩ := hf ya hcfg hbm h1
  exact ⟨hle, hge, lmBind_mpr hyv h1'⟩

mutual
private theorem lowerCode_noJump_track (env : LEnv) (n : Nat) (pvs : List LVar) (eb₁ : LExpr) :
    ∀ (code : LcCode) (c : LCtx) (q₁ m : Nat),
      n < q₁ → q₁ ≤ m →
      (∀ j₀ l₀ ts₀, c.jps.lookup j₀ = some (l₀, ts₀) → l₀ ≠ n) →
      (∀ l₀, c.loop? = some l₀ → l₀ ≠ n) →
      LMTrack (some (n, pvs, eb₁)) q₁ m (lowerCode env c code) (lowerCode env c code)
  | .let_ x ty v k, c, q₁, m, hnq, hqm, hjps, hloop => by
    intro _ _ e₁ m' h
    dsimp only [lowerCode] at h ⊢
    cases hst : selfTailJump? c (.let_ x ty v k) with
    | some jump =>
      rw [hst] at h
      obtain ⟨l₀, f, as, hl, rfl, rfl⟩ := selfTailJump?_some_eq hst
      obtain ⟨args, s, ha, hp⟩ := lmBind_mp h
      obtain ⟨rfl, _, _⟩ := mapM_zip_argAt_run_eq c as c.params ha
      obtain ⟨rfl, rfl⟩ := lmPure_eq hp
      have hig : optIg (some (n, pvs, eb₁)) (.jump l₀ (c.params.map LcTy.toTTy) args) =
          .jump l₀ (c.params.map LcTy.toTTy) args := by
        dsimp only [optIg, inlineGroupLExpr]
        rw [beq_eq_false_iff_ne.mpr (hloop l₀ hl), ite_eq_right Bool.false_ne_true]
      rw [hig]
      exact ⟨Nat.le_refl _, rfl, lmBind_mpr ha rfl⟩
    | none =>
      rw [hst] at h
      exact lowerVal_track env c ty v (some (n, pvs, eb₁)) q₁ m _ _
        (fun u hu r => lowerCode_noJump_track env n pvs eb₁ k (c.bind x r ty) q₁ u
          hnq (Nat.le_trans hqm hu) hjps hloop)
        hnq hqm h
  | .jp j₁ ps₁ b₁ k₁, c, q₁, m, hnq, hqm, hjps, hloop => by
    intro _ _ e₁ m' h
    dsimp only [lowerCode] at h ⊢
    let ts₁ := ps₁.map (·.ty.toTTy)
    obtain ⟨lbl, s, hlbl, h1⟩ := lmBind_mp h
    obtain ⟨rfl, rfl⟩ := lmFresh_eq hlbl
    obtain ⟨pvs₁, u, hpvs, h2⟩ := lmBind_mp h1
    rw [mapM_param_freshVar_run] at hpvs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hpvs)
    obtain ⟨eb, q, heb, h3⟩ := lmBind_mp h2
    obtain ⟨ek, r, hek, hp⟩ := lmBind_mp h3
    obtain ⟨rfl, rfl⟩ := lmPure_eq hp
    have hmn : m ≠ n := Nat.ne_of_gt (Nat.lt_of_lt_of_le hnq hqm)
    have hjps' : ∀ j₀ l₀ ts₀,
        (((j₁, m, ps₁.map (·.ty)) :: c.jps).lookup j₀) = some (l₀, ts₀) → l₀ ≠ n := by
      intro j₀ l₀ ts₀ hlu; dsimp only [List.lookup] at hlu
      cases hjj : j₀ == j₁
      · rw [hjj] at hlu; exact hjps j₀ l₀ ts₀ hlu
      · rw [hjj] at hlu; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hlu); exact hmn
    have hjl := bindAll_jps_loop ps₁ ((mkFreshVars ts₁ (m + 1)).map vArg)
      { c with jps := (j₁, m, ps₁.map (·.ty)) :: c.jps }
    have hqm1 : q₁ ≤ m + 1 := Nat.le_trans hqm (Nat.le_succ m)
    have hq_mlen : q₁ ≤ m + 1 + ts₁.length := Nat.le_trans hqm1 (Nat.le_add_right _ _)
    obtain ⟨hq, hgeb, heb'⟩ := lowerCode_noJump_track env n pvs eb₁ b₁
      ({ c with jps := (j₁, m, ps₁.map (fun (p : LcParam) => p.ty)) :: c.jps }.bindAll ps₁
        ((mkFreshVars ts₁ (m + 1)).map vArg))
      q₁ (m + 1 + ts₁.length)
      hnq hq_mlen (by rw [hjl.1]; exact hjps') (by rw [hjl.2]; exact hloop) hnq hq_mlen heb
    have hq_ge : q₁ ≤ q := Nat.le_trans hq_mlen hq
    obtain ⟨hr, hgek, hek'⟩ := lowerCode_noJump_track env n pvs eb₁ k₁
      { c with jps := (j₁, m, ps₁.map (fun (p : LcParam) => p.ty)) :: c.jps } q₁ q
      hnq hq_ge hjps' hloop hnq hq_ge hek
    rw [heb] at heb'; have heqb := (Prod.mk.inj (Except.ok.inj heb')).1.symm
    rw [hek] at hek'; have heqk := (Prod.mk.inj (Except.ok.inj hek')).1.symm
    refine ⟨Nat.le_trans (Nat.le_trans (Nat.le_succ m) (Nat.le_add_right _ _)) (Nat.le_trans hq hr),
      ?_, ?_⟩
    · dsimp only [lExprBindersGe, lBlocksBindersGe]
      rw [decide_eq_true hqm, mkFreshVars_all_ge ts₁ (m + 1) q₁ hqm1, hgeb, hgek]; rfl
    · have hig : optIg (some (n, pvs, eb₁)) (.group [(m, mkFreshVars ts₁ (m + 1), eb)] ek) =
          .group [(m, mkFreshVars ts₁ (m + 1), eb)] ek := by
        dsimp only [optIg, inlineGroupLExpr, inlineGroupLBlocks] at heqb heqk ⊢; rw [heqb, heqk]
      rw [hig]
      exact lmBind_mpr (a := m) (n₁ := m + 1) rfl
        (lmBind_mpr (mapM_param_freshVar_run ps₁ (m + 1)) (lmBind_mpr heb (lmBind_mpr hek rfl)))
  | .jmp j₁ as, c, q₁, m, _, _, hjps, _ => by
    intro _ _ e₁ m' h; dsimp only [lowerCode] at h ⊢
    cases hj : c.jps.lookup j₁ with
    | none => rw [hj] at h; cases h
    | some p =>
      rcases p with ⟨l₀, ts₀⟩; rw [hj] at h; dsimp only at h ⊢
      by_cases hbad : (as.length != ts₀.length) = true
      · rw [ite_eq_left hbad] at h; cases h
      · rw [ite_eq_right hbad] at h ⊢
        obtain ⟨args, s, ha, hp⟩ := lmBind_mp h
        obtain ⟨rfl, _, _⟩ := mapM_zip_argAt_run_eq c as ts₀ ha
        obtain ⟨rfl, rfl⟩ := lmPure_eq hp
        have hig : optIg (some (n, pvs, eb₁)) (.jump l₀ (ts₀.map LcTy.toTTy) args) =
            .jump l₀ (ts₀.map LcTy.toTTy) args := by
          dsimp only [optIg, inlineGroupLExpr]
          rw [beq_eq_false_iff_ne.mpr (hjps j₁ l₀ ts₀ hj), ite_eq_right Bool.false_ne_true]
        rw [hig]
        exact ⟨Nat.le_refl _, rfl, lmBind_mpr ha rfl⟩
  | .cases x alts, c, q₁, m, hnq, hqm, hjps, hloop =>
    lowerCases_track c x (lowerAlts_noJump_track env n pvs eb₁ alts c q₁ m hnq hqm hjps hloop)
  | .ret a, c, _, m, _, _, _, _ => by
    intro _ _ e₁ m' h; dsimp only [lowerCode] at h ⊢
    obtain ⟨r, s, hr, hp⟩ := lmBind_mp h
    obtain ⟨rfl, _⟩ := argAt_run_eq c a c.retTy m hr
    obtain ⟨rfl, rfl⟩ := lmPure_eq hp
    exact ⟨Nat.le_refl _, rfl, lmBind_mpr hr rfl⟩
  | .unreach, _, _, m, _, _, _, _ => by
    intro _ _ e₁ m' h; dsimp only [lowerCode] at h ⊢
    obtain ⟨rfl, rfl⟩ := lmPure_eq h
    exact ⟨Nat.le_refl _, rfl, rfl⟩
  | .oset _ i _ k, c, q₁, m, hnq, hqm, hjps, hloop =>
    track_bind_cvar fun ⟨xa, _⟩ => track_bind_argAt fun ya =>
      storeAt_track i64 ya xa (8 + 8 * i) (some (n, pvs, eb₁)) q₁ m _ _ fun w hw =>
        lowerCode_noJump_track env n pvs eb₁ k c q₁ w hnq (Nat.le_trans hqm hw) hjps hloop
  | .uset _ i _ k, c, q₁, m, hnq, hqm, hjps, hloop =>
    track_bind_cvar fun ⟨ya, _⟩ => track_bind_cvar fun ⟨xa, _⟩ =>
      storeAt_track i64 ya xa (8 + 8 * i) (some (n, pvs, eb₁)) q₁ m _ _ fun w hw =>
        lowerCode_noJump_track env n pvs eb₁ k c q₁ w hnq (Nat.le_trans hqm hw) hjps hloop
  | .sset _ m₀ o _ t k, c, q₁, m, hnq, hqm, hjps, hloop =>
    track_bind_argAt fun ya => track_bind_cvar fun ⟨xa, _⟩ =>
      storeAt_track t.toTTy ya xa (8 + 8 * m₀ + o) (some (n, pvs, eb₁)) q₁ m _ _ fun w hw =>
        lowerCode_noJump_track env n pvs eb₁ k c q₁ w hnq (Nat.le_trans hqm hw) hjps hloop
  | .setTag _ cidx k, c, q₁, m, hnq, hqm, hjps, hloop =>
    track_bind_cvar fun ⟨xa, _⟩ =>
      storeAt_track i8 (imm 8 cidx) xa 7 (some (n, pvs, eb₁)) q₁ m _ _ fun w hw =>
        lowerCode_noJump_track env n pvs eb₁ k c q₁ w hnq (Nat.le_trans hqm hw) hjps hloop
  | .inc _ m₀ chk k, c, q₁, m, hnq, hqm, hjps, hloop =>
    track_bind_cvar fun ⟨xa, xt⟩ =>
      emitInc_track xa xt m₀ chk (some (n, pvs, eb₁)) q₁ m _ _ fun w hw =>
        lowerCode_noJump_track env n pvs eb₁ k c q₁ w hnq (Nat.le_trans hqm hw) hjps hloop
  | .dec _ m₀ chk k, c, q₁, m, hnq, hqm, hjps, hloop =>
    track_bind_cvar fun ⟨xa, xt⟩ =>
      emitDec_track c.rt xa xt m₀ chk (some (n, pvs, eb₁)) q₁ m _ _ fun w hw =>
        lowerCode_noJump_track env n pvs eb₁ k c q₁ w hnq (Nat.le_trans hqm hw) hjps hloop
  | .del _ k, c, q₁, m, hnq, hqm, hjps, hloop =>
    track_bind_cvar fun ⟨xa, _⟩ =>
      call0_track "lcnf_free_obj" [i64, i64] [c.rt, xa] (some (n, pvs, eb₁)) q₁ m _ _ fun w hw =>
        lowerCode_noJump_track env n pvs eb₁ k c q₁ w hnq (Nat.le_trans hqm hw) hjps hloop

private theorem lowerAlts_noJump_track (env : LEnv) (n : Nat) (pvs : List LVar) (eb₁ : LExpr) :
    ∀ (alts : List (LcPat × LcCode)) (c : LCtx) (q₁ m : Nat),
      n < q₁ → q₁ ≤ m →
      (∀ j₀ l₀ ts₀, c.jps.lookup j₀ = some (l₀, ts₀) → l₀ ≠ n) →
      (∀ l₀, c.loop? = some l₀ → l₀ ≠ n) →
      AltsTrack (some (n, pvs, eb₁)) q₁ m (lowerAlts env c alts) (lowerAlts env c alts)
  | [], _, _, _, _, _, _, _ => trivial
  | (_, b) :: rest, c, q₁, m, hnq, hqm, hjps, hloop =>
    ⟨rfl, fun u hu =>
      lowerCode_noJump_track env n pvs eb₁ b c q₁ u hnq (Nat.le_trans hqm hu) hjps hloop,
     lowerAlts_noJump_track env n pvs eb₁ rest c q₁ m hnq hqm hjps hloop⟩
end

private def HasSunkJp (j n : Nat) (tys : List LcTy) (c₁_jp c₁ : LCtx) : Prop :=
  c₁_jp.fn = c₁.fn ∧ c₁_jp.rt = c₁.rt ∧ c₁_jp.retTy = c₁.retTy ∧
  c₁_jp.params = c₁.params ∧ c₁_jp.vars = c₁.vars ∧ c₁_jp.loop? = c₁.loop? ∧
  c₁_jp.jps.lookup j = some (n, tys) ∧
  (∀ j₀, j₀ ≠ j → c₁_jp.jps.lookup j₀ = c₁.jps.lookup j₀) ∧
  (∀ j₀ l₀ ts₀, c₁.jps.lookup j₀ = some (l₀, ts₀) → l₀ ≠ n) ∧
  (∀ l₀, c₁.loop? = some l₀ → l₀ ≠ n)

private theorem HasSunkJp.cvar_eq {j n : Nat} {tys : List LcTy} {c₁_jp c₁ : LCtx}
    (h : HasSunkJp j n tys c₁_jp c₁) (x : Nat) : c₁_jp.var x = c₁.var x := by
  dsimp only [LCtx.var]; rw [h.1, h.2.2.2.2.1]

private theorem HasSunkJp.argAt_eq {j n : Nat} {tys : List LcTy} {c₁_jp c₁ : LCtx}
    (h : HasSunkJp j n tys c₁_jp c₁) (a : LcArg) (t : LcTy) : argAt c₁_jp a t = argAt c₁ a t := by
  cases a with
  | erased => rfl
  | var z => dsimp only [argAt]; rw [h.cvar_eq z, h.1]

private theorem HasSunkJp.bind {j n : Nat} {tys : List LcTy} {c₁_jp c₁ : LCtx}
    (x : Nat) (r : LArg) (ty : LcTy) (h : HasSunkJp j n tys c₁_jp c₁) :
    HasSunkJp j n tys (c₁_jp.bind x r ty) (c₁.bind x r ty) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by dsimp only [LCtx.bind]; rw [h.2.2.2.2.1],
   h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

private theorem HasSunkJp.bindAll {j n : Nat} {tys : List LcTy} :
    ∀ (ps : List LcParam) (rs : List LArg) {c₁_jp c₁ : LCtx},
      HasSunkJp j n tys c₁_jp c₁ →
      HasSunkJp j n tys (c₁_jp.bindAll ps rs) (c₁.bindAll ps rs)
  | [], _, _, _, h | _ :: _, [], _, _, h => h
  | p :: ps, r :: rs, _, _, h => HasSunkJp.bindAll ps rs (h.bind p.id r p.ty)

private theorem HasSunkJp.pushJp {j n : Nat} {tys : List LcTy} {c₁_jp c₁ : LCtx}
    (j' m₁ : Nat) (tys' : List LcTy) (hne_j : j ≠ j') (hne_n : m₁ ≠ n)
    (h : HasSunkJp j n tys c₁_jp c₁) :
    HasSunkJp j n tys
      { c₁_jp with jps := (j', m₁, tys') :: c₁_jp.jps }
      { c₁ with jps := (j', m₁, tys') :: c₁.jps } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
   by dsimp only [List.lookup]; rw [beq_eq_false_iff_ne.mpr hne_j]; exact h.2.2.2.2.2.2.1,
   fun j₀ hj₀ => by
     dsimp only [List.lookup]
     cases j₀ == j'
     · exact h.2.2.2.2.2.2.2.1 j₀ hj₀
     · rfl,
   fun j₀ l₀ ts₀ hlu => by
     dsimp only [List.lookup] at hlu
     cases hjj : j₀ == j'
     · rw [hjj] at hlu; exact h.2.2.2.2.2.2.2.2.1 j₀ l₀ ts₀ hlu
     · rw [hjj] at hlu; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hlu); exact hne_n,
   h.2.2.2.2.2.2.2.2.2⟩

private theorem HasSunkJp.toJpEq {j n : Nat} {tys : List LcTy} {c₁_jp c₁ : LCtx}
    (h : HasSunkJp j n tys c₁_jp c₁) :
    LCtxJpEq (fun j₀ => !(j₀ == j)) c₁_jp c₁ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
   fun j₀ hj₀ => h.2.2.2.2.2.2.2.1 j₀ (fun he => by
     dsimp only at hj₀; rw [he, beq_self_eq_true] at hj₀; cases hj₀)⟩

private theorem wrapIg_noJump_sim (env : LEnv) {j n q₁ m₁ m₂ : Nat} {P : EnvPred}
    {tys : List LcTy} {pvs : List LVar} {eb₁ : LExpr} {c₁_jp c₁ c₂ : LCtx}
    {code : LcCode} (hnq : n < q₁) (hqm : q₁ ≤ m₁)
    (hsunk : HasSunkJp j n tys c₁_jp c₁) (h0 : countJmp j code = 0)
    (hc : LCtxSim false P m₁ m₂ c₁ c₂) :
    LMSim false P m₁ m₂ (wrapIg (some (n, pvs, eb₁)) (lowerCode env c₁_jp code))
      (lowerCode env c₂ code) := by
  have heq_code : lowerCode env c₁_jp code = lowerCode env c₁ code :=
    lowerCode_jps_congr env code hsunk.toJpEq fun j₀ hpos => by
      cases hjj : j₀ == j
      · rfl
      · rw [beq_iff_eq.mp hjj, h0] at hpos; exact False.elim (Nat.not_lt_zero _ hpos)
  rw [heq_code]
  intro n₁' e₁ hw
  obtain ⟨e₀, h1, rfl⟩ := wrapIg_run_mp hw
  obtain ⟨_, _, h2⟩ := lowerCode_noJump_track env n pvs eb₁ code c₁ q₁ m₁ hnq hqm
    hsunk.2.2.2.2.2.2.2.2.1 hsunk.2.2.2.2.2.2.2.2.2 hnq hqm h1
  exact (CodeSim.refl env code).2 hc (fun hd => by cases hd) h2

private def restrictCtxFor (b' : LcCode) (ctx : LCtx) : LCtx :=
  { ctx with
    vars := ctx.vars.filter (fun p => codeUsesVar p.1 b')
    jps := ctx.jps.filter (fun p => decide (countJmp p.1 b' > 0)) }

private theorem lookup_filter_fst {α : Type} (pred : Nat → Bool) :
    ∀ (xs : List (Nat × α)) (k : Nat),
      (xs.filter (fun p => pred p.1)).lookup k = if pred k then xs.lookup k else none
  | [], k => by cases pred k <;> rfl
  | (k₀, _) :: xs, k => by
    dsimp only [List.filter]
    cases hp : pred k₀ <;> dsimp only [List.lookup]
    · cases hkk : k == k₀
      · exact lookup_filter_fst pred xs k
      · rw [beq_iff_eq.mp hkk, lookup_filter_fst pred xs k₀, hp]; rfl
    · cases hkk : k == k₀
      · exact lookup_filter_fst pred xs k
      · rw [beq_iff_eq.mp hkk, hp]; rfl

private theorem restrictCtxFor_bind_unused (b' : LcCode) (ctx : LCtx) (x : Nat) (r : LArg)
    (ty : LcTy) (hx : codeUsesVar x b' = false) :
    restrictCtxFor b' (ctx.bind x r ty) = restrictCtxFor b' ctx := by
  dsimp only [restrictCtxFor, LCtx.bind, List.filter]; rw [hx]

private theorem restrictCtxFor_bindAll_unused (b' : LcCode) :
    ∀ (ps₁ : List LcParam) (rs : List LArg) (ctx : LCtx),
      ps₁.all (fun p => !codeUsesVar p.id b') = true →
      restrictCtxFor b' (ctx.bindAll ps₁ rs) = restrictCtxFor b' ctx
  | [], _, _, _ | _ :: _, [], _, _ => rfl
  | p :: ps₁, r :: rs, ctx, hall => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
    change restrictCtxFor b' ((ctx.bind p.id r p.ty).bindAll ps₁ rs) = restrictCtxFor b' ctx
    rw [restrictCtxFor_bindAll_unused b' ps₁ rs (ctx.bind p.id r p.ty) hall.2]
    exact restrictCtxFor_bind_unused b' ctx p.id r p.ty hall.1

private theorem restrictCtxFor_jp_unused (b' : LcCode) (ctx : LCtx) (j' l : Nat)
    (ts : List LcTy) (hj' : countJmp j' b' = 0) :
    restrictCtxFor b' { ctx with jps := (j', l, ts) :: ctx.jps } = restrictCtxFor b' ctx := by
  dsimp only [restrictCtxFor, List.filter]
  rw [hj']; rfl

private theorem restrictCtxFor_wf (b' : LcCode) {c : LCtx} {n : Nat} (hwf : LCtxWf c n) :
    LCtxWf (restrictCtxFor b' c) n :=
  ⟨hwf.1,
   fun x a t hlu => (by
     dsimp only [restrictCtxFor] at hlu
     rw [lookup_filter_fst (fun z => codeUsesVar z b')] at hlu
     by_cases hcu : codeUsesVar x b' = true
     · rw [ite_eq_left hcu] at hlu; exact hwf.2.1 x a t hlu
     · rw [ite_eq_right hcu] at hlu; cases hlu),
   fun j₀ l ts hlu => (by
     dsimp only [restrictCtxFor] at hlu
     rw [lookup_filter_fst (fun z => decide (countJmp z b' > 0))] at hlu
     by_cases hc : decide (countJmp j₀ b' > 0) = true
     · rw [ite_eq_left hc] at hlu; exact hwf.2.2.1 j₀ l ts hlu
     · rw [ite_eq_right hc] at hlu; cases hlu),
   hwf.2.2.2⟩

private theorem restrictCtxFor_bindAll_lowerCode (env : LEnv) (b' : LcCode) (ctx : LCtx)
    (ps' : List LcParam) (rs : List LArg) :
    lowerCode env (ctx.bindAll ps' rs) b' =
    lowerCode env ((restrictCtxFor b' ctx).bindAll ps' rs) b' := by
  have h1 := bindAll_fields_eq ps' rs ctx
  have h2 := bindAll_fields_eq ps' rs (restrictCtxFor b' ctx)
  have hvars : ∀ (qs : List LcParam) (as₀ : List LArg) (ca cb : LCtx),
      (∀ z, codeUsesVar z b' = true → ca.vars.lookup z = cb.vars.lookup z) →
      ∀ z, codeUsesVar z b' = true →
        (ca.bindAll qs as₀).vars.lookup z = (cb.bindAll qs as₀).vars.lookup z := by
    intro qs; induction qs with
    | nil => intro _ _ _ hv; exact hv
    | cons q qs ih =>
      intro as₀ ca cb hv; cases as₀ with
      | nil => exact hv
      | cons a₀ as₀ =>
        refine ih as₀ (ca.bind q.id a₀ q.ty) (cb.bind q.id a₀ q.ty) fun z hz => ?_
        dsimp only [LCtx.bind, List.lookup]
        cases z == q.id
        · exact hv z hz
        · rfl
  let mid : LCtx := { (restrictCtxFor b' ctx).bindAll ps' rs with jps := ctx.jps }
  have hlu_eq : lowerCode env (ctx.bindAll ps' rs) b' = lowerCode env mid b' := by
    refine lowerCode_lookup_congr env b'
      ⟨h1.2.1.trans h2.2.1.symm, h1.2.2.1.trans h2.2.2.1.symm,
       h1.2.2.2.1.trans h2.2.2.2.1.symm, h1.2.2.2.2.1.trans h2.2.2.2.2.1.symm,
       h1.1, h1.2.2.2.2.2.trans h2.2.2.2.2.2.symm, ?_⟩
    exact hvars ps' rs ctx (restrictCtxFor b' ctx) fun z hz => by
      dsimp only [restrictCtxFor]
      rw [lookup_filter_fst (fun w => codeUsesVar w b'), ite_eq_left hz]
  have hjp_eq : lowerCode env mid b' = lowerCode env ((restrictCtxFor b' ctx).bindAll ps' rs) b' :=
    lowerCode_jps_congr env b' (onJp := fun j₀ => decide (countJmp j₀ b' > 0))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun j₀ hj₀ => by
        dsimp only [mid]; rw [h2.1]; dsimp only [restrictCtxFor]
        rw [lookup_filter_fst (fun w => decide (countJmp w b' > 0)), ite_eq_left hj₀]⟩
      fun _ hj₀ => decide_eq_true hj₀
  exact hlu_eq.trans hjp_eq

private theorem LCtxSim.lift_fixed_left {P P' : EnvPred} {n₀ m₁ m₁' m₂ m₂' : Nat}
    {ca cb : LCtx} (hle : n₀ ≤ m₁) (hc₀ : LCtxSim false P n₀ m₂ ca cb)
    (hA : ∀ {a₁ a₂}, ArgSim P m₁ m₂ a₁ a₂ → ArgSim P' m₁' m₂' a₁ a₂)
    (hL : ∀ {ts l₁ l₂}, LblSim P m₁ m₂ ts l₁ l₂ → LblSim P' m₁' m₂' ts l₁ l₂) :
    LCtxSim false P' n₀ m₂' ca cb :=
  hc₀.lift
    (fun ha =>
      have ha' := hA (ha.mono hle (Nat.le_refl _) fun _ _ _ _ h => h)
      ⟨ha.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2⟩)
    (fun hl =>
      have hl' := hL (hl.mono hle (Nat.le_refl _) fun _ _ _ _ h => h)
      ⟨hl.1, hl'.2.1, hl'.2.2⟩)

private theorem opt_map_some_eq {α β : Type} {o : Option α} {f : α → β} {b : β}
    (h : o.map f = some b) : ∃ a, o = some a ∧ f a = b :=
  Option.map_eq_some_iff.mp h

private theorem sinkJpToJmp_not_ret (j : Nat) (ps' : List LcParam) (b' : LcCode)
    (x : Nat) : ∀ (k k_sunk : LcCode),
      sinkJpToJmp j ps' b' k = some k_sunk → isRetVar x k_sunk = false
  | .jmp j' as, _, h => by
    dsimp only [sinkJpToJmp] at h
    by_cases h1 : (j == j') = true
    · rw [ite_eq_left h1] at h
      by_cases h2 : (as.length == ps'.length) = true
      · rw [ite_eq_left h2] at h; injection h with heq; subst heq; rfl
      · rw [ite_eq_right h2] at h; cases h
    · rw [ite_eq_right h1] at h; cases h
  | .let_ y _ _ _, _, h => by
    dsimp only [sinkJpToJmp] at h
    by_cases hu : codeUsesVar y b' = true
    · rw [ite_eq_left hu] at h; cases h
    · rw [ite_eq_right hu] at h; obtain ⟨_, _, rfl⟩ := opt_map_some_eq h; rfl
  | .jp j' ps₁ b₁ k₁, _, h => by
    dsimp only [sinkJpToJmp] at h
    by_cases hg : (j == j' || !(countJmp j' b' == 0)) = true
    · rw [ite_eq_left hg] at h; cases h
    · rw [ite_eq_right hg] at h
      by_cases hc1 : (countJmp j b₁ == 1 && countJmp j k₁ == 0) = true
      · rw [ite_eq_left hc1] at h
        by_cases ha : ps₁.all (fun p => !codeUsesVar p.id b') = true
        · rw [ite_eq_left ha] at h; obtain ⟨_, _, rfl⟩ := opt_map_some_eq h; rfl
        · rw [ite_eq_right ha] at h; cases h
      · rw [ite_eq_right hc1] at h
        by_cases hc2 : (countJmp j b₁ == 0 && countJmp j k₁ == 1) = true
        · rw [ite_eq_left hc2] at h; obtain ⟨_, _, rfl⟩ := opt_map_some_eq h; rfl
        · rw [ite_eq_right hc2] at h; cases h
  | .cases _ _, _, h | .oset _ _ _ _, _, h | .uset _ _ _ _, _, h
  | .sset _ _ _ _ _ _, _, h | .setTag _ _ _, _, h | .inc _ _ _ _, _, h
  | .dec _ _ _ _, _, h | .del _ _, _, h => by
    dsimp only [sinkJpToJmp] at h; obtain ⟨_, _, rfl⟩ := opt_map_some_eq h; rfl
  | .ret _, _, h | .unreach, _, h => by cases h

private theorem sinkJpToJmp_jmp_leaf (env : LEnv) (j n q₁ : Nat)
    (ps' : List LcParam) (b' : LcCode) (eb₁ : LExpr) (c₀ : LCtx)
    (h0b : countJmp j b' = 0)
    (heb₁ : (lowerCode env
      (c₀.bindAll ps' ((mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1)).map vArg)) b').run
      (n + 1 + (ps'.map (·.ty.toTTy)).length) = .ok (eb₁, q₁))
    (j' : Nat) (as : List LcArg) (k_sunk : LcCode)
    {P : EnvPred} {m₁ m₂ : Nat} {c₁_jp c₁ c₂ : LCtx}
    (hsink : sinkJpToJmp j ps' b' (.jmp j' as) = some k_sunk)
    (hsunk : HasSunkJp j n (ps'.map (·.ty)) c₁_jp c₁)
    (hc₂_eq : restrictCtxFor b' c₂ = c₀)
    (hc₀ : LCtxSim false P n m₂ c₀ c₀)
    (hc : LCtxSim false P m₁ m₂ c₁ c₂) :
    LMSim false P m₁ m₂
      (wrapIg (some (n, mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1), eb₁))
        (lowerCode env c₁_jp (.jmp j' as)))
      (lowerCode env c₂ k_sunk) := by
  dsimp only [sinkJpToJmp] at hsink
  by_cases hjj : (j == j') = true
  · rw [ite_eq_left hjj] at hsink
    rw [← beq_iff_eq.mp hjj] at *
    by_cases hlen : (as.length == ps'.length) = true
    · rw [ite_eq_left hlen] at hsink; injection hsink with hsk; subst hsk
      intro hwig
      obtain ⟨ej₁, hej₁, rfl⟩ := wrapIg_run_mp hwig
      dsimp only [lowerCode] at hej₁
      rw [hsunk.2.2.2.2.2.2.1] at hej₁; dsimp only at hej₁
      have hbad : (as.length != (ps'.map (·.ty)).length) = false := by
        rw [List.length_map, bne_eq_false_iff_eq]; exact beq_iff_eq.mp hlen
      rw [ite_eq_right (Bool.eq_false_iff.mp hbad)] at hej₁
      obtain ⟨args₁, s₁', hargs₁, hp₁⟩ := lmBind_mp hej₁
      rw [mapM_zip_argAt_eq_of_fn_vars hsunk.1 hsunk.2.2.2.2.1] at hargs₁
      obtain ⟨rfl, _, _⟩ := mapM_zip_argAt_run_eq c₁ as (ps'.map (·.ty)) hargs₁
      obtain ⟨rfl, rfl⟩ := lmPure_eq hp₁
      obtain ⟨_, args₂, hargs₂_m₂, hargs_sim⟩ :=
        (mapM_arg_reader (as.zip (ps'.map (fun (p : LcParam) => p.ty)))
          (g₁ := fun (a, t) => argAt c₁ a t) (g₂ := fun (a, t) => argAt c₂ a t)
          fun (a, t) => argAt_reader hc a t) hargs₁
      obtain ⟨_, _, hargs₂⟩ :=
        mapM_zip_argAt_run_eq c₂ as (ps'.map (fun (p : LcParam) => p.ty)) hargs₂_m₂
      let ts := ps'.map (·.ty.toTTy)
      have hts_map : (ps'.map (·.ty)).map LcTy.toTTy = ts := map_ty_toTTy_eq ps'
      let Pl := P.pushLbl n m₂ ts
      let Pb := Pl.pushVars (n + 1) (m₂ + 1) ts
      have hcJp₀ := hc₀.pushJp j ps'
      have hcBody₀ := (hcJp₀.lift (P' := Pb) (m₁ := n + 1 + ts.length) (m₂ := m₂ + 1 + ts.length)
        (fun h => h.pushVars_old) (fun h => h.pushVars_old)).bindAll ps'
        (ArgSim.pushVars_new Pl ts (n + 1) (m₂ + 1))
      let ptys := ps'.map (fun (p : LcParam) => p.ty)
      have heb₁_jp : (lowerCode env
          (({ c₀ with jps := (j, n, ptys) :: c₀.jps }).bindAll ps'
            ((mkFreshVars ts (n + 1)).map vArg)) b').run (n + 1 + ts.length) = .ok (eb₁, q₁) := by
        rw [bindAll_jps_cons, lowerCode_jp_unused env _ j n ptys b' h0b]; exact heb₁
      obtain ⟨_, eb₂, q₂, heb₂_c₀, hq₂, hwpB⟩ :=
        (CodeSim.refl env b').2 hcBody₀ (fun hd => by cases hd) heb₁_jp
      rw [bindAll_jps_cons, lowerCode_jp_unused env _ j m₂ ptys b' h0b,
          ← hc₂_eq, ← restrictCtxFor_bindAll_lowerCode env b' c₂] at heb₂_c₀
      have heb₂_c₂ : (lowerCode env
          (({ c₂ with jps := (j, m₂, ptys) :: c₂.jps }).bindAll ps'
            ((mkFreshVars ts (m₂ + 1)).map vArg)) b').run (m₂ + 1 + ts.length) =
          .ok (eb₂, q₂) := by
        rw [bindAll_jps_cons, lowerCode_jp_unused env _ j m₂ ptys b' h0b]; exact heb₂_c₀
      refine ⟨Nat.le_refl _,
        .group [(m₂, mkFreshVars ts (m₂ + 1), eb₂)] (.jump m₂ ts args₂), q₂, ?_,
        Nat.le_trans (Nat.le_trans (Nat.le_succ m₂) (Nat.le_add_right _ _)) hq₂, ?_⟩
      · dsimp only [lowerCode]
        refine lmBind_mpr (a := m₂) (n₁ := m₂ + 1) rfl
          (lmBind_mpr (mapM_param_freshVar_run ps' (m₂ + 1))
            (lmBind_mpr heb₂_c₂ (lmBind_mpr ?_ rfl)))
        dsimp only [lowerCode, List.lookup]
        rw [beq_self_eq_true]; dsimp only
        rw [ite_eq_right (Bool.eq_false_iff.mp hbad),
          mapM_zip_argAt_eq_of_fn_vars rfl rfl, hts_map]
        exact lmBind_mpr (hargs₂ q₂) rfl
      · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp_lhs
        dsimp only [optIg, inlineGroupLExpr] at hwp_lhs
        rw [beq_self_eq_true, ite_eq_left rfl, hts_map] at hwp_lhs
        exact group1_wp_sim (mkFreshVars_map_ty ts (n + 1)) (mkFreshVars_map_ty ts (m₂ + 1))
          (fun xs m' K₂ hwb₁ =>
            hwpB Γ Q X (ρ₁.bind (mkFreshVars ts (n + 1)) ts xs) (J₁.set n ts K₂)
              (ρ₂.bind (mkFreshVars ts (m₂ + 1)) ts xs) (J₂.set m₂ ts K₂) m' hnp
              ⟨ρ₁, ρ₂, xs, ⟨J₁, J₂, K₂, hp, rfl, rfl⟩, rfl, rfl⟩ hwb₁)
          (fun K₂ hwj₁ => by
            rcases hwj₁ with ⟨K', xs, hget₁, hev₁, hk⟩
            rw [jenv_get_set_self] at hget₁; injection hget₁ with hkeq; subst hkeq
            exact ⟨K₂, xs, jenv_get_set_self J₂ m₂ ts K₂,
              (evalArgs_eq_of_argsSim hp ts hargs_sim).trans hev₁, hk⟩)
          hwp_lhs
    · rw [ite_eq_right hlen] at hsink; cases hsink
  · rw [ite_eq_right hjj] at hsink; cases hsink

private theorem sinkJpToJmp_jp_group (env : LEnv)
    (cfg : Option (Nat × List LVar × LExpr))
    (j' : Nat) (ps₁ : List LcParam) (b₁ b₁' k₁ k₁' : LcCode)
    {P : EnvPred} {m₁ m₂ : Nat} {c₁_jp c₂ : LCtx}
    (hb : LMSim false
      ((P.pushLbl m₁ m₂ (ps₁.map (fun (p : LcParam) => p.ty.toTTy))).pushVars (m₁ + 1) (m₂ + 1)
        (ps₁.map (fun (p : LcParam) => p.ty.toTTy)))
      (m₁ + 1 + (ps₁.map (fun (p : LcParam) => p.ty.toTTy)).length)
      (m₂ + 1 + (ps₁.map (fun (p : LcParam) => p.ty.toTTy)).length)
      (wrapIg cfg (lowerCode env
        (({ c₁_jp with jps := (j', m₁, ps₁.map (fun (p : LcParam) => p.ty)) :: c₁_jp.jps }).bindAll
          ps₁ ((mkFreshVars (ps₁.map (fun (p : LcParam) => p.ty.toTTy)) (m₁ + 1)).map vArg)) b₁))
      (lowerCode env
        (({ c₂ with jps := (j', m₂, ps₁.map (fun (p : LcParam) => p.ty)) :: c₂.jps }).bindAll
          ps₁ ((mkFreshVars (ps₁.map (fun (p : LcParam) => p.ty.toTTy)) (m₂ + 1)).map vArg)) b₁'))
    (hk : ∀ u₁ u₂, m₁ + 1 ≤ u₁ → m₂ + 1 ≤ u₂ →
      LMSim false (P.pushLbl m₁ m₂ (ps₁.map (fun (p : LcParam) => p.ty.toTTy))) u₁ u₂
        (wrapIg cfg (lowerCode env
          { c₁_jp with jps := (j', m₁, ps₁.map (fun (p : LcParam) => p.ty)) :: c₁_jp.jps } k₁))
        (lowerCode env
          { c₂ with jps := (j', m₂, ps₁.map (fun (p : LcParam) => p.ty)) :: c₂.jps } k₁')) :
    LMSim false P m₁ m₂
      (wrapIg cfg (lowerCode env c₁_jp (.jp j' ps₁ b₁ k₁)))
      (lowerCode env c₂ (.jp j' ps₁ b₁' k₁')) := by
  intro m₁' e_ig hw
  let ts₁ := ps₁.map (fun (p : LcParam) => p.ty.toTTy)
  obtain ⟨e_raw, hraw, rfl⟩ := wrapIg_run_mp hw
  dsimp only [lowerCode] at hraw
  obtain ⟨lbl, s, hlbl, h1⟩ := lmBind_mp hraw
  obtain ⟨rfl, rfl⟩ := lmFresh_eq hlbl
  obtain ⟨pvs₁, u, hpvs, h2⟩ := lmBind_mp h1
  rw [mapM_param_freshVar_run] at hpvs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hpvs)
  obtain ⟨eb₀, u₁, heb₀, h3⟩ := lmBind_mp h2
  obtain ⟨ek₀, r₀, hek₀, hp₀⟩ := lmBind_mp h3
  obtain ⟨rfl, rfl⟩ := lmPure_eq hp₀
  obtain ⟨hu₁, eb₂, u₂, heb₂, hu₂, hwpB⟩ := hb (lmBind_mpr heb₀ rfl)
  have hu₁' : m₁ + 1 ≤ u₁ := Nat.le_trans (Nat.le_add_right _ _) hu₁
  have hu₂' : m₂ + 1 ≤ u₂ := Nat.le_trans (Nat.le_add_right _ _) hu₂
  obtain ⟨hr₁, ek₂, r₂, hek₂, hr₂, hwpK⟩ := hk u₁ u₂ hu₁' hu₂' (lmBind_mpr hek₀ rfl)
  have hopt_grp : optIg cfg (.group [(m₁, mkFreshVars ts₁ (m₁ + 1), eb₀)] ek₀) =
      .group [(m₁, mkFreshVars ts₁ (m₁ + 1), optIg cfg eb₀)] (optIg cfg ek₀) := by
    cases cfg <;> rfl
  rw [hopt_grp]
  refine ⟨Nat.le_trans (Nat.le_trans (Nat.le_succ m₁) hu₁') hr₁,
    .group [(m₂, mkFreshVars ts₁ (m₂ + 1), eb₂)] ek₂, r₂, ?_,
    Nat.le_trans (Nat.le_trans (Nat.le_succ m₂) hu₂') hr₂, ?_⟩
  · dsimp only [lowerCode]
    exact lmBind_mpr (a := m₂) (n₁ := m₂ + 1) rfl
      (lmBind_mpr (mapM_param_freshVar_run ps₁ (m₂ + 1)) (lmBind_mpr heb₂ (lmBind_mpr hek₂ rfl)))
  · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hnp hp hwp
    exact group1_wp_sim (mkFreshVars_map_ty ts₁ (m₁ + 1)) (mkFreshVars_map_ty ts₁ (m₂ + 1))
      (fun xs m' K₂ hwb₁ =>
        hwpB Γ Q X (ρ₁.bind (mkFreshVars ts₁ (m₁ + 1)) ts₁ xs) (J₁.set m₁ ts₁ K₂)
          (ρ₂.bind (mkFreshVars ts₁ (m₂ + 1)) ts₁ xs) (J₂.set m₂ ts₁ K₂) m' hnp
          ⟨ρ₁, ρ₂, xs, ⟨J₁, J₂, K₂, hp, rfl, rfl⟩, rfl, rfl⟩ hwb₁)
      (fun K₂ hwk₁ =>
        hwpK Γ Q X ρ₁ (J₁.set m₁ ts₁ K₂) ρ₂ (J₂.set m₂ ts₁ K₂) m hnp
          ⟨J₁, J₂, K₂, hp, rfl, rfl⟩ hwk₁) hwp

private theorem wrapIg_cvar_track_imp {cfg : Option (Nat × List LVar × LExpr)} {base m₁ : Nat}
    {c₁_jp c₁ : LCtx} {x : Nat} {f₁ f₂ : LArg × LcTy → LM LExpr}
    (hcv : c₁_jp.var x = c₁.var x) (hcfg : optIgBelow cfg base) (hbm : base ≤ m₁)
    (ht : ∀ p, LMTrack cfg base m₁ (f₁ p) (f₂ p)) :
    ∀ {e m'}, (wrapIg cfg (c₁_jp.var x >>= f₁)).run m₁ = .ok (e, m') →
      (c₁.var x >>= f₂).run m₁ = .ok (e, m') := by
  intro e m' hw
  obtain ⟨e₁, h1, rfl⟩ := wrapIg_run_mp hw
  rw [hcv] at h1
  obtain ⟨p, s₁, hxv, h2⟩ := lmBind_mp h1
  obtain ⟨rfl, _⟩ := cvar_run_eq c₁ x m₁ hxv
  exact lmBind_mpr hxv (ht p hcfg hbm h2).2.2

private theorem wrapIg_cvar_argAt_track_imp {cfg : Option (Nat × List LVar × LExpr)} {base m₁ : Nat}
    {c₁_jp c₁ : LCtx} {x : Nat} {y : LcArg} {t : LcTy} {f₁ f₂ : LArg × LcTy → LArg → LM LExpr}
    (hcv : c₁_jp.var x = c₁.var x) (hay : argAt c₁_jp y t = argAt c₁ y t)
    (hcfg : optIgBelow cfg base) (hbm : base ≤ m₁)
    (ht : ∀ p ya, LMTrack cfg base m₁ (f₁ p ya) (f₂ p ya)) :
    ∀ {e m'},
      (wrapIg cfg (c₁_jp.var x >>= fun p => argAt c₁_jp y t >>= f₁ p)).run m₁ = .ok (e, m') →
      (c₁.var x >>= fun p => argAt c₁ y t >>= f₂ p).run m₁ = .ok (e, m') := by
  intro e m' hw
  obtain ⟨e₁, h1, rfl⟩ := wrapIg_run_mp hw
  rw [hcv] at h1
  obtain ⟨p, s₁, hxv, h2⟩ := lmBind_mp h1
  obtain ⟨rfl, _⟩ := cvar_run_eq c₁ x m₁ hxv
  rw [hay] at h2
  obtain ⟨ya, u₁, hyv, h3⟩ := lmBind_mp h2
  obtain ⟨rfl, _⟩ := argAt_run_eq c₁ y t m₁ hyv
  exact lmBind_mpr hxv (lmBind_mpr hyv (ht p ya hcfg hbm h3).2.2)

private theorem wrapIg_cvar_cvar_track_imp {cfg : Option (Nat × List LVar × LExpr)} {base m₁ : Nat}
    {c₁_jp c₁ : LCtx} {y x : Nat} {f₁ f₂ : LArg × LcTy → LArg × LcTy → LM LExpr}
    (hcvy : c₁_jp.var y = c₁.var y) (hcvx : c₁_jp.var x = c₁.var x)
    (hcfg : optIgBelow cfg base) (hbm : base ≤ m₁)
    (ht : ∀ py px, LMTrack cfg base m₁ (f₁ py px) (f₂ py px)) :
    ∀ {e m'}, (wrapIg cfg (c₁_jp.var y >>= fun py => c₁_jp.var x >>= f₁ py)).run m₁ = .ok (e, m') →
      (c₁.var y >>= fun py => c₁.var x >>= f₂ py).run m₁ = .ok (e, m') := by
  intro e m' hw
  obtain ⟨e₁, h1, rfl⟩ := wrapIg_run_mp hw
  rw [hcvy] at h1
  obtain ⟨py, s₁, hyv, h2⟩ := lmBind_mp h1
  obtain ⟨rfl, _⟩ := cvar_run_eq c₁ y m₁ hyv
  rw [hcvx] at h2
  obtain ⟨px, u₁, hxv, h3⟩ := lmBind_mp h2
  obtain ⟨rfl, _⟩ := cvar_run_eq c₁ x m₁ hxv
  exact lmBind_mpr hyv (lmBind_mpr hxv (ht py px hcfg hbm h3).2.2)

private theorem wrapIg_argAt_cvar_track_imp {cfg : Option (Nat × List LVar × LExpr)} {base m₁ : Nat}
    {c₁_jp c₁ : LCtx} {y : LcArg} {t : LcTy} {x : Nat} {f₁ f₂ : LArg → LArg × LcTy → LM LExpr}
    (hay : argAt c₁_jp y t = argAt c₁ y t) (hcvx : c₁_jp.var x = c₁.var x)
    (hcfg : optIgBelow cfg base) (hbm : base ≤ m₁)
    (ht : ∀ ya px, LMTrack cfg base m₁ (f₁ ya px) (f₂ ya px)) :
    ∀ {e m'},
      (wrapIg cfg (argAt c₁_jp y t >>= fun ya => c₁_jp.var x >>= f₁ ya)).run m₁ = .ok (e, m') →
      (argAt c₁ y t >>= fun ya => c₁.var x >>= f₂ ya).run m₁ = .ok (e, m') := by
  intro e m' hw
  obtain ⟨e₁, h1, rfl⟩ := wrapIg_run_mp hw
  rw [hay] at h1
  obtain ⟨ya, s₁, hyv, h2⟩ := lmBind_mp h1
  obtain ⟨rfl, _⟩ := argAt_run_eq c₁ y t m₁ hyv
  rw [hcvx] at h2
  obtain ⟨px, u₁, hxv, h3⟩ := lmBind_mp h2
  obtain ⟨rfl, _⟩ := cvar_run_eq c₁ x m₁ hxv
  exact lmBind_mpr hyv (lmBind_mpr hxv (ht ya px hcfg hbm h3).2.2)

private theorem lowerCode_let_of_not_selfTail (env : LEnv) (c : LCtx) (x : Nat) (ty : LcTy)
    (v : LcVal) (k : LcCode) (hns : ∀ f a, isSelfTail f a (.let_ x ty v k) = false) :
    lowerCode env c (.let_ x ty v k) =
      lowerVal env c ty v (fun r => lowerCode env (c.bind x r ty) k) := by
  dsimp only [lowerCode]
  have hst : selfTailJump? c (.let_ x ty v k) = none := by
    cases v with
    | fap _ _ =>
      dsimp only [selfTailJump?]
      cases c.loop? with
      | none => rfl
      | some _ => dsimp only; rw [hns, ite_eq_right Bool.false_ne_true]
    | _ => rfl
  rw [hst]

mutual
private theorem sinkJpToJmp_walk (env : LEnv) (j n q₁ : Nat)
    (ps' : List LcParam) (b' : LcCode) (eb₁ : LExpr) (c₀ : LCtx)
    (hnq : n < q₁) (h0b : countJmp j b' = 0)
    (heb₁ : (lowerCode env
      (c₀.bindAll ps' ((mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1)).map vArg)) b').run
      (n + 1 + (ps'.map (·.ty.toTTy)).length) = .ok (eb₁, q₁)) :
    let cfg := some (n, mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1), eb₁)
    ∀ (k k_sunk : LcCode) {P : EnvPred} {m₁ m₂ : Nat} {c₁_jp c₁ c₂ : LCtx},
      q₁ ≤ m₁ →
      countJmp j k = 1 →
      sinkJpToJmp j ps' b' k = some k_sunk →
      HasSunkJp j n (ps'.map (·.ty)) c₁_jp c₁ →
      restrictCtxFor b' c₂ = c₀ →
      LCtxSim false P n m₂ c₀ c₀ →
      LCtxSim false P m₁ m₂ c₁ c₂ →
      LMSim false P m₁ m₂ (wrapIg cfg (lowerCode env c₁_jp k)) (lowerCode env c₂ k_sunk)
  | .jmp j' as, k_sunk, _, _, _, _, _, _, _, _, hsink, hsunk, hc₂_eq, hc₀, hc =>
    sinkJpToJmp_jmp_leaf env j n q₁ ps' b' eb₁ c₀ h0b heb₁ j' as k_sunk hsink hsunk hc₂_eq hc₀ hc
  | .let_ x ty v k₁, k_sunk, P, m₁, m₂, c₁_jp, c₁, c₂, hqm, h1k, hsink, hsunk, hc₂_eq, hc₀, hc => by
    dsimp only [sinkJpToJmp] at hsink
    by_cases huse : codeUsesVar x b' = true
    · rw [ite_eq_left huse] at hsink; cases hsink
    · have hnu : codeUsesVar x b' = false := Bool.eq_false_iff.mpr huse
      rw [ite_eq_right huse] at hsink
      obtain ⟨k₁_sunk, hsink₁, rfl⟩ := opt_map_some_eq hsink
      dsimp only [countJmp] at h1k
      have hnot_ret₁ : ∀ f a, isSelfTail f a (.let_ x ty v k₁) = false := fun f a => by
        cases v <;> try rfl
        cases k₁ <;> try rfl
        dsimp only [countJmp] at h1k; cases h1k
      have hnot_ret₂ : ∀ f a, isSelfTail f a (.let_ x ty v k₁_sunk) = false := fun f a => by
        cases v <;> try rfl
        have hnr := sinkJpToJmp_not_ret j ps' b' x k₁ k₁_sunk hsink₁
        cases k₁_sunk <;> try rfl
        rename_i arg₀; cases arg₀ with
        | erased => rfl
        | var z => dsimp only [isRetVar] at hnr; dsimp only [isSelfTail]; rw [hnr]; rfl
      rw [lowerCode_let_of_not_selfTail env c₁_jp x ty v k₁ hnot_ret₁,
          lowerCode_let_of_not_selfTail env c₂ x ty v k₁_sunk hnot_ret₂]
      let cfg := some (n, mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1), eb₁)
      have hlv_eq := lowerVal_jps_eq env hsunk.toJpEq ty v
        (fun r => wrapIg cfg (lowerCode env (c₁_jp.bind x r ty) k₁))
        (fun r => wrapIg cfg (lowerCode env (c₁_jp.bind x r ty) k₁)) fun _ => rfl
      refine LMSim.of_left_ok_imp
        (lm_wrapIg_of_track (cfg := cfg) (base := q₁) hnq hqm
          (lowerVal_track env c₁_jp ty v cfg q₁ m₁ _ _
            fun u hu _ => wrapIg_track (Nat.le_trans hqm hu))) ?_
      rw [hlv_eq]
      exact lowerVal_sim (noPanic := false) env ty v hc
        fun P' u₁ u₂ r₁ r₂ hu₁ _ hA hL hr =>
          sinkJpToJmp_walk env j n q₁ ps' b' eb₁ c₀ hnq h0b heb₁ k₁ k₁_sunk
            (Nat.le_trans hqm hu₁) h1k hsink₁ (hsunk.bind x r₁ ty)
            ((restrictCtxFor_bind_unused b' c₂ x r₂ ty hnu).trans hc₂_eq)
            (hc₀.lift_fixed_left (Nat.le_trans (Nat.le_of_lt hnq) hqm) hA hL)
            ((hc.lift hA hL).bind x ty hr)
  | .jp j' ps₁ b₁ k₁, k_sunk, P, m₁, m₂, c₁_jp, c₁, c₂,
      hqm, h1k, hsink, hsunk, hc₂_eq, hc₀, hc => by
    dsimp only [sinkJpToJmp] at hsink
    by_cases hguard : (j == j' || !(countJmp j' b' == 0)) = true
    · rw [ite_eq_left hguard] at hsink; cases hsink
    · rw [ite_eq_right hguard] at hsink
      have hguard' := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hguard)
      have hj'0 : countJmp j' b' = 0 := by
        have h := hguard'.2
        cases h0 : (countJmp j' b' == 0)
        · rw [h0] at h; cases h
        · exact beq_iff_eq.mp h0
      have hne_jj : j ≠ j' := ne_of_beq_false hguard'.1
      have hne_m1 : m₁ ≠ n := Nat.ne_of_gt (Nat.lt_of_lt_of_le hnq hqm)
      let cfg := some (n, mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1), eb₁)
      let ts₁ := ps₁.map (fun (p : LcParam) => p.ty.toTTy)
      have hsunk' := hsunk.pushJp j' m₁ (ps₁.map (fun (p : LcParam) => p.ty)) hne_jj hne_m1
      let Pl := P.pushLbl m₁ m₂ ts₁
      let Pb := Pl.pushVars (m₁ + 1) (m₂ + 1) ts₁
      have hcJp := hc.pushJp j' ps₁
      have hcBody := (hcJp.lift (P' := Pb) (m₁ := m₁ + 1 + ts₁.length) (m₂ := m₂ + 1 + ts₁.length)
        (fun h => h.pushVars_old) (fun h => h.pushVars_old)).bindAll ps₁
        (ArgSim.pushVars_new Pl ts₁ (m₁ + 1) (m₂ + 1))
      have hn_m1 : n ≤ m₁ := Nat.le_trans (Nat.le_of_lt hnq) hqm
      have hn_m1s : n ≤ m₁ + 1 := Nat.le_trans hn_m1 (Nat.le_succ m₁)
      have hq_m1s : q₁ ≤ m₁ + 1 := Nat.le_trans hqm (Nat.le_succ m₁)
      have hq_mlen : q₁ ≤ m₁ + 1 + ts₁.length := Nat.le_trans hq_m1s (Nat.le_add_right _ _)
      have hc₀_l : LCtxSim false Pl n (m₂ + 1) c₀ c₀ :=
        hc₀.lift_fixed_left hn_m1 (fun h => h.pushLbl_old) (fun h => h.pushLbl_old)
      by_cases hcase1 : (countJmp j b₁ == 1 && countJmp j k₁ == 0) = true
      · rw [ite_eq_left hcase1] at hsink
        have hc1 := Bool.and_eq_true .. |>.mp hcase1
        by_cases hall : ps₁.all (fun p => !codeUsesVar p.id b') = true
        · rw [ite_eq_left hall] at hsink
          obtain ⟨b₁_sunk, hsink_b, rfl⟩ := opt_map_some_eq hsink
          have hc₀_b : LCtxSim false Pb n (m₂ + 1 + ts₁.length) c₀ c₀ :=
            hc₀_l.lift_fixed_left hn_m1s (fun h => h.pushVars_old) (fun h => h.pushVars_old)
          have hc₂_b : restrictCtxFor b'
              (({ c₂ with
                  jps := (j', m₂, ps₁.map (fun (p : LcParam) => p.ty)) :: c₂.jps }).bindAll ps₁
                ((mkFreshVars ts₁ (m₂ + 1)).map vArg)) = c₀ := by
            rw [restrictCtxFor_bindAll_unused b' ps₁ _ _ hall,
                restrictCtxFor_jp_unused b' c₂ j' m₂ _ hj'0, hc₂_eq]
          exact fun hw => sinkJpToJmp_jp_group env cfg j' ps₁ b₁ b₁_sunk k₁ k₁
            (sinkJpToJmp_walk env j n q₁ ps' b' eb₁ c₀ hnq h0b heb₁ b₁ b₁_sunk
              hq_mlen (beq_iff_eq.mp hc1.1) hsink_b (hsunk'.bindAll ps₁ _) hc₂_b hc₀_b hcBody)
            (fun u₁ u₂ hle₁ hle₂ =>
              wrapIg_noJump_sim env hnq (Nat.le_trans hq_m1s hle₁) hsunk' (beq_iff_eq.mp hc1.2)
                (hcJp.lift (P' := Pl) (m₁ := u₁) (m₂ := u₂)
                  (fun h => h.mono hle₁ hle₂ fun _ _ _ _ hp => hp)
                  (fun h => h.mono hle₁ hle₂ fun _ _ _ _ hp => hp)))
            hw
        · rw [ite_eq_right hall] at hsink; cases hsink
      · rw [ite_eq_right hcase1] at hsink
        by_cases hcase2 : (countJmp j b₁ == 0 && countJmp j k₁ == 1) = true
        · rw [ite_eq_left hcase2] at hsink
          have hc2 := Bool.and_eq_true .. |>.mp hcase2
          obtain ⟨k₁_sunk, hsink_k, rfl⟩ := opt_map_some_eq hsink
          have hc₂_k : restrictCtxFor b'
              { c₂ with jps := (j', m₂, ps₁.map (fun (p : LcParam) => p.ty)) :: c₂.jps } = c₀ :=
            (restrictCtxFor_jp_unused b' c₂ j' m₂ _ hj'0).trans hc₂_eq
          exact fun hw => sinkJpToJmp_jp_group env cfg j' ps₁ b₁ b₁ k₁ k₁_sunk
            (wrapIg_noJump_sim env hnq hq_mlen (hsunk'.bindAll ps₁ _) (beq_iff_eq.mp hc2.1) hcBody)
            (fun u₁ u₂ hle₁ hle₂ =>
              sinkJpToJmp_walk env j n q₁ ps' b' eb₁ c₀ hnq h0b heb₁ k₁ k₁_sunk
                (Nat.le_trans hq_m1s hle₁) (beq_iff_eq.mp hc2.2) hsink_k hsunk' hc₂_k
                (hc₀_l.lift_fixed_left hn_m1s
                  (fun h => h.mono hle₁ hle₂ fun _ _ _ _ hp => hp)
                  (fun h => h.mono hle₁ hle₂ fun _ _ _ _ hp => hp))
                (hcJp.lift (P' := Pl) (m₁ := u₁) (m₂ := u₂)
                  (fun h => h.mono hle₁ hle₂ fun _ _ _ _ hp => hp)
                  (fun h => h.mono hle₁ hle₂ fun _ _ _ _ hp => hp)))
            hw
        · rw [ite_eq_right hcase2] at hsink; cases hsink
  | .cases x alts, k_sunk, P, m₁, m₂, c₁_jp, c₁, c₂, hqm, h1k, hsink, hsunk, hc₂_eq, hc₀, hc => by
    dsimp only [sinkJpToJmp] at hsink
    obtain ⟨alts_sunk, hsink_a, rfl⟩ := opt_map_some_eq hsink
    dsimp only [countJmp] at h1k
    let cfg := some (n, mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1), eb₁)
    have halts_tr : ∀ (as₀ : List (LcPat × LcCode)),
        AltsTrack cfg q₁ m₁
          (lowerAlts env c₁_jp as₀)
          (as₀.map fun (p, b₁) => (p, wrapIg cfg (lowerCode env c₁_jp b₁))) := by
      intro as₀; induction as₀ with
      | nil => trivial
      | cons hd tl ih =>
        rcases hd with ⟨p, b₁⟩
        exact ⟨rfl, fun u hu => wrapIg_track (Nat.le_trans hqm hu), ih⟩
    refine LMSim.of_left_ok_imp
      (lm_wrapIg_of_track (cfg := cfg) (base := q₁) hnq hqm
        (lowerCases_track c₁_jp x (halts_tr alts))) ?_
    have hlc_eq :
        lowerCases c₁_jp x (alts.map fun (p, b₁) => (p, wrapIg cfg (lowerCode env c₁_jp b₁))) =
        lowerCases c₁ x (alts.map fun (p, b₁) => (p, wrapIg cfg (lowerCode env c₁_jp b₁))) := by
      rw [lowerCases_eq, lowerCases_eq, hsunk.cvar_eq x]
    rw [hlc_eq]
    exact fun {_ _} h => lowerCases_sim (noPanic := false) x hc
      (sinkJpToJmpAlts_walk env j n q₁ ps' b' eb₁ c₀ hnq h0b heb₁ alts alts_sunk
        hqm h1k hsink_a hsunk hc₂_eq hc₀ hc) h
  | .oset x i y k₁, k_sunk, P, m₁, m₂, c₁_jp, c₁, c₂, hqm, h1k, hsink, hsunk, hc₂_eq, hc₀, hc => by
    dsimp only [sinkJpToJmp] at hsink; obtain ⟨k₁_sunk, hsink₁, rfl⟩ := opt_map_some_eq hsink
    let cfg := some (n, mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1), eb₁)
    exact LMSim.of_sim_left_imp
      (lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ =>
        lm_reader_sim (argAt_reader hc y .tobject) fun _ _ hy =>
          storeAt_sim i64 (8 + 8 * i) hy hx fun P' u₁ u₂ hu₁ _ hA hL =>
            sinkJpToJmp_walk env j n q₁ ps' b' eb₁ c₀ hnq h0b heb₁ k₁ k₁_sunk
              (Nat.le_trans hqm hu₁) h1k hsink₁ hsunk hc₂_eq
              (hc₀.lift_fixed_left (Nat.le_trans (Nat.le_of_lt hnq) hqm) hA hL) (hc.lift hA hL))
      (wrapIg_cvar_argAt_track_imp (cfg := cfg) (base := q₁) (hsunk.cvar_eq x)
        (hsunk.argAt_eq y .tobject) hnq hqm
        fun ⟨xa, _⟩ ya => storeAt_track i64 ya xa (8 + 8 * i) cfg q₁ m₁ _ _
          fun w hw => wrapIg_track (Nat.le_trans hqm hw))
  | .uset x i y k₁, k_sunk, P, m₁, m₂, c₁_jp, c₁, c₂, hqm, h1k, hsink, hsunk, hc₂_eq, hc₀, hc => by
    dsimp only [sinkJpToJmp] at hsink; obtain ⟨k₁_sunk, hsink₁, rfl⟩ := opt_map_some_eq hsink
    let cfg := some (n, mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1), eb₁)
    exact LMSim.of_sim_left_imp
      (lm_reader_sim (cvar_reader hc y) fun _ _ ⟨_, hy⟩ =>
        lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ =>
          storeAt_sim i64 (8 + 8 * i) hy hx fun P' u₁ u₂ hu₁ _ hA hL =>
            sinkJpToJmp_walk env j n q₁ ps' b' eb₁ c₀ hnq h0b heb₁ k₁ k₁_sunk
              (Nat.le_trans hqm hu₁) h1k hsink₁ hsunk hc₂_eq
              (hc₀.lift_fixed_left (Nat.le_trans (Nat.le_of_lt hnq) hqm) hA hL) (hc.lift hA hL))
      (wrapIg_cvar_cvar_track_imp (cfg := cfg) (base := q₁) (hsunk.cvar_eq y)
        (hsunk.cvar_eq x) hnq hqm
        fun ⟨ya, _⟩ ⟨xa, _⟩ => storeAt_track i64 ya xa (8 + 8 * i) cfg q₁ m₁ _ _
          fun w hw => wrapIg_track (Nat.le_trans hqm hw))
  | .sset x m₀ o y t k₁, k_sunk, P, m₁, m₂, c₁_jp, c₁, c₂,
      hqm, h1k, hsink, hsunk, hc₂_eq, hc₀, hc => by
    dsimp only [sinkJpToJmp] at hsink; obtain ⟨k₁_sunk, hsink₁, rfl⟩ := opt_map_some_eq hsink
    let cfg := some (n, mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1), eb₁)
    exact LMSim.of_sim_left_imp
      (lm_reader_sim (argAt_reader hc (.var y) t) fun _ _ hy =>
        lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ =>
          storeAt_sim t.toTTy (8 + 8 * m₀ + o) hy hx fun P' u₁ u₂ hu₁ _ hA hL =>
            sinkJpToJmp_walk env j n q₁ ps' b' eb₁ c₀ hnq h0b heb₁ k₁ k₁_sunk
              (Nat.le_trans hqm hu₁) h1k hsink₁ hsunk hc₂_eq
              (hc₀.lift_fixed_left (Nat.le_trans (Nat.le_of_lt hnq) hqm) hA hL) (hc.lift hA hL))
      (wrapIg_argAt_cvar_track_imp (cfg := cfg) (base := q₁) (hsunk.argAt_eq (.var y) t)
        (hsunk.cvar_eq x) hnq hqm
        fun ya ⟨xa, _⟩ => storeAt_track t.toTTy ya xa (8 + 8 * m₀ + o) cfg q₁ m₁ _ _
          fun w hw => wrapIg_track (Nat.le_trans hqm hw))
  | .setTag x cidx k₁, k_sunk, P, m₁, m₂, c₁_jp, c₁, c₂,
      hqm, h1k, hsink, hsunk, hc₂_eq, hc₀, hc => by
    dsimp only [sinkJpToJmp] at hsink; obtain ⟨k₁_sunk, hsink₁, rfl⟩ := opt_map_some_eq hsink
    let cfg := some (n, mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1), eb₁)
    exact LMSim.of_sim_left_imp
      (lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ =>
        storeAt_sim i8 7 (imm_sim ..) hx fun P' u₁ u₂ hu₁ _ hA hL =>
          sinkJpToJmp_walk env j n q₁ ps' b' eb₁ c₀ hnq h0b heb₁ k₁ k₁_sunk
            (Nat.le_trans hqm hu₁) h1k hsink₁ hsunk hc₂_eq
            (hc₀.lift_fixed_left (Nat.le_trans (Nat.le_of_lt hnq) hqm) hA hL) (hc.lift hA hL))
      (wrapIg_cvar_track_imp (cfg := cfg) (base := q₁) (hsunk.cvar_eq x) hnq hqm
        fun ⟨xa, _⟩ => storeAt_track i8 (imm 8 cidx) xa 7 cfg q₁ m₁ _ _
          fun w hw => wrapIg_track (Nat.le_trans hqm hw))
  | .inc x m₀ chk k₁, k_sunk, P, m₁, m₂, c₁_jp, c₁, c₂,
      hqm, h1k, hsink, hsunk, hc₂_eq, hc₀, hc => by
    dsimp only [sinkJpToJmp] at hsink; obtain ⟨k₁_sunk, hsink₁, rfl⟩ := opt_map_some_eq hsink
    let cfg := some (n, mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1), eb₁)
    exact LMSim.of_sim_left_imp
      (a₁' := c₁.var x >>= fun (xa, xt) =>
        emitInc xa xt m₀ chk (wrapIg cfg (lowerCode env c₁_jp k₁)))
      (lm_reader_sim (cvar_reader hc x) fun ⟨_, xt₁⟩ ⟨_, xt₂⟩ ⟨ht, hx⟩ => by
        dsimp only at ht hx; subst ht
        exact emitInc_sim xt₁ m₀ chk hx fun P' u₁ u₂ hu₁ _ hA hL =>
          sinkJpToJmp_walk env j n q₁ ps' b' eb₁ c₀ hnq h0b heb₁ k₁ k₁_sunk
            (Nat.le_trans hqm hu₁) h1k hsink₁ hsunk hc₂_eq
            (hc₀.lift_fixed_left (Nat.le_trans (Nat.le_of_lt hnq) hqm) hA hL) (hc.lift hA hL))
      (wrapIg_cvar_track_imp (cfg := cfg) (base := q₁) (hsunk.cvar_eq x) hnq hqm
        fun ⟨xa, xt⟩ => emitInc_track xa xt m₀ chk cfg q₁ m₁ _ _
          fun w hw => wrapIg_track (Nat.le_trans hqm hw))
  | .dec x m₀ chk k₁, k_sunk, P, m₁, m₂, c₁_jp, c₁, c₂,
      hqm, h1k, hsink, hsunk, hc₂_eq, hc₀, hc => by
    dsimp only [sinkJpToJmp] at hsink; obtain ⟨k₁_sunk, hsink₁, rfl⟩ := opt_map_some_eq hsink
    let cfg := some (n, mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1), eb₁)
    have hlc : lowerCode env c₁_jp (.dec x m₀ chk k₁) =
        (c₁_jp.var x >>= fun (xa, xt) => emitDec c₁.rt xa xt m₀ chk (lowerCode env c₁_jp k₁)) := by
      dsimp only [lowerCode]; rw [hsunk.2.1]
    rw [hlc]
    exact LMSim.of_sim_left_imp
      (a₁' := c₁.var x >>= fun (xa, xt) =>
        emitDec c₁.rt xa xt m₀ chk (wrapIg cfg (lowerCode env c₁_jp k₁)))
      (lm_reader_sim (cvar_reader hc x) fun ⟨_, xt₁⟩ ⟨_, xt₂⟩ ⟨ht, hx⟩ => by
        dsimp only at ht hx; subst ht
        exact emitDec_sim xt₁ chk m₀ hc.rt_sim hx fun P' u₁ u₂ hu₁ _ hA hL =>
          sinkJpToJmp_walk env j n q₁ ps' b' eb₁ c₀ hnq h0b heb₁ k₁ k₁_sunk
            (Nat.le_trans hqm hu₁) h1k hsink₁ hsunk hc₂_eq
            (hc₀.lift_fixed_left (Nat.le_trans (Nat.le_of_lt hnq) hqm) hA hL) (hc.lift hA hL))
      (wrapIg_cvar_track_imp (cfg := cfg) (base := q₁) (hsunk.cvar_eq x) hnq hqm
        fun ⟨xa, xt⟩ => emitDec_track c₁.rt xa xt m₀ chk cfg q₁ m₁ _ _
          fun w hw => wrapIg_track (Nat.le_trans hqm hw))
  | .del x k₁, k_sunk, P, m₁, m₂, c₁_jp, c₁, c₂, hqm, h1k, hsink, hsunk, hc₂_eq, hc₀, hc => by
    dsimp only [sinkJpToJmp] at hsink; obtain ⟨k₁_sunk, hsink₁, rfl⟩ := opt_map_some_eq hsink
    let cfg := some (n, mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1), eb₁)
    have hlc : lowerCode env c₁_jp (.del x k₁) =
        (c₁_jp.var x >>= fun (xa, _) =>
          call0 "lcnf_free_obj" [i64, i64] [c₁.rt, xa] (lowerCode env c₁_jp k₁)) := by
      dsimp only [lowerCode]; rw [hsunk.2.1]
    rw [hlc]
    exact LMSim.of_sim_left_imp
      (lm_reader_sim (cvar_reader hc x) fun _ _ ⟨_, hx⟩ =>
        call0_sim "lcnf_free_obj" [i64, i64] (ArgsSim.two hc.rt_sim hx)
          fun P' u₁ u₂ hu₁ _ hA hL =>
            sinkJpToJmp_walk env j n q₁ ps' b' eb₁ c₀ hnq h0b heb₁ k₁ k₁_sunk
              (Nat.le_trans hqm hu₁) h1k hsink₁ hsunk hc₂_eq
              (hc₀.lift_fixed_left (Nat.le_trans (Nat.le_of_lt hnq) hqm) hA hL) (hc.lift hA hL))
      (wrapIg_cvar_track_imp (cfg := cfg) (base := q₁) (hsunk.cvar_eq x) hnq hqm
        fun ⟨xa, _⟩ => call0_track "lcnf_free_obj" [i64, i64] [c₁.rt, xa] cfg q₁ m₁ _ _
          fun w hw => wrapIg_track (Nat.le_trans hqm hw))
  | .ret _, _, _, _, _, _, _, _, _, _, hsink, _, _, _, _
  | .unreach, _, _, _, _, _, _, _, _, _, hsink, _, _, _, _ => by cases hsink

private theorem sinkJpToJmpAlts_walk (env : LEnv) (j n q₁ : Nat)
    (ps' : List LcParam) (b' : LcCode) (eb₁ : LExpr) (c₀ : LCtx)
    (hnq : n < q₁) (h0b : countJmp j b' = 0)
    (heb₁ : (lowerCode env
      (c₀.bindAll ps' ((mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1)).map vArg)) b').run
      (n + 1 + (ps'.map (·.ty.toTTy)).length) = .ok (eb₁, q₁)) :
    let cfg := some (n, mkFreshVars (ps'.map (·.ty.toTTy)) (n + 1), eb₁)
    ∀ (alts alts_sunk : List (LcPat × LcCode)) {P : EnvPred} {m₁ m₂ : Nat}
      {c₁_jp c₁ c₂ : LCtx},
      q₁ ≤ m₁ →
      countJmpAlts j alts = 1 →
      sinkJpToJmpAlts j ps' b' alts = some alts_sunk →
      HasSunkJp j n (ps'.map (·.ty)) c₁_jp c₁ →
      restrictCtxFor b' c₂ = c₀ →
      LCtxSim false P n m₂ c₀ c₀ →
      LCtxSim false P m₁ m₂ c₁ c₂ →
      AltsSim false P m₁ m₂
        (alts.map fun (p, b₁) => (p, wrapIg cfg (lowerCode env c₁_jp b₁)))
        (lowerAlts env c₂ alts_sunk)
  | [], _, _, _, _, _, _, _, _, _, hsink, _, _, _, _ => by cases hsink
  | (p, b₁) :: rest, alts_sunk, P, m₁, m₂, c₁_jp, c₁, c₂,
      hqm, h1a, hsink, hsunk, hc₂_eq, hc₀, hc => by
    dsimp only [sinkJpToJmpAlts] at hsink
    dsimp only [countJmpAlts] at h1a
    by_cases h1 : (countJmp j b₁ == 1 && countJmpAlts j rest == 0) = true
    · rw [ite_eq_left h1] at hsink
      have hc1 := Bool.and_eq_true .. |>.mp h1
      obtain ⟨b₁_sunk, hsink_b, rfl⟩ := opt_map_some_eq hsink
      refine ⟨rfl, fun P' u₁ u₂ hu₁ _ hA hL =>
        sinkJpToJmp_walk env j n q₁ ps' b' eb₁ c₀ hnq h0b heb₁ b₁ b₁_sunk
          (Nat.le_trans hqm hu₁) (beq_iff_eq.mp hc1.1) hsink_b hsunk hc₂_eq
          (hc₀.lift_fixed_left (Nat.le_trans (Nat.le_of_lt hnq) hqm) hA hL) (hc.lift hA hL), ?_⟩
      have hr0 : countJmpAlts j rest = 0 := beq_iff_eq.mp hc1.2
      clear hsink hsink_b h1a h1 hc1; revert hr0; induction rest with
      | nil => intro _; trivial
      | cons hd tl ih =>
        intro hr0; rcases hd with ⟨p₀, b₀⟩
        dsimp only [countJmpAlts] at hr0
        exact ⟨rfl, fun P' u₁ u₂ hu₁ _ hA hL =>
          wrapIg_noJump_sim env hnq (Nat.le_trans hqm hu₁) hsunk
            (Nat.add_eq_zero_iff.mp hr0).1 (hc.lift hA hL),
          ih (Nat.add_eq_zero_iff.mp hr0).2⟩
    · rw [ite_eq_right h1] at hsink
      by_cases h2 : (countJmp j b₁ == 0) = true
      · rw [ite_eq_left h2] at hsink
        have h2' : countJmp j b₁ = 0 := beq_iff_eq.mp h2
        obtain ⟨rest_sunk, hsink_r, rfl⟩ := opt_map_some_eq hsink
        rw [h2', Nat.zero_add] at h1a
        exact ⟨rfl,
          fun P' u₁ u₂ hu₁ _ hA hL =>
            wrapIg_noJump_sim env hnq (Nat.le_trans hqm hu₁) hsunk h2' (hc.lift hA hL),
          sinkJpToJmpAlts_walk env j n q₁ ps' b' eb₁ c₀ hnq h0b heb₁ rest rest_sunk
            hqm h1a hsink_r hsunk hc₂_eq hc₀ hc⟩
      · rw [ite_eq_right h2] at hsink; cases hsink
end

/-- Sinking a 1-use non-recursive `.jp j ps' b'` onto its unique `.jmp j as` site is sound. -/
private theorem JpSim.sink_jp_to_jmp (env : LEnv) (j : Nat) (ps' : List LcParam)
    (b' k k_sunk : LcCode) (h0b : countJmp j b' = 0) (h1k : countJmp j k = 1)
    (hsink : sinkJpToJmp j ps' b' k = some k_sunk) :
    JpSim env (.jp j ps' b' k) k_sunk :=
  JpSim.of_single fun c n hwf n₁' e₁ hrun₁ => by
    obtain ⟨hle₁, _⟩ := lowerCode_bindersGe env (.jp j ps' b' k) c n hrun₁
    dsimp only [lowerCode] at hrun₁
    let ts := ps'.map (·.ty.toTTy)
    obtain ⟨lbl, s, hlbl, h1⟩ := lmBind_mp hrun₁
    obtain ⟨rfl, rfl⟩ := lmFresh_eq hlbl
    obtain ⟨pvs, u, hpvs, h2⟩ := lmBind_mp h1
    rw [mapM_param_freshVar_run] at hpvs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hpvs)
    obtain ⟨eb₁, q₁, heb₁, h3⟩ := lmBind_mp h2
    obtain ⟨ek₁, r₁, hek₁, hp⟩ := lmBind_mp h3
    obtain ⟨rfl, rfl⟩ := lmPure_eq hp
    rw [bindAll_jps_cons,
      lowerCode_jp_unused env _ j n (ps'.map (fun (p : LcParam) => p.ty)) b' h0b]
      at heb₁
    obtain ⟨hq₁_le, _⟩ := lowerCode_bindersGe env b' _ (n + 1 + ts.length) heb₁
    have hnq : n < q₁ :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_trans (Nat.le_add_right _ _) hq₁_le)
    obtain ⟨_, hgek₁⟩ := lowerCode_bindersGe env k _ q₁ hek₁
    let c₀ := restrictCtxFor b' c
    have heb₁_c₀ : (lowerCode env
        (c₀.bindAll ps' ((mkFreshVars ts (n + 1)).map vArg)) b').run
        (n + 1 + ts.length) = .ok (eb₁, q₁) := by
      rw [← restrictCtxFor_bindAll_lowerCode env b' c]; exact heb₁
    let cfg := some (n, mkFreshVars ts (n + 1), eb₁)
    have hwig : (wrapIg cfg (lowerCode env
        { c with jps := (j, n, ps'.map (·.ty)) :: c.jps } k)).run q₁ =
        .ok (optIg cfg ek₁, r₁) := lmBind_mpr hek₁ rfl
    have hsunk₀ : HasSunkJp j n (ps'.map (·.ty))
        { c with jps := (j, n, ps'.map (·.ty)) :: c.jps } c :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl,
       by dsimp only [List.lookup]; rw [beq_self_eq_true],
       fun j₀ hne => by dsimp only [List.lookup]; rw [beq_eq_false_iff_ne.mpr hne],
       fun j₀ l₀ ts₀ hlu => Nat.ne_of_lt (hwf.2.2.1 j₀ l₀ ts₀ hlu),
       fun l₀ hlu => Nat.ne_of_lt (hwf.2.2.2 l₀ hlu)⟩
    have hc₀_sim : LCtxSim false EqEnv n n c₀ c₀ := (restrictCtxFor_wf b' hwf).toSim
    have hc_walk : LCtxSim false EqEnv q₁ n c c :=
      hwf.toSim.lift
        (fun h => h.mono (Nat.le_of_lt hnq) (Nat.le_refl _) fun _ _ _ _ hp => hp)
        (fun h => h.mono (Nat.le_of_lt hnq) (Nat.le_refl _) fun _ _ _ _ hp => hp)
    obtain ⟨_, e₂, r₂, he₂, hr₂, hwp_walk⟩ :=
      sinkJpToJmp_walk env j n q₁ ps' b' eb₁ c₀ hnq h0b heb₁_c₀ k k_sunk
        (Nat.le_refl q₁) h1k hsink hsunk₀ rfl hc₀_sim hc_walk hwig
    refine ⟨hle₁, e₂, r₂, he₂, hr₂, fun Γ _ Q X ρ₀ J₀ _ _ m₀ _ ⟨rfl, rfl⟩ hwpG => ?_⟩
    have hig_wp : LExpr.wp Γ Q X (optIg cfg ek₁) ρ₀ J₀ m₀ := by
      refine inlineGroupLExpr_wp hnq (mkFreshVars_map_ty ts (n + 1)) hgek₁
        (fun xs m' ρ_s J_s hρ hJ hwb => ?_)
        (fun xs m' K hwb => strip_jenv_wp env c ps' b' (List.length_map ..) hwf heb₁ K m' hwb)
        hwpG
      let P_fr₀ : EnvPred := fun ρ_a J_a ρ_b J_b =>
        (∀ i < n, ρ_a i = ρ_b i) ∧ (∀ l < n, J_a l = J_b l)
      have harg_fr : ∀ {a}, argIdsBelow a n → ArgSim P_fr₀ n n a a := fun {a} ha =>
        ⟨ha, ha, rfl, fun ρ_a _ ρ_b _ hp τ => by
          cases a with
          | imm _ _ => rfl
          | var vid vt =>
            dsimp only [LArg.eval]
            by_cases ht : vt = τ
            · subst ht; rw [ite_eq_left rfl, ite_eq_left rfl]
              dsimp only [VEnv.get]; rw [hp.1 vid ha]
            · rw [ite_eq_right ht, ite_eq_right ht]⟩
      have hlbl_fr : ∀ {us l}, l < n → LblSim P_fr₀ n n us l l := fun hl =>
        ⟨hl, hl, fun _ J_a _ J_b hp k₀ hg =>
          ⟨k₀, by dsimp only [JEnv.get] at hg ⊢; rw [← hp.2 _ hl]; exact hg, fun _ _ h => h⟩⟩
      have hc_fr₀ : LCtxSim false P_fr₀ n n c c :=
        { fn_eq := rfl, ret_eq := rfl, params_eq := rfl
          rt_sim := harg_fr hwf.1
          vars_sim := fun x a t h => ⟨a, h, harg_fr (hwf.2.1 x a t h)⟩
          jps_sim := fun j₀ l us h => ⟨l, h, hlbl_fr (hwf.2.2.1 j₀ l us h)⟩
          loop_sim := by
            cases hl : c.loop?
            · trivial
            · dsimp only [LoopSim]; exact hlbl_fr (hwf.2.2.2 _ hl) }
      let P_fr := P_fr₀.pushVars (n + 1) (n + 1) ts
      have hc_fr := ((hc_fr₀.lift (P' := P_fr₀) (m₁ := n + 1) (m₂ := n + 1)
        (fun h => h.mono (Nat.le_succ _) (Nat.le_succ _) fun _ _ _ _ hp => hp)
        (fun h => h.mono (Nat.le_succ _) (Nat.le_succ _) fun _ _ _ _ hp => hp)).lift
        (P' := P_fr) (m₁ := n + 1 + ts.length) (m₂ := n + 1 + ts.length)
        (fun h => h.pushVars_old) (fun h => h.pushVars_old)).bindAll ps'
        (ArgSim.pushVars_new P_fr₀ ts (n + 1) (n + 1))
      obtain ⟨_, eb₁', _, heb₁', _, hsim_fr⟩ :=
        (CodeSim.refl env b').2 hc_fr (fun hd => by cases hd) heb₁
      rw [heb₁] at heb₁'; obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj heb₁')
      exact hsim_fr Γ Q X (ρ₀.bind (mkFreshVars ts (n + 1)) ts xs) J₀
        (ρ_s.bind (mkFreshVars ts (n + 1)) ts xs) J_s m' (fun h => by cases h)
        ⟨ρ₀, ρ_s, xs, ⟨fun i hi => (hρ i hi).symm, fun l hl => (hJ l hl).symm⟩, rfl, rfl⟩ hwb
    exact hwp_walk Γ Q X ρ₀ J₀ ρ₀ J₀ m₀ (fun h => by cases h) ⟨rfl, rfl⟩ hig_wp

private theorem inlineJmpSite_not_ret (j : Nat) (ps' : List LcParam) (b' : LcCode)
    (x : Nat) : ∀ (k k_in : LcCode),
      inlineJmpSite j ps' b' k = some k_in → isRetVar x k = false
  | .ret _, _, h => by cases h
  | .let_ .., _, _ | .jp .., _, _ | .jmp .., _, _ | .cases .., _, _ | .unreach, _, _
  | .oset .., _, _ | .uset .., _, _ | .sset .., _, _ | .setTag .., _, _
  | .inc .., _, _ | .dec .., _, _ | .del .., _, _ => rfl

private theorem sink_inline_map {α β : Type} {f : α → β} {o₁ o₂ : Option α} {b₂ : β}
    {R : α → α → Prop} {S : β → β → Prop}
    (hin : o₂.map f = some b₂)
    (hrec : ∀ a₂, o₂ = some a₂ → ∃ a₁, o₁ = some a₁ ∧ R a₁ a₂)
    (hcongr : ∀ {a₁ a₂}, R a₁ a₂ → S (f a₁) (f a₂)) :
    ∃ b₁, o₁.map f = some b₁ ∧ S b₁ b₂ := by
  obtain ⟨a₂, ha₂, rfl⟩ := opt_map_some_eq hin
  obtain ⟨a₁, ha₁, hR⟩ := hrec a₂ ha₂
  exact ⟨f a₁, by rw [ha₁]; rfl, hcongr hR⟩

mutual
private theorem sinkJpToJmp_to_inlineJmpSite (env : LEnv) (j base : Nat)
    (ps' : List LcParam) (b' : LcCode)
    (h0b : countJmp j b' = 0) (hps_ge : ∀ p' ∈ ps', base ≤ p'.id) :
    ∀ (k k_in : LcCode),
      maxIdCode k < base →
      inlineJmpSite j ps' b' k = some k_in →
      ∃ k_sunk, sinkJpToJmp j ps' b' k = some k_sunk ∧ JpSim env k_sunk k_in
  | .jmp j' as, k_in, hmax, hin => by
    dsimp only [maxIdCode] at hmax
    dsimp only [inlineJmpSite, sinkJpToJmp] at hin ⊢
    by_cases h1 : (j == j') = true
    · rw [ite_eq_left h1] at hin ⊢
      by_cases h2 : (as.length == ps'.length) = true
      · rw [ite_eq_left h2] at hin ⊢; injection hin with h; subst h
        exact ⟨.jp j ps' b' (.jmp j as), rfl,
          JpSim.elim_immediate_jp env j ps' b' as h0b
            fun p' hp' => Nat.lt_of_lt_of_le (Nat.max_lt.mp hmax).2 (hps_ge p' hp')⟩
      · rw [ite_eq_right h2] at hin; cases hin
    · rw [ite_eq_right h1] at hin; cases hin
  | .let_ x ty v k₁, k_in, hmax, hin => by
    dsimp only [maxIdCode] at hmax
    have hk_lt := (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).2
    dsimp only [inlineJmpSite, sinkJpToJmp] at hin ⊢
    by_cases hu : codeUsesVar x b' = true
    · rw [ite_eq_left hu] at hin; cases hin
    · rw [ite_eq_right hu] at hin ⊢
      obtain ⟨k₁_in, hin₁, rfl⟩ := opt_map_some_eq hin
      obtain ⟨k₁_sunk, hsink₁, hsim₁⟩ :=
        sinkJpToJmp_to_inlineJmpSite env j base ps' b' h0b hps_ge k₁ k₁_in hk_lt hin₁
      have hnr₁ := inlineJmpSite_not_ret j ps' b' x k₁ k₁_in hin₁
      have hnr₂ := sinkJpToJmp_not_ret j ps' b' x k₁ k₁_sunk hsink₁
      have hmk : mkLetKeepTail x ty v k₁ k₁_in = mkLetKeepTail x ty v k₁_sunk k₁_in := by
        dsimp only [mkLetKeepTail]; rw [hnr₁, hnr₂]
      rw [hmk]
      exact ⟨.let_ x ty v k₁_sunk, by rw [hsink₁]; rfl,
        JpSim.mkLetKeepTail_congr env x ty v (fun hr => by rw [hnr₂] at hr; cases hr) hsim₁⟩
  | .jp j' ps₁ b₁ k₁, k_in, hmax, hin => by
    dsimp only [maxIdCode] at hmax
    have hbk := Nat.max_lt.mp (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).2
    dsimp only [inlineJmpSite, sinkJpToJmp] at hin ⊢
    by_cases hg : (j == j' || !(countJmp j' b' == 0)) = true
    · rw [ite_eq_left hg] at hin; cases hin
    · rw [ite_eq_right hg] at hin ⊢
      by_cases hc1 : (countJmp j b₁ == 1 && countJmp j k₁ == 0) = true
      · rw [ite_eq_left hc1] at hin ⊢
        by_cases hall : ps₁.all (fun p => !codeUsesVar p.id b') = true
        · rw [ite_eq_left hall] at hin ⊢
          exact sink_inline_map hin
            (fun b₁_in hin_b =>
              sinkJpToJmp_to_inlineJmpSite env j base ps' b' h0b hps_ge b₁ b₁_in hbk.1 hin_b)
            (fun hsim_b => JpSim.jp_congr env j' ps₁ hsim_b (JpSim.refl env k₁))
        · rw [ite_eq_right hall] at hin; cases hin
      · rw [ite_eq_right hc1] at hin ⊢
        by_cases hc2 : (countJmp j b₁ == 0 && countJmp j k₁ == 1) = true
        · rw [ite_eq_left hc2] at hin ⊢
          exact sink_inline_map hin
            (fun k₁_in hin_k =>
              sinkJpToJmp_to_inlineJmpSite env j base ps' b' h0b hps_ge k₁ k₁_in hbk.2 hin_k)
            (fun hsim_k => JpSim.jp_congr env j' ps₁ (JpSim.refl env b₁) hsim_k)
        · rw [ite_eq_right hc2] at hin; cases hin
  | .cases x alts, _, hmax, hin => by
    dsimp only [maxIdCode] at hmax; dsimp only [inlineJmpSite, sinkJpToJmp] at hin ⊢
    exact sink_inline_map hin
      (fun a hin_a => sinkJpToJmpAlts_to_inlineJmpSite env j base ps' b' h0b hps_ge alts a
        (Nat.max_lt.mp hmax).2 hin_a)
      (JpSim.cases_congr env x)
  | .oset x i y k₁, _, hmax, hin => by
    dsimp only [maxIdCode] at hmax; dsimp only [inlineJmpSite, sinkJpToJmp] at hin ⊢
    exact sink_inline_map hin
      (fun a h => sinkJpToJmp_to_inlineJmpSite env j base ps' b' h0b hps_ge k₁ a
        (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).2 h)
      (JpSim.oset_congr env x i y)
  | .uset x i y k₁, _, hmax, hin => by
    dsimp only [maxIdCode] at hmax; dsimp only [inlineJmpSite, sinkJpToJmp] at hin ⊢
    exact sink_inline_map hin
      (fun a h => sinkJpToJmp_to_inlineJmpSite env j base ps' b' h0b hps_ge k₁ a
        (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).2 h)
      (JpSim.uset_congr env x i y)
  | .sset x m o y t k₁, _, hmax, hin => by
    dsimp only [maxIdCode] at hmax; dsimp only [inlineJmpSite, sinkJpToJmp] at hin ⊢
    exact sink_inline_map hin
      (fun a h => sinkJpToJmp_to_inlineJmpSite env j base ps' b' h0b hps_ge k₁ a
        (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).2 h)
      (JpSim.sset_congr env x m o y t)
  | .setTag x c k₁, _, hmax, hin => by
    dsimp only [maxIdCode] at hmax; dsimp only [inlineJmpSite, sinkJpToJmp] at hin ⊢
    exact sink_inline_map hin
      (fun a h =>
        sinkJpToJmp_to_inlineJmpSite env j base ps' b' h0b hps_ge k₁ a (Nat.max_lt.mp hmax).2 h)
      (JpSim.setTag_congr env x c)
  | .inc x m c k₁, _, hmax, hin => by
    dsimp only [maxIdCode] at hmax; dsimp only [inlineJmpSite, sinkJpToJmp] at hin ⊢
    exact sink_inline_map hin
      (fun a h =>
        sinkJpToJmp_to_inlineJmpSite env j base ps' b' h0b hps_ge k₁ a (Nat.max_lt.mp hmax).2 h)
      (JpSim.inc_congr env x m c)
  | .dec x m c k₁, _, hmax, hin => by
    dsimp only [maxIdCode] at hmax; dsimp only [inlineJmpSite, sinkJpToJmp] at hin ⊢
    exact sink_inline_map hin
      (fun a h =>
        sinkJpToJmp_to_inlineJmpSite env j base ps' b' h0b hps_ge k₁ a (Nat.max_lt.mp hmax).2 h)
      (JpSim.dec_congr env x m c)
  | .del x k₁, _, hmax, hin => by
    dsimp only [maxIdCode] at hmax; dsimp only [inlineJmpSite, sinkJpToJmp] at hin ⊢
    exact sink_inline_map hin
      (fun a h =>
        sinkJpToJmp_to_inlineJmpSite env j base ps' b' h0b hps_ge k₁ a (Nat.max_lt.mp hmax).2 h)
      (JpSim.del_congr env x)
  | .ret _, _, _, hin | .unreach, _, _, hin => by cases hin

private theorem sinkJpToJmpAlts_to_inlineJmpSite (env : LEnv) (j base : Nat)
    (ps' : List LcParam) (b' : LcCode)
    (h0b : countJmp j b' = 0) (hps_ge : ∀ p' ∈ ps', base ≤ p'.id) :
    ∀ (alts alts_in : List (LcPat × LcCode)),
      maxIdAlts alts < base →
      inlineJmpSiteAlts j ps' b' alts = some alts_in →
      ∃ alts_sunk, sinkJpToJmpAlts j ps' b' alts = some alts_sunk ∧
        JpAltsSim env alts_sunk alts_in
  | [], _, _, hin => by cases hin
  | (p, b₁) :: rest, alts_in, hmax, hin => by
    dsimp only [maxIdAlts] at hmax; obtain ⟨hb_lt, hr_lt⟩ := Nat.max_lt.mp hmax
    dsimp only [inlineJmpSiteAlts, sinkJpToJmpAlts] at hin ⊢
    by_cases h1 : (countJmp j b₁ == 1 && countJmpAlts j rest == 0) = true
    · rw [ite_eq_left h1] at hin ⊢
      exact sink_inline_map hin
        (fun a h => sinkJpToJmp_to_inlineJmpSite env j base ps' b' h0b hps_ge b₁ a hb_lt h)
        (fun hsim_b => ⟨rfl, hsim_b, JpAltsSim.refl env rest⟩)
    · rw [ite_eq_right h1] at hin ⊢
      by_cases h2 : (countJmp j b₁ == 0) = true
      · rw [ite_eq_left h2] at hin ⊢
        exact sink_inline_map hin
          (fun a h => sinkJpToJmpAlts_to_inlineJmpSite env j base ps' b' h0b hps_ge rest a hr_lt h)
          (fun hsim_r => ⟨rfl, JpSim.refl env b₁, hsim_r⟩)
      · rw [ite_eq_right h2] at hin; cases hin
end

private theorem jpInline_isRetVar (x : Nat) :
    ∀ (k : LcCode), isRetVar x k = true → jpInline k = k
  | .ret (.var _), _ => rfl
  | .ret .erased, h => by cases h
  | .let_ .., h | .jp .., h | .jmp .., h | .cases .., h | .unreach, h
  | .oset .., h | .uset .., h | .sset .., h | .setTag .., h
  | .inc .., h | .dec .., h | .del .., h => by cases h

mutual
theorem jpInline_sim (env : LEnv) : ∀ (code : LcCode), JpSim env code (jpInline code)
  | .let_ x ty v k =>
    JpSim.mkLetKeepTail_congr env x ty v (jpInline_isRetVar x k) (jpInline_sim env k)
  | .jp j ps b k => fun hc {_ _} hrun => by
    have ⟨code', heq, hres⟩ :
        ∃ code', jpInline (.jp j ps b k) = code' ∧ JpSim env (.jp j ps b k) code' := by
      dsimp only [jpInline]
      have hcongr : JpSim env (.jp j ps b k) (.jp j ps (jpInline b) (jpInline k)) :=
        JpSim.jp_congr env j ps (jpInline_sim env b) (jpInline_sim env k)
      by_cases h0 : (countJmp j (jpInline k) == 0) = true
      · rw [ite_eq_left h0]
        exact ⟨_, rfl, hcongr.trans (JpSim.unused_jp env j ps (jpInline b) (jpInline k)
          (beq_iff_eq.mp h0))⟩
      · rw [ite_eq_right h0]
        by_cases h1 : (countJmp j (jpInline k) == 1 &&
            countJmp j (jpInline b) == 0 && paramsDistinct ps) = true
        · rw [ite_eq_left h1]
          have h1' := Bool.and_eq_true .. |>.mp h1
          have h1'' := Bool.and_eq_true .. |>.mp h1'.1
          have h1k : countJmp j (jpInline k) = 1 := beq_iff_eq.mp h1''.1
          have h0b : countJmp j (jpInline b) = 0 := beq_iff_eq.mp h1''.2
          let b_opt := jpInline b
          let k_opt := jpInline k
          let base := Nat.max j (Nat.max (maxIdParams ps)
            (Nat.max (maxIdCode b_opt) (maxIdCode k_opt))) + 1
          have hjb : j < base := Nat.lt_succ_of_le (Nat.le_max_left ..)
          have hps_b : maxIdParams ps < base :=
            Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
          have hb_b : maxIdCode b_opt < base :=
            Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left ..)
              (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))
          have hk_b : maxIdCode k_opt < base :=
            Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right ..)
              (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))
          have halpha : JpSim env (.jp j ps b_opt k_opt)
              (let (ps', σ₀, next₀) := freshParams [] base ps
               let (b', _) := alphaRenameCode σ₀ [] next₀ b_opt
               .jp j ps' b' k_opt) :=
            JpSim.alpha_jp env j ps b_opt k_opt hps_b hb_b
          have hnext₀_ge := freshParams_next_le ps [] base
          rcases hfp : freshParams [] base ps with ⟨ps', σ₀, next₀⟩
          rw [hfp] at hnext₀_ge halpha; dsimp only at hnext₀_ge halpha ⊢
          rcases hab : alphaRenameCode σ₀ [] next₀ b_opt with ⟨b', next₁⟩
          rw [hab] at halpha; dsimp only at halpha ⊢
          cases hin : inlineJmpSite j ps' b' k_opt with
          | none => exact ⟨_, rfl, hcongr⟩
          | some inlined =>
            have h0b' : countJmp j b' = 0 := by
              have h := alphaRenameCode_countJmp_zero j base hjb b_opt σ₀ [] next₀
                hnext₀_ge (fun _ _ hlu => by cases hlu) (Or.inr h0b)
              rw [hab] at h; exact h
            have hps_ge : ∀ p' ∈ ps', base ≤ p'.id := fun p' hp' => by
              have h := freshParams_ids_ge ps [] base p'
              rw [hfp] at h; exact h hp'
            obtain ⟨k_sunk, hsink, hsim_in⟩ :=
              sinkJpToJmp_to_inlineJmpSite env j base ps' b' h0b' hps_ge k_opt inlined hk_b hin
            exact ⟨_, rfl, hcongr.trans (halpha.trans
              (JpSim.trans (JpSim.sink_jp_to_jmp env j ps' b' k_opt k_sunk h0b' h1k hsink)
                hsim_in))⟩
        · rw [ite_eq_right h1]; exact ⟨_, rfl, hcongr⟩
    rw [heq]; exact hres hc hrun
  | .jmp j as => JpSim.refl env (.jmp j as)
  | .cases x alts => JpSim.cases_congr env x (jpInlineAlts_sim env alts)
  | .ret a => JpSim.refl env (.ret a)
  | .unreach => JpSim.refl env .unreach
  | .oset x i y k => JpSim.oset_congr env x i y (jpInline_sim env k)
  | .uset x i y k => JpSim.uset_congr env x i y (jpInline_sim env k)
  | .sset x n o y t k => JpSim.sset_congr env x n o y t (jpInline_sim env k)
  | .setTag x c k => JpSim.setTag_congr env x c (jpInline_sim env k)
  | .inc x n c k => JpSim.inc_congr env x n c (jpInline_sim env k)
  | .dec x n c k => JpSim.dec_congr env x n c (jpInline_sim env k)
  | .del x k => JpSim.del_congr env x (jpInline_sim env k)

theorem jpInlineAlts_sim (env : LEnv) :
    ∀ (alts : List (LcPat × LcCode)), JpAltsSim env alts (jpInlineAlts alts)
  | [] => trivial
  | (_, b) :: rest => ⟨rfl, jpInline_sim env b, jpInlineAlts_sim env rest⟩
end

/-- `jpInline` preserves successful `Lower1.lowerCode` lowering. -/
theorem jpInline_lower_ok (env : LEnv) (c : LCtx) (code : LcCode) (n n₁' : Nat) (e₁ : LExpr)
    (hwf : LCtxWf c n) (hrun : (lowerCode env c code).run n = .ok (e₁, n₁')) :
    ∃ e₂ n₂', (lowerCode env c (jpInline code)).run n = .ok (e₂, n₂') := by
  obtain ⟨_, e₂, n₂', hrun₂, _, _⟩ := (jpInline_sim env code) hwf.toSim hrun
  exact ⟨e₂, n₂', hrun₂⟩

/-- Headline `LExprSem` forward weakest-precondition soundness of `jpInline` (`<= std3`,
unconditional across all exceptional postconditions `X : XPost`). -/
theorem jpInline_sound (env : LEnv) (c : LCtx) (code : LcCode) (n n₁' : Nat) (e₁ : LExpr)
    (hwf : LCtxWf c n) (hrun : (lowerCode env c code).run n = .ok (e₁, n₁')) :
    ∃ e₂ n₂', (lowerCode env c (jpInline code)).run n = .ok (e₂, n₂') ∧
      ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
        (ρ : VEnv) (J : JEnv) (m : Mem 64),
        LExpr.wp Γ Q X e₁ ρ J m → LExpr.wp Γ Q X e₂ ρ J m := by
  obtain ⟨_, e₂, n₂', hrun₂, _, hwp⟩ := (jpInline_sim env code) hwf.toSim hrun
  exact ⟨e₂, n₂', hrun₂, fun Γ {_} Q X ρ J m h1 =>
    hwp Γ Q X ρ J ρ J m (fun h => by cases h) ⟨rfl, rfl⟩ h1⟩

/-- End-to-end `TFlatFn` / `Func.wp` soundness corollary of `jpInline` via `LExprSem`. -/
theorem jpInline_tflat_sound (env : LEnv) (c : LCtx) (code : LcCode)
    (n n₁' n₂' : Nat) (e₁ e₂ : LExpr) (name : Sym) (ps : List LVar) (ret : Ty)
    (fn₂ : Frontend.C0.TFlatFn)
    (hwf : LCtxWf c n) (hrun₁ : (lowerCode env c code).run n = .ok (e₁, n₁'))
    (hrun₂ : (lowerCode env c (jpInline code)).run n = .ok (e₂, n₂'))
    (hfin : finishFn name ps ret e₂ = .ok fn₂) :
    ∃ tf : TFlat [ret],
      fn₂ = { name, as := ps.map (·.ty), rs := [ret], flat := tf } ∧
      ∀ (Γ : Env) (xs : Tup Val (ps.map (·.ty))) (m : Mem 64) (Q : Post [ret]) (X : XPost),
        LExpr.wp Γ Q X e₁ (VEnv.empty.bind ps (ps.map (·.ty)) xs) JEnv.empty m →
        Func.wp Γ
          ({ name, as := ps.map (·.ty), rs := [ret], flat := tf } : Frontend.C0.TFlatFn).toFn.body
          xs m Q X := by
  obtain ⟨e₂', n₂'', hrun₂', hwp⟩ := jpInline_sound env c code n n₁' e₁ hwf hrun₁
  rw [hrun₂] at hrun₂'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun₂')
  obtain ⟨tf, hfn, htf⟩ := finishFn_wp_of_lExpr hfin
  exact ⟨tf, hfn, fun Γ xs m Q X h1 => htf Γ xs m Q X (hwp Γ Q X _ _ m h1)⟩

end LeanQbe.T.LeanLCNF.Passes.Control
