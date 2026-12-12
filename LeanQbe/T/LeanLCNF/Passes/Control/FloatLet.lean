module

public import LeanQbe.T.LeanLCNF.Passes.Control.Lower1Sim

/-!
# Verified LCNF Pure-`let` Sinking / Floating Pass (`FloatLet` / `sinkPureLet`)

Implements and proves sound (`<= std3` directly against `LeanLCNF.LExprSem`, without `NoPanic`):
- Drops unused pure read-only `let` bindings before `cases` (`0` using alternatives).
- Sinks pure read-only `let` bindings (`lit` small/scalar, `erased`, scalar `ctor`, `oproj`,
  `uproj`, `sproj`, non-heap `box`, `unbox`, `isShared`) directly into the unique `cases`
  alternative that uses them (`1` using alternative), recursively sinking across nested `cases`.
- Commutes independent pure `let` bindings past pure `let`s (such as the `cases` scrutinee
  projection) when doing so enables sinking into a `cases`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.Control

open LeanQbe.T
open LeanQbe.T.Frontend.C0
  (LExpr LVar LArg LOp LFlatCtx TFlatFn VEnv JEnv evalArgs lBlockIds lBlockSig)
open LeanQbe.T.LeanLCNF

/-! ## 1. Free-Variable Queries and Sinkable Pure `LcVal` Predicate -/

/-- Does `a : LcArg` reference variable `x`? -/
@[expose] def argUsesVar (x : Nat) : LcArg → Bool
  | .erased => false
  | .var y => x == y

/-- Does any argument in `as` reference `x`? -/
@[expose] def argsUseVar (x : Nat) : List LcArg → Bool
  | [] => false
  | a :: as => argUsesVar x a || argsUseVar x as

/-- Does `v : LcVal` reference variable `x`? -/
@[expose] def valUsesVar (x : Nat) : LcVal → Bool
  | .lit _ | .erased => false
  | .ap f as => (x == f) || argsUseVar x as
  | .ctor _ as | .fap _ as | .pap _ as => argsUseVar x as
  | .oproj _ z | .uproj _ z | .sproj _ _ z | .reset _ z
  | .box _ z | .unbox z | .isShared z => x == z
  | .reuse z _ _ as => (x == z) || argsUseVar x as

/-- Does parameter list `ps` bind variable ID `x`? -/
@[expose] def paramsBindVar (x : Nat) : List LcParam → Bool
  | [] => false
  | p :: ps => (x == p.id) || paramsBindVar x ps

mutual
/-- Does `code : LcCode` have a free occurrence of variable `x`? -/
@[expose] def codeUsesVar (x : Nat) : LcCode → Bool
  | .let_ y _ v k => valUsesVar x v || (if x == y then false else codeUsesVar x k)
  | .jp _ ps b k =>
    (if paramsBindVar x ps then false else codeUsesVar x b) || codeUsesVar x k
  | .jmp _ as => argsUseVar x as
  | .cases y alts => (x == y) || altsUseVar x alts
  | .ret a => argUsesVar x a
  | .unreach => false
  | .oset z _ y k => (x == z) || argUsesVar x y || codeUsesVar x k
  | .uset z _ y k | .sset z _ _ y _ k => (x == z) || (x == y) || codeUsesVar x k
  | .setTag z _ k | .inc z _ _ k | .dec z _ _ k | .del z k => (x == z) || codeUsesVar x k

/-- Does any alternative body in `alts` have a free occurrence of `x`? -/
@[expose] def altsUseVar (x : Nat) : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeUsesVar x b || altsUseVar x rest
end

/-- Count how many `cases` alternatives in `alts` have a free occurrence of `x`. -/
@[expose] def countUsingAlts (x : Nat) : List (LcPat × LcCode) → Nat
  | [] => 0
  | (_, b) :: rest => (if codeUsesVar x b then 1 else 0) + countUsingAlts x rest

/-- Does `.box t` allocate a 64-bit heap box (`boxU64`)? -/
@[expose] def isHeapBoxTy : LcTy → Bool
  | .uint64 | .usize | .float => true
  | _ => false

/-- Pure read-only `LcVal` forms that neither mutate memory nor perform external calls. -/
@[expose] def isSinkablePure : LcVal → Bool
  | .lit (.nat n) => decide (n < 2 ^ 63)
  | .lit (.scalar _) | .erased => true
  | .ctor ci _ => ci.isScalar
  | .oproj _ _ | .uproj _ _ | .sproj _ _ _ => true
  | .box t _ => !isHeapBoxTy t
  | .unbox _ | .isShared _ => true
  | .lit (.str _) | .ap _ _ | .fap _ _ | .pap _ _ | .reset _ _ | .reuse _ _ _ _ => false

/-! ## 2. `sinkPureLet` Pass Definition -/

mutual
/-- Structural AST size fuel for bounded multi-level sinking across nested `cases` / pure `let`s. -/
@[expose] def codeSinkFuel : LcCode → Nat
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeSinkFuel k + 1
  | .jp _ _ b k => codeSinkFuel b + codeSinkFuel k + 1
  | .cases _ alts => altsSinkFuel alts + 1
  | .jmp _ _ | .ret _ | .unreach => 1

@[expose] def altsSinkFuel : List (LcPat × LcCode) → Nat
  | [] => 1
  | (_, b) :: rest => codeSinkFuel b + altsSinkFuel rest + 1
end

/-- Transform every alternative in `alts` that uses `x` with `sinkFn` (gated by `cnt == 1`). -/
@[expose] def insertPureIntoAlts (sinkFn : LcCode → LcCode) (x : Nat) :
    List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest =>
    (p, if codeUsesVar x b then sinkFn b else b) :: insertPureIntoAlts sinkFn x rest

/-- Attempt to sink pure `let x : ty := v` into a single `cases` branch (commuting past
independent pure `let`s when doing so reaches a sinkable `cases`). -/
@[expose] def trySinkPure : Nat → Nat → LcTy → LcVal → LcCode → Option LcCode
  | 0, _, _, _, _ => none
  | fuel + 1, x, ty, v, .cases y alts =>
    if x == y then none
    else
      let cnt := countUsingAlts x alts
      if cnt == 0 then some (.cases y alts)
      else if cnt == 1 then
        let step := fun b => (trySinkPure fuel x ty v b).getD (.let_ x ty v b)
        some (.cases y (insertPureIntoAlts step x alts))
      else none
  | fuel + 1, x, ty, v, .let_ x₂ ty₂ v₂ k₂ =>
    if isSinkablePure v₂ && !(x == x₂) && !valUsesVar x v₂ && !valUsesVar x₂ v then
      match trySinkPure fuel x ty v k₂ with
      | some k₂' => some (.let_ x₂ ty₂ v₂ k₂')
      | none => none
    else none
  | _ + 1, _, _, _, _ => none

mutual
/-- Bottom-up pure `let` sinking pass across an `LcCode` tree. -/
@[expose] def sinkPureLet : LcCode → LcCode
  | .let_ x ty v k =>
    let k' := sinkPureLet k
    if isSinkablePure v then
      match trySinkPure (codeSinkFuel k') x ty v k' with
      | some sunk => sunk
      | none => mkLetKeepTail x ty v k k'
    else mkLetKeepTail x ty v k k'
  | .jp j ps b k => .jp j ps (sinkPureLet b) (sinkPureLet k)
  | .jmp j as => .jmp j as
  | .cases x alts => .cases x (sinkPureLetAlts alts)
  | .ret a => .ret a
  | .unreach => .unreach
  | .oset x i y k => .oset x i y (sinkPureLet k)
  | .uset x i y k => .uset x i y (sinkPureLet k)
  | .sset x n o y t k => .sset x n o y t (sinkPureLet k)
  | .setTag x c k => .setTag x c (sinkPureLet k)
  | .inc x n c k => .inc x n c (sinkPureLet k)
  | .dec x n c k => .dec x n c (sinkPureLet k)
  | .del x k => .del x (sinkPureLet k)

/-- Apply `sinkPureLet` to every `cases` alternative. -/
@[expose] def sinkPureLetAlts : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest => (p, sinkPureLet b) :: sinkPureLetAlts rest
end

/-- Apply `sinkPureLet` to one declaration. -/
@[expose] def sinkPureLetDecl (d : LcDecl) : LcDecl :=
  { d with body := sinkPureLet d.body }

/-- Apply `sinkPureLet` across a whole module. -/
@[expose] def sinkPureLetModule (m : LcModule) : LcModule :=
  { m with decls := m.decls.map sinkPureLetDecl }

/-! ## 3. Context Lookup Congruence (`lowerCode_bind_unused` & `lowerCode_bind_comm`) -/

@[expose] def LCtxLookupEq (on : Nat → Bool) (c₁ c₂ : LCtx) : Prop :=
  c₁.fn = c₂.fn ∧ c₁.rt = c₂.rt ∧ c₁.retTy = c₂.retTy ∧
  c₁.params = c₂.params ∧ c₁.jps = c₂.jps ∧ c₁.loop? = c₂.loop? ∧
  ∀ z, on z = true → c₁.vars.lookup z = c₂.vars.lookup z

private theorem LCtxLookupEq.mono {on₁ on₂ : Nat → Bool} {c₁ c₂ : LCtx}
    (himp : ∀ z, on₂ z = true → on₁ z = true) (h : LCtxLookupEq on₁ c₁ c₂) :
    LCtxLookupEq on₂ c₁ c₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
   fun z hz => h.2.2.2.2.2.2 z (himp z hz)⟩

private theorem cvar_congr {on : Nat → Bool} {c₁ c₂ : LCtx} {x : Nat}
    (h : LCtxLookupEq on c₁ c₂) (hx : on x = true) : c₁.var x = c₂.var x := by
  dsimp only [LCtx.var]; rw [h.1, h.2.2.2.2.2.2 x hx]

private theorem argAt_congr {on : Nat → Bool} {c₁ c₂ : LCtx} {a : LcArg} (t : LcTy)
    (h : LCtxLookupEq on c₁ c₂)
    (ha' : ∀ z, argUsesVar z a = true → on z = true) : argAt c₁ a t = argAt c₂ a t := by
  cases a with
  | erased => rfl
  | var z => dsimp only [argAt]; rw [cvar_congr h (ha' z (by simp [argUsesVar])), h.1]

private theorem argOwn_congr {on : Nat → Bool} {c₁ c₂ : LCtx} {a : LcArg}
    (h : LCtxLookupEq on c₁ c₂) (ha' : ∀ z, argUsesVar z a = true → on z = true) :
    argOwn c₁ a = argOwn c₂ a := by
  cases a with
  | erased => rfl
  | var z => dsimp only [argOwn]; rw [cvar_congr h (ha' z (by simp [argUsesVar]))]

private theorem mapM_argOwn_congr {on : Nat → Bool} {c₁ c₂ : LCtx} (h : LCtxLookupEq on c₁ c₂) :
    ∀ (as : List LcArg), (∀ z, argsUseVar z as = true → on z = true) →
      as.mapM (argOwn c₁) = as.mapM (argOwn c₂)
  | [], _ => rfl
  | a :: as, has => by
    simp only [List.mapM_cons]
    rw [argOwn_congr h (fun z hz => has z (by simp [argsUseVar, hz])),
        mapM_argOwn_congr h as (fun z hz => has z (by simp [argsUseVar, hz]))]

private theorem mapM_argAt_tobj_congr {on : Nat → Bool} {c₁ c₂ : LCtx}
    (h : LCtxLookupEq on c₁ c₂) :
    ∀ (as : List LcArg), (∀ z, argsUseVar z as = true → on z = true) →
      (as.mapM fun a => argAt c₁ a .tobject) = (as.mapM fun a => argAt c₂ a .tobject)
  | [], _ => rfl
  | a :: as, has => by
    simp only [List.mapM_cons]
    rw [argAt_congr .tobject h (ha' := fun z hz => has z (by simp [argsUseVar, hz])),
        mapM_argAt_tobj_congr h as (fun z hz => has z (by simp [argsUseVar, hz]))]

private theorem mapM_zip_params_congr {on : Nat → Bool} {c₁ c₂ : LCtx}
    (h : LCtxLookupEq on c₁ c₂) :
    ∀ (as : List LcArg) (ps : List LcParam), (∀ z, argsUseVar z as = true → on z = true) →
      ((as.zip ps).mapM fun (a, p) => do pure (← argAt c₁ a p.ty, p.ty.toTTy)) =
      ((as.zip ps).mapM fun (a, p) => do pure (← argAt c₂ a p.ty, p.ty.toTTy))
  | [], _, _ | _ :: _, [], _ => rfl
  | a :: as, p :: ps, has => by
    simp only [List.zip_cons_cons, List.mapM_cons]
    rw [argAt_congr p.ty h (ha' := fun z hz => has z (by simp [argsUseVar, hz])),
        mapM_zip_params_congr h as ps (fun z hz => has z (by simp [argsUseVar, hz]))]

private theorem mapM_zip_tys_congr {on : Nat → Bool} {c₁ c₂ : LCtx}
    (h : LCtxLookupEq on c₁ c₂) :
    ∀ (as : List LcArg) (ts : List LcTy), (∀ z, argsUseVar z as = true → on z = true) →
      ((as.zip ts).mapM fun (a, t) => argAt c₁ a t) =
      ((as.zip ts).mapM fun (a, t) => argAt c₂ a t)
  | [], _, _ | _ :: _, [], _ => rfl
  | a :: as, t :: ts, has => by
    simp only [List.zip_cons_cons, List.mapM_cons]
    rw [argAt_congr t h (ha' := fun z hz => has z (by simp [argsUseVar, hz])),
        mapM_zip_tys_congr h as ts (fun z hz => has z (by simp [argsUseVar, hz]))]

private theorem lowerVal_lit_nat' (env : LEnv) (c : LCtx) (ty : LcTy) (n : Nat)
    (k : LArg → LM LExpr) : lowerVal env c ty (.lit (.nat n)) k =
      if n < 2 ^ 63 then k (imm64 (2 * n + 1))
      else match env.bigNatLits.lookup n with
        | some slot => readBigNatLit c.rt slot n k
        | none => lfail s!"LeanLCNF ({c.fn}): big Nat literal {n} has no global slot" := rfl

private theorem lowerVal_lit_str' (env : LEnv) (c : LCtx) (ty : LcTy) (s : String)
    (k : LArg → LM LExpr) : lowerVal env c ty (.lit (.str s)) k =
      match env.strLits.lookup s with
      | some slot => readStrLit c.rt slot s k
      | none => lfail s!"LeanLCNF ({c.fn}): string literal has no global slot" := rfl

private theorem lowerReset_rt_congr (n : Nat) (x : LArg) {c₁ c₂ : LCtx} (hrt : c₁.rt = c₂.rt)
    (k : LArg → LM LExpr) : lowerReset c₁ n x k = lowerReset c₂ n x k := by
  have hdec : ∀ (j : LArg → LExpr) (i : Nat),
      lowerReset.decFields c₁ n x j i = lowerReset.decFields c₂ n x j i := by
    intro j i; induction i with
    | zero => rfl
    | succ i ih => dsimp only [lowerReset.decFields]; rw [hrt, ih]
  unfold lowerReset; congr 1; funext j; rw [hdec j n, hrt]

theorem lowerVal_lookup_congr (env : LEnv) (ty : LcTy) (v : LcVal) {c₁ c₂ : LCtx}
    (h : LCtxLookupEq (fun z => valUsesVar z v) c₁ c₂) (k : LArg → LM LExpr) :
    lowerVal env c₁ ty v k = lowerVal env c₂ ty v k := by
  rcases h with ⟨hfn, hrt, hret, hps, hjps, hloop, hlu⟩
  have hc : LCtxLookupEq (fun z => valUsesVar z v) c₁ c₂ :=
    ⟨hfn, hrt, hret, hps, hjps, hloop, hlu⟩
  cases v with
  | lit l =>
    cases l
    · rw [lowerVal_lit_nat', lowerVal_lit_nat']
      split
      · rfl
      · cases env.bigNatLits.lookup _ <;> simp only [hrt, hfn]
    · rw [lowerVal_lit_str', lowerVal_lit_str']
      cases env.strLits.lookup _ <;> simp only [hrt, hfn]
    · rfl
  | erased => rfl
  | ap f as =>
    dsimp only [lowerVal]
    rw [cvar_congr hc (by simp [valUsesVar]),
        mapM_argOwn_congr hc as (fun z hz => by simp [valUsesVar, hz]), hrt]
  | ctor ci as =>
    dsimp only [lowerVal]
    cases ci.isScalar
    · rw [mapM_argAt_tobj_congr hc as (fun z hz => by simp [valUsesVar, hz]), hrt]
    · rfl
  | oproj i z | uproj i z | sproj _ _ z | unbox z | isShared z =>
    dsimp only [lowerVal]; rw [cvar_congr hc (by simp [valUsesVar])]
  | reset n z =>
    dsimp only [lowerVal]
    rw [cvar_congr hc (by simp [valUsesVar])]
    congr 1; funext p; exact lowerReset_rt_congr n p.1 hrt k
  | reuse z ci upd as =>
    dsimp only [lowerVal]
    rw [mapM_argAt_tobj_congr hc as (fun z' hz' => by simp [valUsesVar, hz']),
        cvar_congr hc (by simp [valUsesVar])]
    apply congrArg (Bind.bind _); funext vs
    apply congrArg (Bind.bind _); funext p
    unfold lowerReuse; rw [hrt]
  | box t z =>
    change (c₁.var z >>= _) = (c₂.var z >>= _)
    rw [cvar_congr hc (by simp [valUsesVar]), hrt]
  | fap f as =>
    change lowerFap env c₁ f as ty k = lowerFap env c₂ f as ty k
    unfold lowerFap; rw [hrt, hfn]
    cases env.decls.lookup f with
    | none => dsimp only; rw [mapM_argOwn_congr hc as (fun z hz => by simp [valUsesVar, hz])]
    | some decl =>
      dsimp only
      by_cases h1 : (decl.params.isEmpty && !decl.retTy.isScalar) = true
      · simp only [h1, ↓reduceIte]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        rw [mapM_zip_params_congr hc as decl.params (fun z hz => by simp [valUsesVar, hz])]
  | pap f as =>
    change lowerPap env c₁ f as k = lowerPap env c₂ f as k
    unfold lowerPap
    cases env.funIds.lookup f with
    | none => rfl
    | some _ =>
      cases env.decls.lookup f with
      | none => rfl
      | some _ =>
        dsimp only; rw [mapM_argOwn_congr hc as (fun z hz => by simp [valUsesVar, hz]), hrt]

private theorem bindAll_lookup_congr {on : Nat → Bool} :
    ∀ (ps : List LcParam) (as : List LArg) {c₁ c₂ : LCtx},
      as.length = ps.length →
      LCtxLookupEq (fun z => if paramsBindVar z ps then false else on z) c₁ c₂ →
      LCtxLookupEq on (c₁.bindAll ps as) (c₂.bindAll ps as)
  | [], [], _, _, _, h => by
    exact h.mono fun z hz => by simp [paramsBindVar, hz]
  | p :: ps, a :: as, c₁, c₂, hlen, h => by
    dsimp only [LCtx.bindAll, List.zip_cons_cons, List.foldl_cons]
    refine bindAll_lookup_congr ps as (Nat.succ.inj hlen) ?_
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun z hz => ?_⟩
    dsimp only [LCtx.bind, List.lookup]
    cases hzp : z == p.id
    · exact h.2.2.2.2.2.2 z (by simp [paramsBindVar, hzp] at hz ⊢; exact hz)
    · rfl
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by cases h

private theorem mapM_param_freshVar_eq' :
    ∀ (ps : List LcParam),
      (ps.mapM fun p => freshVar p.ty.toTTy) = (ps.map (·.ty.toTTy)).mapM freshVar
  | [] => rfl
  | p :: ps => by simp only [List.map_cons, List.mapM_cons, mapM_param_freshVar_eq' ps]

mutual
theorem lowerCode_lookup_congr (env : LEnv) :
    ∀ (code : LcCode) {c₁ c₂ : LCtx},
      LCtxLookupEq (fun z => codeUsesVar z code) c₁ c₂ →
      lowerCode env c₁ code = lowerCode env c₂ code
  | .let_ y ty v k, c₁, c₂, h => by
    unfold lowerCode
    have hst : selfTailJump? c₁ (.let_ y ty v k) = selfTailJump? c₂ (.let_ y ty v k) := by
      dsimp only [selfTailJump?]
      cases v <;> try rfl
      rename_i f as
      rw [h.2.2.2.2.2.1, h.1, h.2.2.2.1]
      cases c₂.loop? <;> try rfl
      dsimp only
      split; · rw [← h.2.2.2.1, mapM_zip_tys_congr h as c₁.params
                (fun z hz => by unfold codeUsesVar; simp [valUsesVar, hz]), h.2.2.2.1]
      · rfl
    rw [hst]
    cases selfTailJump? c₂ (.let_ y ty v k) with
    | some _ => rfl
    | none =>
      dsimp only
      rw [lowerVal_lookup_congr env ty v
            (h.mono fun z hz => by unfold codeUsesVar; simp [hz])]
      congr 1; funext r
      refine lowerCode_lookup_congr env k
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun z hz => ?_⟩
      dsimp only [LCtx.bind, List.lookup]
      cases hzy : z == y
      · exact h.2.2.2.2.2.2 z (by
          unfold codeUsesVar; have hne : (z = y) = False := by
            simp [beq_eq_false_iff_ne] at hzy; simp [hzy]
          simp [hne, hz])
      · rfl
  | .jp j ps b k, c₁, c₂, h => by
    unfold lowerCode
    congr 1; funext lbl; apply funext; intro n
    have hrun := mapM_freshVar_run (ps.map (·.ty.toTTy)) n
    rw [← mapM_param_freshVar_eq'] at hrun
    dsimp only [StateT.run] at hrun
    dsimp only [Bind.bind, StateT.bind, Except.bind]; rw [hrun]; dsimp only
    let pvs := mkFreshVars (ps.map (·.ty.toTTy)) n
    have hc' : LCtxLookupEq (fun z => codeUsesVar z (.jp j ps b k))
        { c₁ with jps := (j, lbl, ps.map (·.ty)) :: c₁.jps }
        { c₂ with jps := (j, lbl, ps.map (·.ty)) :: c₂.jps } :=
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2.1], h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
    have hb := lowerCode_lookup_congr env b (bindAll_lookup_congr ps (pvs.map vArg)
      (by simp [pvs, mkFreshVars_length]) (hc'.mono fun z hz => by unfold codeUsesVar; simp [hz]))
    have hk := lowerCode_lookup_congr env k
      (hc'.mono fun z hz => by unfold codeUsesVar; simp [hz])
    rw [hb, hk]
  | .jmp j as, c₁, c₂, h => by
    unfold lowerCode; rw [h.2.2.2.2.1, h.1]
    cases c₂.jps.lookup j with
    | none => rfl
    | some p =>
      dsimp only; split; · rfl
      · rw [mapM_zip_tys_congr h as p.2 (fun z hz => by unfold codeUsesVar; exact hz)]
  | .cases y alts, c₁, c₂, h => by
    unfold lowerCode lowerCases
    rw [cvar_congr h (by unfold codeUsesVar; simp),
        lowerAlts_lookup_congr env alts (h.mono fun z hz => by unfold codeUsesVar; simp [hz])]
  | .ret a, c₁, c₂, h => by
    unfold lowerCode; rw [← h.2.2.1, argAt_congr c₁.retTy h
      (ha' := fun z hz => by unfold codeUsesVar; exact hz)]
  | .unreach, c₁, c₂, h => by unfold lowerCode; rw [h.2.1]
  | .oset z i y k, c₁, c₂, h => by
    unfold lowerCode
    rw [cvar_congr h (by unfold codeUsesVar; simp),
        argAt_congr .tobject h (ha' := fun w hw => by unfold codeUsesVar; simp [hw]),
        lowerCode_lookup_congr env k (h.mono fun w hw => by unfold codeUsesVar; simp [hw])]
  | .uset z i y k, c₁, c₂, h => by
    unfold lowerCode
    rw [cvar_congr h (by unfold codeUsesVar; simp),
        cvar_congr h (by unfold codeUsesVar; simp),
        lowerCode_lookup_congr env k (h.mono fun w hw => by unfold codeUsesVar; simp [hw])]
  | .sset z n o y t k, c₁, c₂, h => by
    unfold lowerCode
    rw [argAt_congr t h (ha' := fun w hw => by
          unfold codeUsesVar; simp [argUsesVar] at hw; simp [hw]),
        cvar_congr h (by unfold codeUsesVar; simp),
        lowerCode_lookup_congr env k (h.mono fun w hw => by unfold codeUsesVar; simp [hw])]
  | .setTag z c k, c₁, c₂, h => by
    unfold lowerCode
    rw [cvar_congr h (by unfold codeUsesVar; simp),
        lowerCode_lookup_congr env k (h.mono fun w hw => by unfold codeUsesVar; simp [hw])]
  | .inc z n c k, c₁, c₂, h => by
    unfold lowerCode
    rw [cvar_congr h (by unfold codeUsesVar; simp),
        lowerCode_lookup_congr env k (h.mono fun w hw => by unfold codeUsesVar; simp [hw])]
  | .dec z n c k, c₁, c₂, h => by
    unfold lowerCode
    rw [h.2.1, cvar_congr h (by unfold codeUsesVar; simp),
        lowerCode_lookup_congr env k (h.mono fun w hw => by unfold codeUsesVar; simp [hw])]
  | .del z k, c₁, c₂, h => by
    unfold lowerCode
    rw [h.2.1, cvar_congr h (by unfold codeUsesVar; simp),
        lowerCode_lookup_congr env k (h.mono fun w hw => by unfold codeUsesVar; simp [hw])]

theorem lowerAlts_lookup_congr (env : LEnv) :
    ∀ (alts : List (LcPat × LcCode)) {c₁ c₂ : LCtx},
      LCtxLookupEq (fun z => altsUseVar z alts) c₁ c₂ →
      lowerAlts env c₁ alts = lowerAlts env c₂ alts
  | [], _, _, _ => rfl
  | (p, b) :: rest, _, _, h => by
    dsimp only [lowerAlts]
    rw [lowerCode_lookup_congr env b (h.mono fun z hz => by unfold altsUseVar; simp [hz]),
        lowerAlts_lookup_congr env rest (h.mono fun z hz => by unfold altsUseVar; simp [hz])]
end

theorem lowerVal_bind_unused (env : LEnv) (c : LCtx) (x : Nat) (r : LArg) (tx ty : LcTy)
    (v : LcVal) (hv : valUsesVar x v = false) (k : LArg → LM LExpr) :
    lowerVal env (c.bind x r tx) ty v k = lowerVal env c ty v k := by
  refine lowerVal_lookup_congr env ty v (c₁ := c.bind x r tx) (c₂ := c)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun z hz => ?_⟩ k
  dsimp only [LCtx.bind, List.lookup] at hz ⊢
  cases hzx : z == x
  · rfl
  · rw [beq_iff_eq.mp hzx] at hz; rw [hv] at hz; cases hz

theorem lowerCode_bind_unused (env : LEnv) (c : LCtx) (x : Nat) (r : LArg) (tx : LcTy)
    (code : LcCode) (hc : codeUsesVar x code = false) :
    lowerCode env (c.bind x r tx) code = lowerCode env c code := by
  refine lowerCode_lookup_congr env code (c₁ := c.bind x r tx) (c₂ := c)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun z hz => ?_⟩
  dsimp only [LCtx.bind, List.lookup] at hz ⊢
  cases hzx : z == x
  · rfl
  · rw [beq_iff_eq.mp hzx] at hz; rw [hc] at hz; cases hz

theorem lowerCode_bind_comm (env : LEnv) (c : LCtx) {x₁ x₂ : Nat} (hne : (x₁ == x₂) = false)
    (r₁ r₂ : LArg) (t₁ t₂ : LcTy) (code : LcCode) :
    lowerCode env ((c.bind x₁ r₁ t₁).bind x₂ r₂ t₂) code =
      lowerCode env ((c.bind x₂ r₂ t₂).bind x₁ r₁ t₁) code := by
  refine lowerCode_lookup_congr env code
    (c₁ := (c.bind x₁ r₁ t₁).bind x₂ r₂ t₂) (c₂ := (c.bind x₂ r₂ t₂).bind x₁ r₁ t₁)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun z _ => ?_⟩
  dsimp only [LCtx.bind, List.lookup]
  cases hz2 : z == x₂
  · cases hz1 : z == x₁ <;> rfl
  · have hz1 : (z == x₁) = false := by
      rw [beq_iff_eq.mp hz2, beq_eq_false_iff_ne]
      exact fun heq => by rw [heq.symm, beq_self_eq_true] at hne; cases hne
    simp [hz1]

/-! ## 4. First-Order `PureStep` Trace Unpack & Delayed-Replay Simulation -/

/-- Deterministic 1-output `OpCode` with explicit result function `fn`. -/
@[expose] def DetOp1 {sig : List Ty} {t : Ty} (code : OpCode sig [t])
    (fn : Tup Val sig → Val t) : Prop :=
  ∀ (xs : Tup Val sig) (post : Tup Val [t] → Prop),
    code.wp xs post →
      (∀ q : Tup Val [t] → Prop, q (fn xs, ()) → code.wp xs q) ∧ post (fn xs, ())

private theorem detOp1_of_rfl {sig : List Ty} {t : Ty} (code : OpCode sig [t])
    (fn : Tup Val sig → Val t)
    (heq : ∀ xs (q : Tup Val [t] → Prop), code.wp xs q = q (fn xs, ())) : DetOp1 code fn :=
  fun xs post h => ⟨fun q hq => (heq xs q).mpr hq, (heq xs post).mp h⟩

/-- `VEnv` agreement on all operand IDs strictly below `n`. -/
@[expose] def VEnvAgreeBelow (n : Nat) (ρ' ρ : VEnv) : Prop :=
  ∀ a : LArg, argIdsBelow a n → ∀ τ : Ty, LArg.eval ρ' τ a = LArg.eval ρ τ a

private theorem VEnvAgreeBelow.refl (n : Nat) (ρ : VEnv) : VEnvAgreeBelow n ρ ρ :=
  fun _ _ _ => rfl

private theorem VEnvAgreeBelow.trans_le {n m : Nat} {ρ₂ ρ₁ ρ₀ : VEnv} (hle : n ≤ m)
    (h₂₁ : VEnvAgreeBelow m ρ₂ ρ₁) (h₁₀ : VEnvAgreeBelow n ρ₁ ρ₀) : VEnvAgreeBelow n ρ₂ ρ₀ :=
  fun a ha τ => (h₂₁ a (argIdsBelow_mono hle ha) τ).trans (h₁₀ a ha τ)

private theorem VEnvAgreeBelow.set_ge {n id : Nat} (hle : n ≤ id) (ρ : VEnv) (t : Ty) (v : Val t) :
    VEnvAgreeBelow n (ρ.set id t v) ρ :=
  fun _ ha _ => larg_eval_set_below ha hle

private theorem evalArgs_of_agreeBelow {n : Nat} {ρ' ρ : VEnv} (hag : VEnvAgreeBelow n ρ' ρ) :
    ∀ {as : List LArg} (ts : List Ty), (∀ a ∈ as, argIdsBelow a n) →
      evalArgs ρ' ts as = evalArgs ρ ts as
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => rfl
  | a :: as, t :: ts, hmem => by
    dsimp only [evalArgs]
    rw [hag a (hmem a (List.mem_cons_self ..)) t,
        evalArgs_of_agreeBelow hag ts (fun b hb => hmem b (List.mem_cons_of_mem _ hb))]

private theorem argsSim_idsBelow₂ {P : EnvPred} {n₁ n₂ : Nat} :
    ∀ {as₁ as₂ : List LArg}, ArgsSim P n₁ n₂ as₁ as₂ → ∀ a ∈ as₂, argIdsBelow a n₂
  | [], [], _, _, h => by cases h
  | _ :: _, _ :: _, ⟨ha, hr⟩, _, hm => by
    rcases List.mem_cons.mp hm with rfl | htl
    · exact ha.2.1
    · exact argsSim_idsBelow₂ hr _ htl
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => False.elim h

/-- Reified pure read-only `LExpr` instruction step (`.let_` with `DetOp1` or `.load`). -/
inductive PureStep where
  | op1 (t : Ty) (sig : List Ty) (code : OpCode sig [t]) (fn : Tup Val sig → Val t)
      (as : List LArg) (id : Nat)
  | load (t : Ty) (a : LArg) (id : Nat)

/-- Wrap a list of `PureStep`s around a continuation `LExpr`. -/
@[expose] def PureStep.wrap : List PureStep → LExpr → LExpr
  | [], ek => ek
  | .op1 t sig code _ as id :: rest, ek =>
    .let_ { rs := [t], sig, code, args := as } [{ id, name := "", ty := t }] (wrap rest ek)
  | .load t a id :: rest, ek =>
    .load t a { id, name := "", ty := t } (wrap rest ek)

/-- Deterministic environment evaluator for a `PureStep` trace in fixed memory `m`. -/
@[expose] def PureStep.eval : List PureStep → Mem 64 → VEnv → Option VEnv
  | [], _, ρ => some ρ
  | .op1 t sig _ fn as id :: rest, m, ρ =>
    match evalArgs ρ sig as with
    | none => none
    | some xs => PureStep.eval rest m (ρ.set id t (fn xs))
  | .load t a id :: rest, m, ρ =>
    match LArg.eval ρ i64 a with
    | none => none
    | some ptr =>
      match loadVal m t ptr with
      | none => none
      | some val => PureStep.eval rest m (ρ.set id t val)

/-- Output of running a pure value builder independent of its continuation `k`. -/
structure PureTrace where
  steps : List PureStep
  res : LArg
  next : Nat

abbrev PureBuilder := Nat → Except String PureTrace

@[expose] def pbToLM (pb : PureBuilder) (k : LArg → LM LExpr) : LM LExpr :=
  fun n =>
    match pb n with
    | .error e => .error e
    | .ok tr =>
      match (k tr.res).run tr.next with
      | .error e => .error e
      | .ok (ek, n') => .ok (PureStep.wrap tr.steps ek, n')

private theorem pbToLM_run (pb : PureBuilder) (k : LArg → LM LExpr) (n : Nat) :
    (pbToLM pb k).run n =
      match pb n with
      | .error e => .error e
      | .ok tr =>
        match (k tr.res).run tr.next with
        | .error e => .error e
        | .ok (ek, n') => .ok (PureStep.wrap tr.steps ek, n') := rfl

@[expose] def pbPure (r : LArg) : PureBuilder := fun n => .ok ⟨[], r, n⟩

@[expose] def pbOp1 (t : Ty) {sig : List Ty} (code : OpCode sig [t])
    (fn : Tup Val sig → Val t) (as : List LArg) (f : LArg → PureBuilder) : PureBuilder :=
  fun n =>
    match f (.var n t) (n + 1) with
    | .error e => .error e
    | .ok tr => .ok ⟨.op1 t sig code fn as n :: tr.steps, tr.res, tr.next⟩

@[expose] def pbLoad0 (t : Ty) (a : LArg) (f : LArg → PureBuilder) : PureBuilder :=
  fun n =>
    match f (.var n t) (n + 1) with
    | .error e => .error e
    | .ok tr => .ok ⟨.load t a n :: tr.steps, tr.res, tr.next⟩

@[expose] def pbAddrOf (x : LArg) (off : Nat) (f : LArg → PureBuilder) : PureBuilder :=
  if off == 0 then f x
  else pbOp1 i64 (.add i64) (fun ⟨a, b, ()⟩ => a + b) [x, imm64 off] f

@[expose] def pbLoadAt (t : Ty) (x : LArg) (off : Nat) (f : LArg → PureBuilder) : PureBuilder :=
  pbAddrOf x off fun a => pbLoad0 t a f

@[expose] def pbConvW (m n : Nat) (x : LArg) (f : LArg → PureBuilder) : PureBuilder :=
  if m == n then f x
  else if m < n then
    pbOp1 (.bits n) (.zext m n) (fun ⟨a, ()⟩ => a.setWidth n) [x] f
  else pbOp1 (.bits n) (.trunc m n) (fun ⟨a, ()⟩ => a.setWidth n) [x] f

@[expose] def pbVar (c : LCtx) (z : Nat) (f : LArg → PureBuilder) : PureBuilder :=
  fun n =>
    match c.vars.lookup z with
    | some (za, _) => f za n
    | none => .error s!"LeanLCNF ({c.fn}): unbound variable x.{z}"

/-- Reified `PureBuilder` for every `v` satisfying `isSinkablePure v = true`. -/
@[expose] def mkPureVal (c : LCtx) (ty : LcTy) (v : LcVal) : PureBuilder :=
  let w := ty.width
  match v with
  | .lit (.nat n) => pbPure (imm64 (2 * n + 1))
  | .lit (.scalar n) => pbPure (imm w n)
  | .erased => pbPure (imm w (if ty.isScalar then 0 else 1))
  | .ctor ci _ => pbPure (imm w (if ty.isScalar then ci.cidx else 2 * ci.cidx + 1))
  | .oproj i z | .uproj i z => pbVar c z fun za => pbLoadAt i64 za (8 + 8 * i) pbPure
  | .sproj n off z => pbVar c z fun za => pbLoadAt ty.toTTy za (8 + 8 * n + off) pbPure
  | .box t z =>
    pbVar c z fun za =>
      match t with
      | .uint8 | .uint16 | .uint32 =>
        pbConvW t.width 64 za fun x64 =>
          pbOp1 i64 (.shl i64) (fun ⟨a, b, ()⟩ => a <<< (b.toNat % 64)) [x64, imm64 1] fun s =>
            pbOp1 i64 (.or i64) (fun ⟨a, b, ()⟩ => a ||| b) [s, imm64 1] pbPure
      | _ => pbPure za
  | .unbox z =>
    pbVar c z fun za =>
      match ty with
      | .uint64 | .usize | .float => pbLoadAt i64 za 8 pbPure
      | _ =>
        pbOp1 i64 (.lshr i64) (fun ⟨a, b, ()⟩ => a >>> (b.toNat % 64)) [za, imm64 1] fun u =>
          pbConvW 64 w u pbPure
  | .isShared z =>
    pbVar c z fun za =>
      pbLoadAt i32 za 0 fun rc =>
        pbOp1 .bool (.cmp .ne i32) (fun ⟨a, b, ()⟩ => decide (a ≠ b)) [rc, imm 32 1] fun b =>
          pbOp1 i8 (.ofBool 8) (fun ⟨c, ()⟩ => BitVec.ofNat 8 c.toNat) [b] pbPure
  | _ => fun _ => .error "not sinkable pure"

private theorem pbToLM_op1 (t : Ty) {sig : List Ty} (code : OpCode sig [t])
    (fn : Tup Val sig → Val t) (as : List LArg)
    (f : LArg → PureBuilder) (k : LArg → LM LExpr) :
    LeanLCNF.op1 t code as (fun r => pbToLM (f r) k) = pbToLM (pbOp1 t code fn as f) k := by
  funext n
  dsimp only [LeanLCNF.op1, pbToLM, pbOp1, Bind.bind, StateT.bind, Except.bind,
    Pure.pure, StateT.pure, Except.pure, freshVar, fresh, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, vArg, StateT.run]
  cases f (.var n t) (n + 1) with
  | error _ => rfl
  | ok tr =>
    dsimp only
    cases k tr.res tr.next <;> rfl

private theorem pbToLM_load0 (t : Ty) (a : LArg) (f : LArg → PureBuilder) (k : LArg → LM LExpr) :
    (do let v ← freshVar t; pure (.load t a v (← pbToLM (f (vArg v)) k))) =
      pbToLM (pbLoad0 t a f) k := by
  funext n
  dsimp only [pbToLM, pbLoad0, Bind.bind, StateT.bind, Except.bind,
    Pure.pure, StateT.pure, Except.pure, freshVar, fresh, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, vArg, StateT.run]
  cases f (.var n t) (n + 1) with
  | error _ => rfl
  | ok tr =>
    dsimp only
    cases k tr.res tr.next <;> rfl

private theorem pbToLM_loadAt (t : Ty) (x : LArg) (off : Nat) (f : LArg → PureBuilder)
    (k : LArg → LM LExpr) :
    loadAt t x off (fun r => pbToLM (f r) k) = pbToLM (pbLoadAt t x off f) k := by
  unfold loadAt addrOf pbLoadAt pbAddrOf
  by_cases h0 : (off == 0) = true
  · simp only [h0, ↓reduceIte, pbToLM_load0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    unfold add64
    have h1 : (fun a => do let v ← freshVar t; pure (LExpr.load t a v (← pbToLM (f (vArg v)) k))) =
        (fun a => pbToLM (pbLoad0 t a f) k) := funext fun a => pbToLM_load0 t a f k
    rw [h1, pbToLM_op1]

private theorem pbToLM_convW (m n : Nat) (x : LArg) (f : LArg → PureBuilder)
    (k : LArg → LM LExpr) :
    convW m n x (fun r => pbToLM (f r) k) = pbToLM (pbConvW m n x f) k := by
  unfold convW pbConvW
  by_cases h1 : (m == n) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : m < n <;> (simp only [h2, ↓reduceIte]; exact pbToLM_op1 ..)

private theorem pbToLM_var (c : LCtx) (z : Nat) (f : LArg → PureBuilder) (k : LArg → LM LExpr)
    (g : LArg × LcTy → LM LExpr) (hg : ∀ a t, g (a, t) = pbToLM (f a) k) :
    (c.var z >>= g) = pbToLM (pbVar c z f) k := by
  funext n
  dsimp only [LCtx.var, pbVar, pbToLM, LeanLCNF.lfail, Bind.bind, StateT.bind, Except.bind,
    Pure.pure, StateT.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  cases c.vars.lookup z with
  | none => rfl
  | some p => rcases p with ⟨a, t⟩; exact congrFun (hg a t) n

theorem lowerVal_eq_pbToLM (env : LEnv) (c : LCtx) (ty : LcTy) {v : LcVal}
    (hpure : isSinkablePure v = true) (k : LArg → LM LExpr) :
    lowerVal env c ty v k = pbToLM (mkPureVal c ty v) k := by
  have hk : ∀ r, k r = pbToLM (pbPure r) k := by
    intro r; funext n; dsimp only [pbToLM, pbPure, PureStep.wrap, StateT.run]
    cases k r n <;> rfl
  cases v with
  | lit l =>
    cases l with
    | nat n =>
      dsimp only [isSinkablePure] at hpure; rw [decide_eq_true_eq] at hpure
      rw [lowerVal_lit_nat']; simp only [hpure, ↓reduceIte]; dsimp only [mkPureVal]; exact hk _
    | scalar n => dsimp only [lowerVal, mkPureVal]; exact hk _
    | str _ => cases hpure
  | erased => dsimp only [lowerVal, mkPureVal]; exact hk _
  | ctor ci _ =>
    dsimp only [isSinkablePure] at hpure
    dsimp only [lowerVal, mkPureVal]; simp only [hpure, ↓reduceIte]; exact hk _
  | oproj i z | uproj i z =>
    dsimp only [lowerVal, mkPureVal]
    refine pbToLM_var c z _ k _ fun xa _ => ?_
    dsimp only; conv => lhs; arg 4; ext r; rw [hk r]
    exact pbToLM_loadAt i64 xa (8 + 8 * i) pbPure k
  | sproj n off z =>
    dsimp only [lowerVal, mkPureVal]
    refine pbToLM_var c z _ k _ fun xa _ => ?_
    dsimp only; conv => lhs; arg 4; ext r; rw [hk r]
    exact pbToLM_loadAt ty.toTTy xa (8 + 8 * n + off) pbPure k
  | box t z =>
    dsimp only [isSinkablePure] at hpure; rw [Bool.not_eq_true'] at hpure
    cases t <;> try (simp [isHeapBoxTy] at hpure; done)
    all_goals
      dsimp only [lowerVal, mkPureVal, boxSmall, shl64, or64]
      refine pbToLM_var c z _ k _ fun xa _ => ?_
      dsimp only
      simp only [← pbToLM_convW, ← pbToLM_op1, ← hk]
  | unbox z =>
    cases ty <;> dsimp only [lowerVal, mkPureVal, lshr64]
    all_goals
      refine pbToLM_var c z _ k _ fun xa _ => ?_
      dsimp only
      simp only [← pbToLM_loadAt, ← pbToLM_op1, ← pbToLM_convW, ← hk]
  | isShared z =>
    dsimp only [lowerVal, mkPureVal, cmpOp, boolToU8]
    refine pbToLM_var c z _ k _ fun xa _ => ?_
    dsimp only
    simp only [← pbToLM_loadAt, ← pbToLM_op1, ← hk]
  | ap _ _ | fap _ _ | pap _ _ | reset _ _ | reuse _ _ _ _ => cases hpure

/-- Simulation invariant on a `PureBuilder` pair `(pb₁, pb₂)` with deterministic `PureStep.eval`. -/
@[expose] def PureBuilderSim (P : EnvPred) (n₁ n₂ : Nat) (pb₁ pb₂ : PureBuilder) : Prop :=
  ∀ {tr₁ : PureTrace}, pb₁ n₁ = .ok tr₁ →
    n₁ ≤ tr₁.next ∧ argIdsBelow tr₁.res tr₁.next ∧
    (∀ (q₂ : Nat), n₂ ≤ q₂ →
      ∃ tr₂ : PureTrace, pb₂ q₂ = .ok tr₂ ∧
        q₂ ≤ tr₂.next ∧ argIdsBelow tr₂.res tr₂.next ∧
        argBitsWidth tr₁.res = argBitsWidth tr₂.res) ∧
    ∀ {ek₁ : LExpr} (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
      (ρ₁ : VEnv) (J₁ : JEnv) (m : Mem 64),
      LExpr.wp Γ Q X (PureStep.wrap tr₁.steps ek₁) ρ₁ J₁ m →
      ∃ ρ₁' : VEnv,
        PureStep.eval tr₁.steps m ρ₁ = some ρ₁' ∧
        VEnvAgreeBelow n₁ ρ₁' ρ₁ ∧
        LExpr.wp Γ Q X ek₁ ρ₁' J₁ m ∧
        ∀ (q₂ : Nat), n₂ ≤ q₂ → ∀ {tr₂ : PureTrace}, pb₂ q₂ = .ok tr₂ →
          ∀ {ek₂ : LExpr} (Γ₂ : Env) {rs₂ : List Ty} (Q₂ : Post rs₂) (X₂ : XPost)
            (ρ₂ : VEnv) (J₂ : JEnv) (ρ₂_l : VEnv) (J₂_l : JEnv),
            P ρ₁ J₁ ρ₂ J₂ → VEnvAgreeBelow n₂ ρ₂_l ρ₂ →
            ∃ ρ₂' : VEnv,
              VEnvAgreeBelow q₂ ρ₂' ρ₂_l ∧
              (∀ τ : Ty, LArg.eval ρ₂' τ tr₂.res = LArg.eval ρ₁' τ tr₁.res) ∧
              (LExpr.wp Γ₂ Q₂ X₂ ek₂ ρ₂' J₂_l m →
                LExpr.wp Γ₂ Q₂ X₂ (PureStep.wrap tr₂.steps ek₂) ρ₂_l J₂_l m)

private theorem PureBuilderSim.pure {P : EnvPred} {n₁ n₂ : Nat} {r₁ r₂ : LArg}
    (hr : ArgSim P n₁ n₂ r₁ r₂) : PureBuilderSim P n₁ n₂ (pbPure r₁) (pbPure r₂) := by
  intro tr₁ h₁; simp only [pbPure, Except.ok.injEq] at h₁; subst h₁
  refine ⟨Nat.le_refl _, hr.1,
    fun q₂ hq₂ => ⟨⟨[], r₂, q₂⟩, rfl, Nat.le_refl _, argIdsBelow_mono hq₂ hr.2.1, hr.2.2.1⟩, ?_⟩
  intro _ _ _ _ _ ρ₁ J₁ _ hwp
  refine ⟨ρ₁, rfl, VEnvAgreeBelow.refl n₁ ρ₁, hwp,
    fun q₂ _ {tr₂} h₂ _ _ _ _ _ ρ₂ J₂ ρ₂_l _ hp hag₂ => ?_⟩
  simp only [pbPure, Except.ok.injEq] at h₂; subst h₂
  exact ⟨ρ₂_l, VEnvAgreeBelow.refl q₂ ρ₂_l,
    fun τ => (hag₂ r₂ hr.2.1 τ).trans (hr.2.2.2 ρ₁ J₁ ρ₂ J₂ hp τ), id⟩

private theorem PureBuilderSim.op1 {P : EnvPred} {n₁ n₂ : Nat} (t : Ty) {sig : List Ty}
    (code : OpCode sig [t]) (fn : Tup Val sig → Val t) {as₁ as₂ : List LArg}
    (hdet : DetOp1 code fn) (has : ArgsSim P n₁ n₂ as₁ as₂) {f₁ f₂ : LArg → PureBuilder}
    (hf : ∀ (q₂ : Nat), n₂ ≤ q₂ → ∀ (P' : EnvPred),
      (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' (n₁ + 1) (q₂ + 1) a b) →
      ArgSim P' (n₁ + 1) (q₂ + 1) (.var n₁ t) (.var q₂ t) →
      PureBuilderSim P' (n₁ + 1) (q₂ + 1) (f₁ (.var n₁ t)) (f₂ (.var q₂ t))) :
    PureBuilderSim P n₁ n₂ (pbOp1 t code fn as₁ f₁) (pbOp1 t code fn as₂ f₂) := by
  intro tr₁ h₁; dsimp only [pbOp1] at h₁
  cases hsub₁ : f₁ (.var n₁ t) (n₁ + 1) with
  | error _ => rw [hsub₁] at h₁; cases h₁
  | ok sub₁ =>
    rw [hsub₁, Except.ok.injEq] at h₁; subst h₁
    let P_s (q₂ : Nat) : EnvPred := fun ρ₁_s J₁ ρ₂_s J₂ =>
      ∃ (ρ₁ ρ₂ ρ₂_l : VEnv) (val : Val t), P ρ₁ J₁ ρ₂ J₂ ∧ VEnvAgreeBelow n₂ ρ₂_l ρ₂ ∧
        ρ₁_s = ρ₁.set n₁ t val ∧ ρ₂_s = ρ₂_l.set q₂ t val
    have hSub (q₂ : Nat) (hq₂ : n₂ ≤ q₂) :=
      hf q₂ hq₂ (P_s q₂)
        (fun ha => ⟨argIdsBelow_mono (Nat.le_succ _) ha.1,
          argIdsBelow_mono (Nat.le_trans hq₂ (Nat.le_succ _)) ha.2.1, ha.2.2.1,
          fun _ J₁ _ J₂ ⟨ρ₁, ρ₂, ρ₂_l, val, hp, hag₂, h1, h2⟩ τ => by
            subst h1 h2
            rw [larg_eval_set_below (argIdsBelow_mono hq₂ ha.2.1) (Nat.le_refl _),
                larg_eval_set_below ha.1 (Nat.le_refl _), hag₂ _ ha.2.1 τ]
            exact ha.2.2.2 ρ₁ J₁ ρ₂ J₂ hp τ⟩)
        ⟨Nat.lt_succ_self _, Nat.lt_succ_self _, by cases t <;> rfl,
         fun _ _ _ _ ⟨_, _, _, _, _, _, h1, h2⟩ _ => by
          subst h1 h2; rw [larg_eval_vArg_set, larg_eval_vArg_set]⟩ hsub₁
    have h0 := hSub n₂ (Nat.le_refl _)
    refine ⟨Nat.le_trans (Nat.le_succ _) h0.1, h0.2.1, fun q₂ hq₂ => ?_, ?_⟩
    · obtain ⟨sub₂, hsub₂, hle₂, hres₂, hw⟩ := (hSub q₂ hq₂).2.2.1 (q₂ + 1) (Nat.le_refl _)
      exact ⟨⟨.op1 t sig code fn as₂ q₂ :: sub₂.steps, sub₂.res, sub₂.next⟩,
        by dsimp only [pbOp1]; rw [hsub₂],
        Nat.le_trans (Nat.le_succ _) hle₂, hres₂, hw⟩
    · intro ek₁ Γ _ Q X ρ₁ J₁ m ⟨_, xs, hev₁, hop⟩
      obtain ⟨hback, hpost⟩ := hdet xs _ hop
      let val := fn xs
      obtain ⟨ρ₁', heval₁, hag₁, hwp₁, _⟩ := h0.2.2.2 Γ Q X (ρ₁.set n₁ t val) J₁ m hpost
      refine ⟨ρ₁', by dsimp only [PureStep.eval]; rw [hev₁]; exact heval₁,
        hag₁.trans_le (Nat.le_succ _) (VEnvAgreeBelow.set_ge (Nat.le_refl _) ρ₁ t val),
        hwp₁, fun q₂ hq₂ {tr₂} htr₂ {ek₂} Γ₂ _ Q₂ X₂ ρ₂ J₂ ρ₂_l J₂_l hp hag₂ => ?_⟩
      dsimp only [pbOp1] at htr₂
      cases hsub₂ : f₂ (.var q₂ t) (q₂ + 1) with
      | error _ => rw [hsub₂] at htr₂; cases htr₂
      | ok sub₂ =>
        rw [hsub₂, Except.ok.injEq] at htr₂; subst htr₂
        obtain ⟨ρ₁'', heval₁', _, _, hrep_q⟩ :=
          (hSub q₂ hq₂).2.2.2 Γ Q X (ρ₁.set n₁ t val) J₁ m hpost
        rw [heval₁] at heval₁'; injection heval₁' with hρeq; subst hρeq
        obtain ⟨ρ₂', hag₂', heval_r, hwrap₂⟩ :=
          hrep_q (q₂ + 1) (Nat.le_refl _) hsub₂ (ek₂ := ek₂) Γ₂ Q₂ X₂
            (ρ₂_l.set q₂ t val) J₂ (ρ₂_l.set q₂ t val) J₂_l
            ⟨ρ₁, ρ₂, ρ₂_l, val, hp, hag₂, rfl, rfl⟩ (VEnvAgreeBelow.refl _ _)
        refine ⟨ρ₂', hag₂'.trans_le (Nat.le_succ _)
          (VEnvAgreeBelow.set_ge (Nat.le_refl _) ρ₂_l t val), heval_r, fun hwp₂ => ?_⟩
        refine ⟨rfl, xs, ?_, hback _ (hwrap₂ hwp₂)⟩
        rw [evalArgs_of_agreeBelow hag₂ sig (argsSim_idsBelow₂ has),
            evalArgs_eq_of_argsSim hp sig has]
        exact hev₁

private theorem PureBuilderSim.load0 {P : EnvPred} {n₁ n₂ : Nat} (t : Ty) {a₁ a₂ : LArg}
    (ha : ArgSim P n₁ n₂ a₁ a₂) {f₁ f₂ : LArg → PureBuilder}
    (hf : ∀ (q₂ : Nat), n₂ ≤ q₂ → ∀ (P' : EnvPred),
      (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' (n₁ + 1) (q₂ + 1) a b) →
      ArgSim P' (n₁ + 1) (q₂ + 1) (.var n₁ t) (.var q₂ t) →
      PureBuilderSim P' (n₁ + 1) (q₂ + 1) (f₁ (.var n₁ t)) (f₂ (.var q₂ t))) :
    PureBuilderSim P n₁ n₂ (pbLoad0 t a₁ f₁) (pbLoad0 t a₂ f₂) := by
  intro tr₁ h₁; dsimp only [pbLoad0] at h₁
  cases hsub₁ : f₁ (.var n₁ t) (n₁ + 1) with
  | error _ => rw [hsub₁] at h₁; cases h₁
  | ok sub₁ =>
    rw [hsub₁, Except.ok.injEq] at h₁; subst h₁
    let P_s (q₂ : Nat) : EnvPred := fun ρ₁_s J₁ ρ₂_s J₂ =>
      ∃ (ρ₁ ρ₂ ρ₂_l : VEnv) (val : Val t), P ρ₁ J₁ ρ₂ J₂ ∧ VEnvAgreeBelow n₂ ρ₂_l ρ₂ ∧
        ρ₁_s = ρ₁.set n₁ t val ∧ ρ₂_s = ρ₂_l.set q₂ t val
    have hSub (q₂ : Nat) (hq₂ : n₂ ≤ q₂) :=
      hf q₂ hq₂ (P_s q₂)
        (fun h => ⟨argIdsBelow_mono (Nat.le_succ _) h.1,
          argIdsBelow_mono (Nat.le_trans hq₂ (Nat.le_succ _)) h.2.1, h.2.2.1,
          fun _ J₁ _ J₂ ⟨ρ₁, ρ₂, ρ₂_l, val, hp, hag₂, h1, h2⟩ τ => by
            subst h1 h2
            rw [larg_eval_set_below (argIdsBelow_mono hq₂ h.2.1) (Nat.le_refl _),
                larg_eval_set_below h.1 (Nat.le_refl _), hag₂ _ h.2.1 τ]
            exact h.2.2.2 ρ₁ J₁ ρ₂ J₂ hp τ⟩)
        ⟨Nat.lt_succ_self _, Nat.lt_succ_self _, by cases t <;> rfl,
         fun _ _ _ _ ⟨_, _, _, _, _, _, h1, h2⟩ _ => by
          subst h1 h2; rw [larg_eval_vArg_set, larg_eval_vArg_set]⟩ hsub₁
    have h0 := hSub n₂ (Nat.le_refl _)
    refine ⟨Nat.le_trans (Nat.le_succ _) h0.1, h0.2.1, fun q₂ hq₂ => ?_, ?_⟩
    · obtain ⟨sub₂, hsub₂, hle₂, hres₂, hw⟩ := (hSub q₂ hq₂).2.2.1 (q₂ + 1) (Nat.le_refl _)
      exact ⟨⟨.load t a₂ q₂ :: sub₂.steps, sub₂.res, sub₂.next⟩,
        by dsimp only [pbLoad0]; rw [hsub₂],
        Nat.le_trans (Nat.le_succ _) hle₂, hres₂, hw⟩
    · intro ek₁ Γ _ Q X ρ₁ J₁ m ⟨_, ptr, hev₁, val, hload, hpost⟩
      obtain ⟨ρ₁', heval₁, hag₁, hwp₁, _⟩ := h0.2.2.2 Γ Q X (ρ₁.set n₁ t val) J₁ m hpost
      refine ⟨ρ₁', by dsimp only [PureStep.eval]; rw [hev₁]; dsimp only; rw [hload]; exact heval₁,
        hag₁.trans_le (Nat.le_succ _) (VEnvAgreeBelow.set_ge (Nat.le_refl _) ρ₁ t val),
        hwp₁, fun q₂ hq₂ {tr₂} htr₂ {ek₂} Γ₂ _ Q₂ X₂ ρ₂ J₂ ρ₂_l J₂_l hp hag₂ => ?_⟩
      dsimp only [pbLoad0] at htr₂
      cases hsub₂ : f₂ (.var q₂ t) (q₂ + 1) with
      | error _ => rw [hsub₂] at htr₂; cases htr₂
      | ok sub₂ =>
        rw [hsub₂, Except.ok.injEq] at htr₂; subst htr₂
        obtain ⟨ρ₁'', heval₁', _, _, hrep_q⟩ :=
          (hSub q₂ hq₂).2.2.2 Γ Q X (ρ₁.set n₁ t val) J₁ m hpost
        rw [heval₁] at heval₁'; injection heval₁' with hρeq; subst hρeq
        obtain ⟨ρ₂', hag₂', heval_r, hwrap₂⟩ :=
          hrep_q (q₂ + 1) (Nat.le_refl _) hsub₂ (ek₂ := ek₂) Γ₂ Q₂ X₂
            (ρ₂_l.set q₂ t val) J₂ (ρ₂_l.set q₂ t val) J₂_l
            ⟨ρ₁, ρ₂, ρ₂_l, val, hp, hag₂, rfl, rfl⟩ (VEnvAgreeBelow.refl _ _)
        refine ⟨ρ₂', hag₂'.trans_le (Nat.le_succ _)
          (VEnvAgreeBelow.set_ge (Nat.le_refl _) ρ₂_l t val), heval_r, fun hwp₂ => ?_⟩
        refine ⟨rfl, ptr, ?_, val, hload, hwrap₂ hwp₂⟩
        rw [hag₂ a₂ ha.2.1 i64, ha.2.2.2 ρ₁ J₁ ρ₂ J₂ hp i64]; exact hev₁

private theorem PureBuilderSim.loadAt {P : EnvPred} {n₁ n₂ : Nat} (t : Ty) {x₁ x₂ : LArg}
    (off : Nat) (hx : ArgSim P n₁ n₂ x₁ x₂) {f₁ f₂ : LArg → PureBuilder}
    (hf : ∀ (m₁ m₂ : Nat) (P' : EnvPred) (r₁ r₂ : LArg), n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ m₂ a b) →
      ArgSim P' m₁ m₂ r₁ r₂ →
      PureBuilderSim P' m₁ m₂ (f₁ r₁) (f₂ r₂)) :
    PureBuilderSim P n₁ n₂ (pbLoadAt t x₁ off f₁) (pbLoadAt t x₂ off f₂) := by
  unfold pbLoadAt pbAddrOf
  by_cases h0 : (off == 0) = true
  · simp only [h0, ↓reduceIte]
    exact PureBuilderSim.load0 t hx fun q₂ hq₂ P' hA hr =>
      hf (n₁ + 1) (q₂ + 1) P' _ _ (Nat.le_succ _) (Nat.le_trans hq₂ (Nat.le_succ _)) hA hr
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    refine PureBuilderSim.op1 i64 (.add i64) (fun ⟨a, b, ()⟩ => a + b)
      (detOp1_of_rfl _ _ fun ⟨_, _, ()⟩ _ => rfl)
      (ArgsSim.two hx (imm64_sim ..)) fun q₂ hq₂ P₁ hA₁ ha => ?_
    exact PureBuilderSim.load0 t ha fun s₂ hs₂ P₂ hA₂ hr =>
      hf (n₁ + 2) (s₂ + 1) P₂ _ _ (by omega) (by omega) (fun h => hA₂ (hA₁ h)) hr

private theorem PureBuilderSim.convW {P : EnvPred} {n₁ n₂ : Nat} (m n : Nat) {x₁ x₂ : LArg}
    (hx : ArgSim P n₁ n₂ x₁ x₂) {f₁ f₂ : LArg → PureBuilder}
    (hf : ∀ (m₁ m₂ : Nat) (P' : EnvPred) (r₁ r₂ : LArg), n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a b}, ArgSim P n₁ n₂ a b → ArgSim P' m₁ m₂ a b) →
      ArgSim P' m₁ m₂ r₁ r₂ →
      PureBuilderSim P' m₁ m₂ (f₁ r₁) (f₂ r₂)) :
    PureBuilderSim P n₁ n₂ (pbConvW m n x₁ f₁) (pbConvW m n x₂ f₂) := by
  unfold pbConvW
  by_cases h1 : (m == n) = true
  · simp only [h1, ↓reduceIte]
    exact hf n₁ n₂ P x₁ x₂ (Nat.le_refl _) (Nat.le_refl _) (fun h => h) hx
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : m < n
    · simp only [h2, ↓reduceIte]
      exact PureBuilderSim.op1 (.bits n) (.zext m n) (fun ⟨a, ()⟩ => a.setWidth n)
        (fun ⟨_, ()⟩ _ hp => ⟨fun _ hq => hq, hp⟩) (ArgsSim.one hx)
        fun q₂ hq₂ P' hA hr =>
          hf (n₁ + 1) (q₂ + 1) P' _ _ (Nat.le_succ _) (Nat.le_trans hq₂ (Nat.le_succ _)) hA hr
    · simp only [h2, ↓reduceIte]
      exact PureBuilderSim.op1 (.bits n) (.trunc m n) (fun ⟨a, ()⟩ => a.setWidth n)
        (fun ⟨_, ()⟩ _ hp => ⟨fun _ hq => hq, hp⟩) (ArgsSim.one hx)
        fun q₂ hq₂ P' hA hr =>
          hf (n₁ + 1) (q₂ + 1) P' _ _ (Nat.le_succ _) (Nat.le_trans hq₂ (Nat.le_succ _)) hA hr

private theorem PureBuilderSim.var {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (hc : LCtxSim d P n₁ n₂ c₁ c₂) (z : Nat) {f₁ f₂ : LArg → PureBuilder}
    (hf : ∀ r₁ r₂, ArgSim P n₁ n₂ r₁ r₂ → PureBuilderSim P n₁ n₂ (f₁ r₁) (f₂ r₂)) :
    PureBuilderSim P n₁ n₂ (pbVar c₁ z f₁) (pbVar c₂ z f₂) := by
  intro tr₁ h₁; dsimp only [pbVar] at h₁
  cases hlu : c₁.vars.lookup z with
  | none => rw [hlu] at h₁; cases h₁
  | some p =>
    rcases p with ⟨za₁, zt⟩; rw [hlu] at h₁
    obtain ⟨za₂, hlu₂, hza⟩ := hc.vars_sim z za₁ zt hlu
    obtain ⟨hle₁, hres₁, hrun₂, hwp⟩ := hf za₁ za₂ hza h₁
    refine ⟨hle₁, hres₁, fun q₂ hq₂ => ?_, ?_⟩
    · obtain ⟨tr₂, htr₂, hr⟩ := hrun₂ q₂ hq₂
      exact ⟨tr₂, by dsimp only [pbVar]; rw [hlu₂]; exact htr₂, hr⟩
    · intro ek₁ Γ _ Q X ρ₁ J₁ m hwp₁
      obtain ⟨ρ₁', hev₁, hag₁, hwp_ek₁, hrep⟩ := hwp Γ Q X ρ₁ J₁ m hwp₁
      exact ⟨ρ₁', hev₁, hag₁, hwp_ek₁, fun q₂ hq₂ {tr₂} htr₂ => by
        dsimp only [pbVar] at htr₂; rw [hlu₂] at htr₂; exact hrep q₂ hq₂ htr₂⟩

theorem mkPureVal_sim {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (ty : LcTy) {v : LcVal} (hpure : isSinkablePure v = true)
    (hc : LCtxSim d P n₁ n₂ c₁ c₂) :
    PureBuilderSim P n₁ n₂ (mkPureVal c₁ ty v) (mkPureVal c₂ ty v) := by
  cases v with
  | lit l =>
    cases l with
    | nat _ => exact PureBuilderSim.pure (imm64_sim ..)
    | scalar _ => exact PureBuilderSim.pure (imm_sim ..)
    | str _ => cases hpure
  | erased => exact PureBuilderSim.pure (imm_sim ..)
  | ctor _ _ => exact PureBuilderSim.pure (imm_sim ..)
  | oproj i z | uproj i z =>
    exact PureBuilderSim.var hc z fun _ _ hza =>
      PureBuilderSim.loadAt i64 (8 + 8 * i) hza fun _ _ _ _ _ _ _ _ hr => PureBuilderSim.pure hr
  | sproj n off z =>
    exact PureBuilderSim.var hc z fun _ _ hza =>
      PureBuilderSim.loadAt ty.toTTy (8 + 8 * n + off) hza fun _ _ _ _ _ _ _ _ hr =>
        PureBuilderSim.pure hr
  | box t z =>
    dsimp only [isSinkablePure] at hpure; rw [Bool.not_eq_true'] at hpure
    cases t <;> try (simp [isHeapBoxTy] at hpure; done)
    all_goals
      dsimp only [mkPureVal]
      refine PureBuilderSim.var hc z fun _ _ hza => ?_
      first
      | exact PureBuilderSim.pure hza
      | (refine PureBuilderSim.convW _ 64 hza fun _ _ _ _ _ _ _ _ hx64 => ?_
         refine PureBuilderSim.op1 i64 (.shl i64) (fun ⟨a, b, ()⟩ => a <<< (b.toNat % 64))
           (detOp1_of_rfl _ _ fun ⟨_, _, ()⟩ _ => rfl)
           (ArgsSim.two hx64 (imm64_sim ..)) fun _ _ _ _ hs => ?_
         refine PureBuilderSim.op1 i64 (.or i64) (fun ⟨a, b, ()⟩ => a ||| b)
           (detOp1_of_rfl _ _ fun ⟨_, _, ()⟩ _ => rfl)
           (ArgsSim.two hs (imm64_sim ..)) fun _ _ _ _ hr => PureBuilderSim.pure hr)
  | unbox z =>
    cases ty <;> dsimp only [mkPureVal] <;> refine PureBuilderSim.var hc z fun _ _ hza => ?_
    (case uint64 =>
      exact PureBuilderSim.loadAt i64 8 hza fun _ _ _ _ _ _ _ _ hr => PureBuilderSim.pure hr)
    (case usize =>
      exact PureBuilderSim.loadAt i64 8 hza fun _ _ _ _ _ _ _ _ hr => PureBuilderSim.pure hr)
    (case float =>
      exact PureBuilderSim.loadAt i64 8 hza fun _ _ _ _ _ _ _ _ hr => PureBuilderSim.pure hr)
    all_goals
      refine PureBuilderSim.op1 i64 (.lshr i64) (fun ⟨a, b, ()⟩ => a >>> (b.toNat % 64))
        (detOp1_of_rfl _ _ fun ⟨_, _, ()⟩ _ => rfl)
        (ArgsSim.two hza (imm64_sim ..)) fun _ _ _ _ hu => ?_
      exact PureBuilderSim.convW 64 _ hu fun _ _ _ _ _ _ _ _ hr => PureBuilderSim.pure hr
  | isShared z =>
    dsimp only [mkPureVal]
    refine PureBuilderSim.var hc z fun _ _ hza => ?_
    refine PureBuilderSim.loadAt i32 0 hza fun _ _ _ _ _ _ _ _ hrc => ?_
    refine PureBuilderSim.op1 .bool (sig := [i32, i32]) (.cmp .ne i32)
      (fun ⟨a, b, ()⟩ => decide (a ≠ b))
      (detOp1_of_rfl _ _ fun ⟨_, _, ()⟩ _ => rfl)
      (ArgsSim.two hrc (imm_sim ..)) fun _ _ _ _ hb => ?_
    refine PureBuilderSim.op1 i8 (.ofBool 8) (fun ⟨c, ()⟩ => BitVec.ofNat 8 c.toNat)
      (detOp1_of_rfl _ _ fun ⟨_, ()⟩ _ => rfl)
      (ArgsSim.one hb) fun _ _ _ _ hr => PureBuilderSim.pure hr
  | ap _ _ | fap _ _ | pap _ _ | reset _ _ | reuse _ _ _ _ => cases hpure

/-! ## 5. Reflexive-Transitive `CodeSim` Relation and Atomic Pure-`let` Rewrites -/

private def restrictAssoc {α β : Type} (xs : List (Nat × α)) (ys : List (Nat × β)) :
    List (Nat × β) :=
  xs.filterMap fun p => (ys.lookup p.1).map (p.1, ·)

private theorem restrictAssoc_lookup {α β : Type} :
    ∀ (xs : List (Nat × α)) (ys : List (Nat × β)) (k : Nat),
      (restrictAssoc xs ys).lookup k =
        match xs.lookup k with
        | some _ => ys.lookup k
        | none => none
  | [], _, _ => rfl
  | (k₀, _) :: xr, ys, k => by
    conv => lhs; unfold restrictAssoc
    dsimp only [List.filterMap, List.lookup]
    cases hlu : ys.lookup k₀ with
    | none =>
      dsimp only [Option.map]
      change (restrictAssoc xr ys).lookup k = _
      rw [restrictAssoc_lookup xr ys k]
      cases hk : k == k₀
      · rfl
      · rw [beq_iff_eq.mp hk, hlu]; cases xr.lookup k₀ <;> rfl
    | some w₀ =>
      dsimp only [Option.map, List.lookup]
      cases hk : k == k₀
      · exact restrictAssoc_lookup xr ys k
      · rw [beq_iff_eq.mp hk, hlu]

private theorem LCtxSim.factor_mid {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (hc : LCtxSim d P n₁ n₂ c₁ c₂) :
    ∃ c_mid : LCtx,
      c_mid.fn = c₂.fn ∧ c_mid.params = c₂.params ∧
      LCtxSim d P n₁ n₂ c₁ c_mid ∧ LCtxSim false EqEnv n₂ n₂ c_mid c₂ := by
  let c_mid : LCtx :=
    { c₂ with
      vars := restrictAssoc c₁.vars c₂.vars
      jps := restrictAssoc c₁.jps c₂.jps }
  refine ⟨c_mid, rfl, rfl,
    { fn_eq := hc.fn_eq, ret_eq := hc.ret_eq, params_eq := hc.params_eq, rt_sim := hc.rt_sim
      vars_sim := fun x a₁ t h1 => by
        obtain ⟨a₂, h2, ha⟩ := hc.vars_sim x a₁ t h1
        exact ⟨a₂, by dsimp only [c_mid]; rw [restrictAssoc_lookup, h1]; exact h2, ha⟩
      jps_sim := fun j l₁ ts h1 => by
        obtain ⟨l₂, h2, hl⟩ := hc.jps_sim j l₁ ts h1
        exact ⟨l₂, by dsimp only [c_mid]; rw [restrictAssoc_lookup, h1]; exact h2, hl⟩
      loop_sim := hc.loop_sim },
    { fn_eq := rfl, ret_eq := rfl, params_eq := rfl
      rt_sim := ⟨hc.rt_sim.2.1, hc.rt_sim.2.1, rfl, fun _ _ _ _ hp _ => by rw [hp.1]⟩
      vars_sim := fun x a₂ t hm => by
        dsimp only [c_mid] at hm; rw [restrictAssoc_lookup] at hm
        cases h1 : c₁.vars.lookup x with
        | none => rw [h1] at hm; cases hm
        | some p₁ =>
          rw [h1] at hm; dsimp only at hm
          obtain ⟨a₂', h2', ha⟩ := hc.vars_sim x p₁.1 p₁.2 h1
          rw [hm] at h2'; injection h2' with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
          exact ⟨a₂, hm, ha.2.1, ha.2.1, rfl, fun _ _ _ _ hp _ => by rw [hp.1]⟩
      jps_sim := fun j l₂ ts hm => by
        dsimp only [c_mid] at hm; rw [restrictAssoc_lookup] at hm
        cases h1 : c₁.jps.lookup j with
        | none => rw [h1] at hm; cases hm
        | some p₁ =>
          rw [h1] at hm; dsimp only at hm
          obtain ⟨l₂', h2', hl⟩ := hc.jps_sim j p₁.1 p₁.2 h1
          rw [hm] at h2'; injection h2' with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
          exact ⟨l₂, hm, hl.2.1, hl.2.1,
            fun _ _ _ _ hp k hk => ⟨k, by rw [← hp.2]; exact hk, fun _ _ h => h⟩⟩
      loop_sim := by
        have hls := hc.loop_sim
        cases hl1 : c₁.loop? <;> cases hl2 : c₂.loop? <;>
          simp only [hl1, hl2, LoopSim] at hls
        · trivial
        · trivial
        · exact ⟨hls.2.1, hls.2.1,
            fun _ _ _ _ hp k hk => ⟨k, by rw [← hp.2]; exact hk, fun _ _ h => h⟩⟩ }⟩

/-- Composable `noPanic = false` `LExprSem` refinement preserving `hasSelfTail`. -/
@[expose] def CodeSim (env : LEnv) (code₁ code₂ : LcCode) : Prop :=
  (∀ fn ar, hasSelfTail fn ar code₂ = hasSelfTail fn ar code₁) ∧
  ∀ {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx},
    LCtxSim d P n₁ n₂ c₁ c₂ →
    (d = true → hasSelfTail c₂.fn c₂.params.length code₂ = false) →
    LMSim false P n₁ n₂ (lowerCode env c₁ code₁) (lowerCode env c₂ code₂)

theorem CodeSim.trans {env : LEnv} {c₁ c₂ c₃ : LcCode}
    (h₁₂ : CodeSim env c₁ c₂) (h₂₃ : CodeSim env c₂ c₃) : CodeSim env c₁ c₃ := by
  refine ⟨fun fn ar => (h₂₃.1 fn ar).trans (h₁₂.1 fn ar),
    fun {d P n₁ n₂ ctx₁ ctx₂} hc hdrop₃ n₁' e₁ hrun₁ => ?_⟩
  obtain ⟨ctx_m, hfn_m, hps_m, hc₁m, hcm₂⟩ := hc.factor_mid
  have hdrop₂ : d = true → hasSelfTail ctx_m.fn ctx_m.params.length c₂ = false := fun hd => by
    rw [hfn_m, hps_m, ← h₂₃.1]; exact hdrop₃ hd
  obtain ⟨hle₁, e₂, n₂', hrun₂, _, hwp₁₂⟩ := h₁₂.2 hc₁m hdrop₂ hrun₁
  obtain ⟨_, e₃, n₂'', hrun₃, hle₃, hwp₂₃⟩ := h₂₃.2 hcm₂ (fun hd => by cases hd) hrun₂
  refine ⟨hle₁, e₃, n₂'', hrun₃, hle₃, fun Γ _ Q X ρ₁ J₁ ρ₂ J₂ m _ hp hwp₁ => ?_⟩
  exact hwp₂₃ Γ Q X ρ₂ J₂ ρ₂ J₂ m (fun h => by cases h) ⟨rfl, rfl⟩
    (hwp₁₂ Γ Q X ρ₁ J₁ ρ₂ J₂ m (fun h => by cases h) hp hwp₁)

mutual
theorem CodeSim.refl (env : LEnv) : ∀ (code : LcCode), CodeSim env code code
  | .let_ x ty v k =>
    ⟨fun _ _ => rfl, fun {d P n₁ n₂ c₁ c₂} hc hdrop => by
      have hmk : mkLetKeepTail x ty v k k = .let_ x ty v k := by
        dsimp only [mkLetKeepTail]; cases isRetVar x k <;> simp
      have hsim : LMSim false P n₁ n₂
          (lowerCode env c₁ (.let_ x ty v k))
          (lowerCode env c₂ (mkLetKeepTail x ty v k k)) :=
        lowerCode_mkLetKeepTail_sim (noPanic := false) env x ty v k k hc (fun _ => rfl)
          (fun hd => by
            have h := hdrop hd
            conv at h => lhs; unfold hasSelfTail
            rw [Bool.or_eq_false_iff, ← hc.fn_eq, ← hc.params_eq] at h; exact h.1)
          (fun _ _ _ _ _ _ _ hfn hps hc' =>
            (CodeSim.refl env k).2 hc' fun hd => by
              have h := hdrop hd
              conv at h => lhs; unfold hasSelfTail
              rw [Bool.or_eq_false_iff] at h; rw [hfn, hps]; exact h.2)
      exact fun {_ _} h => (LMSim.congr rfl (congrArg (lowerCode env c₂) hmk.symm) hsim) h⟩
  | .jp j ps b k =>
    ⟨fun _ _ => rfl, fun hc hdrop =>
      lowerCode_jp_sim env j ps b b k k hc
        (fun _ _ _ _ _ _ _ hfn hps hc' =>
          (CodeSim.refl env b).2 hc' fun hd => by
            have h := hdrop hd; unfold hasSelfTail at h
            rw [Bool.or_eq_false_iff] at h; rw [hfn, hps]; exact h.1)
        (fun _ _ _ _ _ _ _ hfn hps hc' =>
          (CodeSim.refl env k).2 hc' fun hd => by
            have h := hdrop hd; unfold hasSelfTail at h
            rw [Bool.or_eq_false_iff] at h; rw [hfn, hps]; exact h.2)⟩
  | .jmp j as => ⟨fun _ _ => rfl, fun hc _ => lowerCode_jmp_sim env j as hc⟩
  | .cases x alts =>
    ⟨fun _ _ => rfl, fun {d P n₁ n₂ c₁ c₂} hc hdrop => by
      have hl₁ : lowerCode env c₁ (.cases x alts) = lowerCases c₁ x (lowerAlts env c₁ alts) := by
        unfold lowerCode; rfl
      have hl₂ : lowerCode env c₂ (.cases x alts) = lowerCases c₂ x (lowerAlts env c₂ alts) := by
        unfold lowerCode; rfl
      have hsim : LMSim false P n₁ n₂
          (lowerCases c₁ x (lowerAlts env c₁ alts))
          (lowerCases c₂ x (lowerAlts env c₂ alts)) :=
        lowerCases_sim (noPanic := false) x hc (CodeSim.alts_refl env alts hc fun hd => by
          have h := hdrop hd; unfold hasSelfTail at h; exact h)
      exact fun {_ _} h => (LMSim.congr hl₁ hl₂ hsim) h⟩
  | .ret a => ⟨fun _ _ => rfl, fun hc _ => lowerCode_ret_sim env a hc⟩
  | .unreach => ⟨fun _ _ => rfl, fun hc _ => lowerCode_unreach_sim env hc⟩
  | .oset x i y k =>
    ⟨fun _ _ => rfl, fun hc hdrop =>
      lowerCode_oset_sim env x i y k k hc fun _ _ _ _ _ hA hL =>
        (CodeSim.refl env k).2 (hc.lift hA hL) fun hd => by
          have h := hdrop hd; unfold hasSelfTail at h; exact h⟩
  | .uset x i y k =>
    ⟨fun _ _ => rfl, fun hc hdrop =>
      lowerCode_uset_sim env x i y k k hc fun _ _ _ _ _ hA hL =>
        (CodeSim.refl env k).2 (hc.lift hA hL) fun hd => by
          have h := hdrop hd; unfold hasSelfTail at h; exact h⟩
  | .sset x n o y t k =>
    ⟨fun _ _ => rfl, fun hc hdrop =>
      lowerCode_sset_sim env x n o y t k k hc fun _ _ _ _ _ hA hL =>
        (CodeSim.refl env k).2 (hc.lift hA hL) fun hd => by
          have h := hdrop hd; unfold hasSelfTail at h; exact h⟩
  | .setTag x c k =>
    ⟨fun _ _ => rfl, fun hc hdrop =>
      lowerCode_setTag_sim env x c k k hc fun _ _ _ _ _ hA hL =>
        (CodeSim.refl env k).2 (hc.lift hA hL) fun hd => by
          have h := hdrop hd; unfold hasSelfTail at h; exact h⟩
  | .inc x n c k =>
    ⟨fun _ _ => rfl, fun hc hdrop =>
      lowerCode_inc_sim env x n c k k hc fun _ _ _ _ _ hA hL =>
        (CodeSim.refl env k).2 (hc.lift hA hL) fun hd => by
          have h := hdrop hd; unfold hasSelfTail at h; exact h⟩
  | .dec x n c k =>
    ⟨fun _ _ => rfl, fun hc hdrop =>
      lowerCode_dec_sim env x n c k k hc fun _ _ _ _ _ hA hL =>
        (CodeSim.refl env k).2 (hc.lift hA hL) fun hd => by
          have h := hdrop hd; unfold hasSelfTail at h; exact h⟩
  | .del x k =>
    ⟨fun _ _ => rfl, fun hc hdrop =>
      lowerCode_del_sim env x k k hc fun _ _ _ _ _ hA hL =>
        (CodeSim.refl env k).2 (hc.lift hA hL) fun hd => by
          have h := hdrop hd; unfold hasSelfTail at h; exact h⟩

theorem CodeSim.alts_refl (env : LEnv) :
    ∀ (alts : List (LcPat × LcCode)) {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx},
      LCtxSim d P n₁ n₂ c₁ c₂ →
      (d = true → altsHaveSelfTail c₂.fn c₂.params.length alts = false) →
      AltsSim false P n₁ n₂ (lowerAlts env c₁ alts) (lowerAlts env c₂ alts)
  | [], _, _, _, _, _, _, _, _ => trivial
  | (p, b) :: rest, _, _, _, _, _, _, hc, hdrop =>
    ⟨rfl,
     fun _ _ _ _ _ hA hL =>
      (CodeSim.refl env b).2 (hc.lift hA hL) (fun hd => by
        have h := hdrop hd; unfold altsHaveSelfTail at h
        rw [Bool.or_eq_false_iff] at h; exact h.1),
     CodeSim.alts_refl env rest hc (fun hd => by
      have h := hdrop hd; unfold altsHaveSelfTail at h
      rw [Bool.or_eq_false_iff] at h; exact h.2)⟩
end

private theorem pure_let_lowerCode_eq (env : LEnv) (c : LCtx) (x : Nat) (ty : LcTy)
    {v : LcVal} (hpure : isSinkablePure v = true) (k : LcCode) :
    lowerCode env c (.let_ x ty v k) =
      lowerVal env c ty v fun r => lowerCode env (c.bind x r ty) k := by
  have hst : selfTailJump? c (.let_ x ty v k) = none := by
    cases v <;> first | rfl | cases hpure
  conv => lhs; unfold lowerCode
  rw [hst]

private theorem pure_let_hasSelfTail_eq (fn : String) (ar x : Nat) (ty : LcTy)
    {v : LcVal} (hpure : isSinkablePure v = true) (k : LcCode) :
    hasSelfTail fn ar (.let_ x ty v k) = hasSelfTail fn ar k := by
  have his : isSelfTail fn ar (.let_ x ty v k) = false := by
    cases v <;> first | rfl | cases hpure
  conv => lhs; unfold hasSelfTail
  rw [his, Bool.false_or]

theorem CodeSim.drop_pure_let (env : LEnv) (x : Nat) (ty : LcTy) {v : LcVal} (k : LcCode)
    (hpure : isSinkablePure v = true) (hunu : codeUsesVar x k = false) :
    CodeSim env (.let_ x ty v k) k := by
  refine ⟨fun fn ar => (pure_let_hasSelfTail_eq fn ar x ty hpure k).symm,
    fun {d P n₁ n₂ c₁ c₂} hc hdrop n₁' e₁ hrun₁ => ?_⟩
  rw [pure_let_lowerCode_eq env c₁ x ty hpure k] at hrun₁
  have hbind : (fun r => lowerCode env (c₁.bind x r ty) k) = fun _ => lowerCode env c₁ k :=
    funext fun r => lowerCode_bind_unused env c₁ x r ty k hunu
  rw [hbind, lowerVal_eq_pbToLM env c₁ ty hpure] at hrun₁
  change (match mkPureVal c₁ ty v n₁ with
    | .error e => Except.error e
    | .ok tr => match (lowerCode env c₁ k).run tr.next with
      | .error e => Except.error e
      | .ok (ek, n') => Except.ok (PureStep.wrap tr.steps ek, n')) = .ok (e₁, n₁') at hrun₁
  cases htr₁ : mkPureVal c₁ ty v n₁ with
  | error _ => rw [htr₁] at hrun₁; cases hrun₁
  | ok tr₁ =>
    rw [htr₁] at hrun₁; dsimp only at hrun₁
    cases hek₁ : (lowerCode env c₁ k).run tr₁.next with
    | error _ => rw [hek₁] at hrun₁; cases hrun₁
    | ok pk₁ =>
      rcases pk₁ with ⟨ek₁, end₁⟩
      rw [hek₁, Except.ok.injEq, Prod.mk.injEq] at hrun₁; rcases hrun₁ with ⟨rfl, rfl⟩
      obtain ⟨hle_tr₁, _, _, hwp_tr₁⟩ := mkPureVal_sim ty hpure hc htr₁
      let P_d : EnvPred := fun ρ₁' J₁ ρ₂ J₂ => ∃ ρ₁, P ρ₁ J₁ ρ₂ J₂ ∧ VEnvAgreeBelow n₁ ρ₁' ρ₁
      have hc_d : LCtxSim d P_d tr₁.next n₂ c₁ c₂ :=
        hc.lift
          (fun ha => ⟨argIdsBelow_mono hle_tr₁ ha.1, ha.2.1, ha.2.2.1,
            fun _ J₁ ρ₂ J₂ ⟨ρ₁, hp, hag⟩ τ =>
              (ha.2.2.2 ρ₁ J₁ ρ₂ J₂ hp τ).trans (hag _ ha.1 τ).symm⟩)
          (fun hl => ⟨Nat.lt_of_lt_of_le hl.1 hle_tr₁, hl.2.1,
            fun _ J₁ ρ₂ J₂ ⟨ρ₁, hp, _⟩ => hl.2.2 ρ₁ J₁ ρ₂ J₂ hp⟩)
      obtain ⟨hle_k₁, e₂, n₂', hrun₂, hle₂, hwp_k⟩ := (CodeSim.refl env k).2 hc_d hdrop hek₁
      refine ⟨Nat.le_trans hle_tr₁ hle_k₁, e₂, n₂', hrun₂, hle₂,
        fun Γ _ Q X ρ₁ J₁ ρ₂ J₂ m _ hp hwp₁ => ?_⟩
      obtain ⟨ρ₁', _, hag₁, hwp_ek₁, _⟩ := hwp_tr₁ Γ Q X ρ₁ J₁ m hwp₁
      exact hwp_k Γ Q X ρ₁' J₁ ρ₂ J₂ m (fun h => by cases h) ⟨ρ₁, hp, hag₁⟩ hwp_ek₁

theorem CodeSim.swap_pure_lets (env : LEnv) {x₁ x₂ : Nat} (ty₁ ty₂ : LcTy) {v₁ v₂ : LcVal}
    (k : LcCode) (hp₁ : isSinkablePure v₁ = true) (hp₂ : isSinkablePure v₂ = true)
    (hne : (x₁ == x₂) = false) (hu₁₂ : valUsesVar x₁ v₂ = false)
    (hu₂₁ : valUsesVar x₂ v₁ = false) :
    CodeSim env (.let_ x₁ ty₁ v₁ (.let_ x₂ ty₂ v₂ k))
      (.let_ x₂ ty₂ v₂ (.let_ x₁ ty₁ v₁ k)) := by
  refine ⟨fun fn ar => by
      rw [pure_let_hasSelfTail_eq fn ar x₂ ty₂ hp₂, pure_let_hasSelfTail_eq fn ar x₁ ty₁ hp₁,
          pure_let_hasSelfTail_eq fn ar x₁ ty₁ hp₁, pure_let_hasSelfTail_eq fn ar x₂ ty₂ hp₂],
    fun {d P n₁ n₂ c₁ c₂} hc hdrop n₁' e₁ hrun₁ => ?_⟩
  have hdrop_k : d = true → hasSelfTail c₂.fn c₂.params.length k = false := fun hd => by
    have h := hdrop hd
    rw [pure_let_hasSelfTail_eq _ _ x₂ ty₂ hp₂, pure_let_hasSelfTail_eq _ _ x₁ ty₁ hp₁] at h
    exact h
  have hlhs_eq : lowerCode env c₁ (.let_ x₁ ty₁ v₁ (.let_ x₂ ty₂ v₂ k)) =
      pbToLM (mkPureVal c₁ ty₁ v₁) (fun r₁ =>
        pbToLM (mkPureVal c₁ ty₂ v₂) (fun r₂ =>
          lowerCode env ((c₁.bind x₁ r₁ ty₁).bind x₂ r₂ ty₂) k)) := by
    rw [pure_let_lowerCode_eq env c₁ x₁ ty₁ hp₁, lowerVal_eq_pbToLM env c₁ ty₁ hp₁]
    congr 1; funext r₁
    rw [pure_let_lowerCode_eq env (c₁.bind x₁ r₁ ty₁) x₂ ty₂ hp₂,
        lowerVal_bind_unused env c₁ x₁ r₁ ty₁ ty₂ v₂ hu₁₂,
        lowerVal_eq_pbToLM env c₁ ty₂ hp₂]
  have hrhs_eq : lowerCode env c₂ (.let_ x₂ ty₂ v₂ (.let_ x₁ ty₁ v₁ k)) =
      pbToLM (mkPureVal c₂ ty₂ v₂) (fun r₂' =>
        pbToLM (mkPureVal c₂ ty₁ v₁) (fun r₁' =>
          lowerCode env ((c₂.bind x₁ r₁' ty₁).bind x₂ r₂' ty₂) k)) := by
    rw [pure_let_lowerCode_eq env c₂ x₂ ty₂ hp₂, lowerVal_eq_pbToLM env c₂ ty₂ hp₂]
    congr 1; funext r₂'
    rw [pure_let_lowerCode_eq env (c₂.bind x₂ r₂' ty₂) x₁ ty₁ hp₁,
        lowerVal_bind_unused env c₂ x₂ r₂' ty₂ ty₁ v₁ hu₂₁,
        lowerVal_eq_pbToLM env c₂ ty₁ hp₁]
    congr 1; funext r₁'
    exact lowerCode_bind_comm env c₂ (by rw [Bool.beq_comm]; exact hne) r₂' r₁' ty₂ ty₁ k
  rw [hlhs_eq] at hrun₁; rw [hrhs_eq]
  change (match mkPureVal c₁ ty₁ v₁ n₁ with
    | .error e => Except.error e
    | .ok tr =>
      match (pbToLM (mkPureVal c₁ ty₂ v₂) (fun r₂ =>
          lowerCode env ((c₁.bind x₁ tr.res ty₁).bind x₂ r₂ ty₂) k)).run tr.next with
      | .error e => Except.error e
      | .ok (ek, n') => Except.ok (PureStep.wrap tr.steps ek, n')) = .ok (e₁, n₁') at hrun₁
  cases htr₁ : mkPureVal c₁ ty₁ v₁ n₁ with
  | error _ => rw [htr₁] at hrun₁; cases hrun₁
  | ok tr₁ =>
    rw [htr₁] at hrun₁; dsimp only at hrun₁; rw [pbToLM_run] at hrun₁
    cases htr₂ : mkPureVal c₁ ty₂ v₂ tr₁.next with
    | error _ => rw [htr₂] at hrun₁; cases hrun₁
    | ok tr₂ =>
      rw [htr₂] at hrun₁; dsimp only at hrun₁
      cases hek₁ :
          (lowerCode env ((c₁.bind x₁ tr₁.res ty₁).bind x₂ tr₂.res ty₂) k).run tr₂.next with
      | error _ => rw [hek₁] at hrun₁; cases hrun₁
      | ok pk₁ =>
        rcases pk₁ with ⟨ek₁, end₁⟩
        rw [hek₁] at hrun₁; dsimp only [Except.ok.injEq, Prod.mk.injEq] at hrun₁
        rcases hrun₁ with ⟨rfl, rfl⟩
        -- Replay `v₂` on RHS at `n₂`:
        let P₁ : EnvPred := fun ρ₁' J₁ ρ₂ J₂ => ∃ ρ₁, P ρ₁ J₁ ρ₂ J₂ ∧ VEnvAgreeBelow n₁ ρ₁' ρ₁
        obtain ⟨hle₁_a, hres₁_a, hrun_rep₁, hwp_rep₁⟩ := mkPureVal_sim ty₁ hp₁ hc htr₁
        have hc_v₂ : LCtxSim d P₁ tr₁.next n₂ c₁ c₂ :=
          hc.lift
            (fun ha => ⟨argIdsBelow_mono hle₁_a ha.1, ha.2.1, ha.2.2.1,
              fun _ J₁ ρ₂ J₂ ⟨ρ₁, hp, hag⟩ τ =>
                (ha.2.2.2 ρ₁ J₁ ρ₂ J₂ hp τ).trans (hag _ ha.1 τ).symm⟩)
            (fun hl => ⟨Nat.lt_of_lt_of_le hl.1 hle₁_a, hl.2.1,
              fun _ J₁ ρ₂ J₂ ⟨ρ₁, hp, _⟩ => hl.2.2 ρ₁ J₁ ρ₂ J₂ hp⟩)
        obtain ⟨hle₁_b, hres₁_b, hrun_rep₂, hwp_rep₂⟩ := mkPureVal_sim ty₂ hp₂ hc_v₂ htr₂
        obtain ⟨tr₂', htr₂', hle₂_a, hres₂_a, hw₂⟩ := hrun_rep₂ n₂ (Nat.le_refl _)
        -- Replay `v₁` on RHS at `tr₂'.next`:
        obtain ⟨tr₁', htr₁', hle₂_b, hres₂_b, hw₁⟩ := hrun_rep₁ tr₂'.next hle₂_a
        let P_end : EnvPred := fun ρ₁'' J₁ ρ₂'' J₂ =>
          (∃ ρ₁ ρ₂, P ρ₁ J₁ ρ₂ J₂ ∧ VEnvAgreeBelow n₁ ρ₁'' ρ₁ ∧ VEnvAgreeBelow n₂ ρ₂'' ρ₂) ∧
          (∀ τ, LArg.eval ρ₂'' τ tr₁'.res = LArg.eval ρ₁'' τ tr₁.res) ∧
          (∀ τ, LArg.eval ρ₂'' τ tr₂'.res = LArg.eval ρ₁'' τ tr₂.res)
        have hle₁_ab : n₁ ≤ tr₂.next := Nat.le_trans hle₁_a hle₁_b
        have hle₂_ab : n₂ ≤ tr₁'.next := Nat.le_trans hle₂_a hle₂_b
        have hc_end : LCtxSim d P_end tr₂.next tr₁'.next
            ((c₁.bind x₁ tr₁.res ty₁).bind x₂ tr₂.res ty₂)
            ((c₂.bind x₁ tr₁'.res ty₁).bind x₂ tr₂'.res ty₂) := by
          have hc₀ := hc.lift (P' := P_end) (m₁ := tr₂.next) (m₂ := tr₁'.next)
            (fun ha => ⟨argIdsBelow_mono hle₁_ab ha.1, argIdsBelow_mono hle₂_ab ha.2.1, ha.2.2.1,
              fun _ J₁ _ J₂ ⟨⟨ρ₁, ρ₂, hp, hag₁, hag₂⟩, _, _⟩ τ =>
                (hag₂ _ ha.2.1 τ).trans ((ha.2.2.2 ρ₁ J₁ ρ₂ J₂ hp τ).trans (hag₁ _ ha.1 τ).symm)⟩)
            (fun hl => ⟨Nat.lt_of_lt_of_le hl.1 hle₁_ab, Nat.lt_of_lt_of_le hl.2.1 hle₂_ab,
              fun _ J₁ _ J₂ ⟨⟨ρ₁, ρ₂, hp, _, _⟩, _, _⟩ => hl.2.2 ρ₁ J₁ ρ₂ J₂ hp⟩)
          have hr₁_sim : ArgSim P_end tr₂.next tr₁'.next tr₁.res tr₁'.res :=
            ⟨argIdsBelow_mono hle₁_b hres₁_a, hres₂_b, hw₁, fun _ _ _ _ hp => hp.2.1⟩
          have hr₂_sim : ArgSim P_end tr₂.next tr₁'.next tr₂.res tr₂'.res :=
            ⟨hres₁_b, argIdsBelow_mono hle₂_b hres₂_a, hw₂, fun _ _ _ _ hp => hp.2.2⟩
          exact (hc₀.bind x₁ ty₁ hr₁_sim).bind x₂ ty₂ hr₂_sim
        obtain ⟨hle_k₁, ek₂, end₂, hek₂, hle_k₂, hwp_k⟩ :=
          (CodeSim.refl env k).2 hc_end hdrop_k hek₁
        refine ⟨Nat.le_trans hle₁_ab hle_k₁,
          PureStep.wrap tr₂'.steps (PureStep.wrap tr₁'.steps ek₂), end₂, ?_,
          Nat.le_trans hle₂_ab hle_k₂, fun Γ _ Q X ρ₁ J₁ ρ₂ J₂ m _ hp hwp₁ => ?_⟩
        · rw [pbToLM_run, htr₂']; dsimp only
          rw [pbToLM_run, htr₁']; dsimp only
          rw [hek₂]
        · obtain ⟨ρ₁', _, hag₁', hwp_mid₁, hdo_rep₁⟩ := hwp_rep₁ Γ Q X ρ₁ J₁ m hwp₁
          obtain ⟨ρ₁'', _, hag₁'', hwp_ek₁, hdo_rep₂⟩ := hwp_rep₂ Γ Q X ρ₁' J₁ m hwp_mid₁
          obtain ⟨ρ₂', hag₂', hev_r₂, hwrap₂⟩ :=
            hdo_rep₂ n₂ (Nat.le_refl _) htr₂' (ek₂ := PureStep.wrap tr₁'.steps ek₂) Γ Q X
              ρ₂ J₂ ρ₂ J₂ ⟨ρ₁, hp, hag₁'⟩ (VEnvAgreeBelow.refl n₂ ρ₂)
          obtain ⟨ρ₂'', hag₂'', hev_r₁, hwrap₁⟩ :=
            hdo_rep₁ tr₂'.next hle₂_a htr₁' (ek₂ := ek₂) Γ Q X ρ₂ J₂ ρ₂' J₂ hp hag₂'
          have hP_end : P_end ρ₁'' J₁ ρ₂'' J₂ :=
            ⟨⟨ρ₁, ρ₂, hp, hag₁''.trans_le hle₁_a hag₁',
              hag₂''.trans_le hle₂_a hag₂'⟩,
             fun τ => (hev_r₁ τ).trans (hag₁'' tr₁.res hres₁_a τ).symm,
             fun τ => (hag₂'' tr₂'.res hres₂_a τ).trans (hev_r₂ τ)⟩
          exact hwrap₂ (hwrap₁ (hwp_k Γ Q X ρ₁'' J₁ ρ₂'' J₂ m (fun h => by cases h) hP_end hwp_ek₁))

/-! ## 6. Memory-Pinning `cases` Simulation (`sink_into_cases`), `trySinkPure`, & Soundness -/

private def FixedMemSim (MP : Mem 64 → EnvPred) (n₁ n₂ : Nat) (act₁ act₂ : LM LExpr) : Prop :=
  ∀ {n₁' : Nat} {e₁ : LExpr},
    act₁.run n₁ = .ok (e₁, n₁') → n₁ ≤ n₁' ∧ ∃ e₂ n₂', act₂.run n₂ = .ok (e₂, n₂') ∧ n₂ ≤ n₂' ∧
      ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
        (ρ₁ : VEnv) (J₁ : JEnv) (ρ₂ : VEnv) (J₂ : JEnv) (m : Mem 64),
        MP m ρ₁ J₁ ρ₂ J₂ → LExpr.wp Γ Q X e₁ ρ₁ J₁ m → LExpr.wp Γ Q X e₂ ρ₂ J₂ m

private theorem FixedMemSim.of_family {MP : Mem 64 → EnvPred} {n₁ n₂ : Nat} {act₁ act₂ : LM LExpr}
    {P₀ : EnvPred} (h₀ : LMSim false P₀ n₁ n₂ act₁ act₂)
    (hm : ∀ m : Mem 64, LMSim false (MP m) n₁ n₂ act₁ act₂) :
    FixedMemSim MP n₁ n₂ act₁ act₂ := by
  intro n₁' e₁ hrun₁
  obtain ⟨hle₁, e₂, n₂', hrun₂, hle₂, _⟩ := h₀ hrun₁
  refine ⟨hle₁, e₂, n₂', hrun₂, hle₂, fun Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hmp hwp₁ => ?_⟩
  obtain ⟨_, e₂', _, hrun₂', _, hwp⟩ := hm m hrun₁
  rw [hrun₂] at hrun₂'; injection hrun₂' with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
  exact hwp Γ Q X ρ₁ J₁ ρ₂ J₂ m (fun h => by cases h) hmp hwp₁

private def FixedAltsSim (MP : Mem 64 → EnvPred) (n₁ n₂ : Nat) :
    List (LcPat × LM LExpr) → List (LcPat × LM LExpr) → Prop
  | [], [] => True
  | (p₁, b₁) :: r₁, (p₂, b₂) :: r₂ =>
    p₁ = p₂ ∧
    (∀ (MP' : Mem 64 → EnvPred) (m₁ m₂ : Nat), n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a b} (m : Mem 64), ArgSim (MP m) n₁ n₂ a b → ArgSim (MP' m) m₁ m₂ a b) →
      (∀ {ts a b} (m : Mem 64), LblSim (MP m) n₁ n₂ ts a b → LblSim (MP' m) m₁ m₂ ts a b) →
      (∀ (m : Mem 64) ρ₁ J₁ ρ₂ J₂, MP' m ρ₁ J₁ ρ₂ J₂ →
        ∃ ρ₁₀ J₁₀ ρ₂₀ J₂₀, MP m ρ₁₀ J₁₀ ρ₂₀ J₂₀ ∧
          VEnvAgreeBelow n₁ ρ₁ ρ₁₀ ∧ VEnvAgreeBelow n₂ ρ₂ ρ₂₀) →
      FixedMemSim MP' m₁ m₂ b₁ b₂) ∧
    FixedAltsSim MP n₁ n₂ r₁ r₂
  | _, _ => False

private theorem FixedAltsSim.lift {MP MP' : Mem 64 → EnvPred} {n₁ m₁ n₂ m₂ : Nat}
    (hm₁ : n₁ ≤ m₁) (hm₂ : n₂ ≤ m₂)
    (hA : ∀ {a b} (m : Mem 64), ArgSim (MP m) n₁ n₂ a b → ArgSim (MP' m) m₁ m₂ a b)
    (hL : ∀ {ts a b} (m : Mem 64), LblSim (MP m) n₁ n₂ ts a b → LblSim (MP' m) m₁ m₂ ts a b)
    (hB : ∀ (m : Mem 64) ρ₁ J₁ ρ₂ J₂, MP' m ρ₁ J₁ ρ₂ J₂ →
      ∃ ρ₁₀ J₁₀ ρ₂₀ J₂₀, MP m ρ₁₀ J₁₀ ρ₂₀ J₂₀ ∧
        VEnvAgreeBelow n₁ ρ₁ ρ₁₀ ∧ VEnvAgreeBelow n₂ ρ₂ ρ₂₀) :
    ∀ {as₁ as₂}, FixedAltsSim MP n₁ n₂ as₁ as₂ → FixedAltsSim MP' m₁ m₂ as₁ as₂
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hp, hb, hr⟩ =>
    ⟨hp, fun MP'' q₁ q₂ hq₁ hq₂ hA' hL' hB' =>
      hb MP'' q₁ q₂ (Nat.le_trans hm₁ hq₁) (Nat.le_trans hm₂ hq₂)
        (fun m h => hA' m (hA m h)) (fun m h => hL' m (hL m h))
        (fun m ρ₁ J₁ ρ₂ J₂ hmp'' => by
          obtain ⟨ρ₁₁, J₁₁, ρ₂₁, J₂₁, hmp', hag₁, hag₂⟩ := hB' m ρ₁ J₁ ρ₂ J₂ hmp''
          obtain ⟨ρ₁₀, J₁₀, ρ₂₀, J₂₀, hmp, hag₁₀, hag₂₀⟩ := hB m ρ₁₁ J₁₁ ρ₂₁ J₂₁ hmp'
          exact ⟨ρ₁₀, J₁₀, ρ₂₀, J₂₀, hmp,
            hag₁.trans_le hm₁ hag₁₀, hag₂.trans_le hm₂ hag₂₀⟩),
     FixedAltsSim.lift hm₁ hm₂ hA hL hB hr⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem FixedAltsSim.filter (f : LcPat → Bool) {MP : Mem 64 → EnvPred} {n₁ n₂ : Nat} :
    ∀ {as₁ as₂}, FixedAltsSim MP n₁ n₂ as₁ as₂ →
      FixedAltsSim MP n₁ n₂ (as₁.filter fun p => f p.1) (as₂.filter fun p => f p.1)
  | [], [], _ => trivial
  | (p₁, _) :: _, (_, _) :: _, ⟨rfl, hb, hr⟩ => by
    dsimp only [List.filter]; cases f p₁
    · exact FixedAltsSim.filter f hr
    · exact ⟨rfl, hb, FixedAltsSim.filter f hr⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem FixedAltsSim.append {MP : Mem 64 → EnvPred} {n₁ n₂ : Nat} :
    ∀ {xs₁ xs₂ ys₁ ys₂},
      FixedAltsSim MP n₁ n₂ xs₁ xs₂ → FixedAltsSim MP n₁ n₂ ys₁ ys₂ →
      FixedAltsSim MP n₁ n₂ (xs₁ ++ ys₁) (xs₂ ++ ys₂)
  | [], [], _, _, _, hy => hy
  | _ :: _, _ :: _, _, _, ⟨hp, hb, hx⟩, hy => ⟨hp, hb, FixedAltsSim.append hx hy⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => False.elim h

private theorem dispatchAlts_fixedMem_sim {MP : Mem 64 → EnvPred} {n₁ n₂ : Nat}
    {tag₁ tag₂ : LArg} (w : Nat) :
    ∀ {as₁ as₂ : List (LcPat × LM LExpr)},
      (∀ m, ArgSim (MP m) n₁ n₂ tag₁ tag₂) → FixedAltsSim MP n₁ n₂ as₁ as₂ →
      FixedMemSim MP n₁ n₂ (dispatchAlts tag₁ w as₁) (dispatchAlts tag₂ w as₂)
  | [], [], _, _ => fun h => LMSim.hlt (noPanic := false) (P := fun _ _ _ _ => True) h |>.imp_right
      fun ⟨e₂, n₂', hr₂, hle₂, hwp⟩ =>
        ⟨e₂, n₂', hr₂, hle₂, fun Γ _ Q X ρ₁ J₁ ρ₂ J₂ m _ h1 =>
          hwp Γ Q X ρ₁ J₁ ρ₂ J₂ m (fun h => by cases h) trivial h1⟩
  | [(_, b₁)], [(_, b₂)], _, ⟨_, hb, _⟩ =>
    hb MP n₁ n₂ (Nat.le_refl _) (Nat.le_refl _) (fun _ h => h) (fun _ h => h)
      (fun _ ρ₁ J₁ ρ₂ J₂ h => ⟨ρ₁, J₁, ρ₂, J₂, h, VEnvAgreeBelow.refl _ _, VEnvAgreeBelow.refl _ _⟩)
  | (p₁, b₁) :: q₁ :: r₁, (_, b₂) :: q₂ :: r₂, htag, ⟨rfl, hb, hqr⟩ =>
    match p₁ with
    | .dflt =>
      hb MP n₁ n₂ (Nat.le_refl _) (Nat.le_refl _) (fun _ h => h) (fun _ h => h)
        (fun _ ρ₁ J₁ ρ₂ J₂ h =>
          ⟨ρ₁, J₁, ρ₂, J₂, h, VEnvAgreeBelow.refl _ _, VEnvAgreeBelow.refl _ _⟩)
    | .ctor ci ps => fun hrun₁ => by
      dsimp only [dispatchAlts, cmpOp, LeanLCNF.op1] at hrun₁ ⊢
      rw [lm_bind_run] at hrun₁; rcases hrun₁ with ⟨fv₁, s₁, hfv₁, hr1⟩
      rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hfv₁; rcases hfv₁ with ⟨rfl, rfl⟩
      rw [lm_bind_run] at hr1; rcases hr1 with ⟨ej₁, end₁, hej₁, hpure⟩
      rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpure; rcases hpure with ⟨rfl, rfl⟩
      rw [lm_bind_run] at hej₁; rcases hej₁ with ⟨et₁, u₁, het₁, hr2⟩
      rw [lm_bind_run] at hr2; rcases hr2 with ⟨ef₁, v₁, hef₁, hpj⟩
      rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hpj; rcases hpj with ⟨rfl, rfl⟩
      let MP₁ : Mem 64 → EnvPred := fun m => (MP m).pushVar n₁ n₂ .bool
      have hB₁ : ∀ (m : Mem 64) ρ₁ J₁ ρ₂ J₂, MP₁ m ρ₁ J₁ ρ₂ J₂ →
          ∃ ρ₁₀ J₁₀ ρ₂₀ J₂₀, MP m ρ₁₀ J₁₀ ρ₂₀ J₂₀ ∧
            VEnvAgreeBelow n₁ ρ₁ ρ₁₀ ∧ VEnvAgreeBelow n₂ ρ₂ ρ₂₀ := by
        rintro m _ J₁ _ J₂ ⟨ρ₁, ρ₂, v, hp, rfl, rfl⟩
        exact ⟨ρ₁, J₁, ρ₂, J₂, hp,
          VEnvAgreeBelow.set_ge (Nat.le_refl _) ρ₁ .bool v,
          VEnvAgreeBelow.set_ge (Nat.le_refl _) ρ₂ .bool v⟩
      obtain ⟨hu₁, et₂, u₂, het₂, hu₂, hwpt⟩ :=
        hb MP₁ (n₁ + 1) (n₂ + 1) (Nat.le_succ _) (Nat.le_succ _)
          (fun _ h => h.pushVar_old) (fun _ h => h.pushVar_old) hB₁ het₁
      obtain ⟨hv₁, ef₂, v₂, hef₂, hv₂, hwpf⟩ :=
        dispatchAlts_fixedMem_sim (MP := MP₁) (n₁ := u₁) (n₂ := u₂) w
          (fun m => ((htag m).pushVar_old).mono hu₁ hu₂ fun _ _ _ _ hp => hp)
          (hqr.lift (Nat.le_trans (Nat.le_succ _) hu₁) (Nat.le_trans (Nat.le_succ _) hu₂)
            (fun _ h => (h.pushVar_old).mono hu₁ hu₂ fun _ _ _ _ hp => hp)
            (fun _ h => (h.pushVar_old).mono hu₁ hu₂ fun _ _ _ _ hp => hp) hB₁) hef₁
      refine ⟨by omega,
        .let_ { rs := [.bool], sig := [.bits w, .bits w], code := .cmp .eq (.bits w),
                args := [tag₂, imm w ci] }
          [{ id := n₂, name := "", ty := .bool }] (.jnz (.var n₂ .bool) et₂ ef₂),
        v₂, ?_, by omega, fun Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hmp ⟨_, xs, hev, hop⟩ => ?_⟩
      · rw [lm_bind_run]; refine ⟨{ id := n₂, name := "", ty := .bool }, n₂ + 1, rfl, ?_⟩
        rw [lm_bind_run]; refine ⟨.jnz (.var n₂ .bool) et₂ ef₂, v₂, ?_, rfl⟩
        rw [lm_bind_run]; refine ⟨et₂, u₂, het₂, ?_⟩
        rw [lm_bind_run]; exact ⟨ef₂, v₂, hef₂, rfl⟩
      · refine ⟨rfl, xs, ?_, ?_⟩
        · rw [evalArgs_eq_of_argsSim hmp [.bits w, .bits w]
            (ArgsSim.two (htag m) (imm_sim ..))]; exact hev
        · refine OpCode.wp_mono _ xs (fun ⟨cval, ()⟩ ⟨bv, hevc, htb, hfb⟩ => ?_) hop
          have hcv := ArgSim.pushVar_new (MP m) n₁ n₂ .bool
          have hmp₁ : MP₁ m (ρ₁.set n₁ .bool cval) J₁ (ρ₂.set n₂ .bool cval) J₂ :=
            ⟨ρ₁, ρ₂, cval, hmp, rfl, rfl⟩
          dsimp only [VEnv.bind, vArg] at hevc ⊢
          exact ⟨bv, by rw [hcv.2.2.2 _ J₁ _ J₂ hmp₁ .bool]; exact hevc,
            fun hbt => hwpt Γ Q X _ J₁ _ J₂ m hmp₁ (htb hbt),
            fun hbf => hwpf Γ Q X _ J₁ _ J₂ m hmp₁ (hfb hbf)⟩
  | [], _ :: _, _, h | _ :: _, [], _, h
  | [_], _ :: _ :: _, _, ⟨_, _, h⟩ | _ :: _ :: _, [_], _, ⟨_, _, h⟩ => False.elim h

private theorem fixedMem_push_op1 {MP : Mem 64 → EnvPred} {n₁ n₂ : Nat} (t : Ty) {sig : List Ty}
    (code : OpCode sig [t]) {as₁ as₂ : List LArg} (has : ∀ m, ArgsSim (MP m) n₁ n₂ as₁ as₂)
    {k₁ k₂ : LArg → LM LExpr}
    (hk : FixedMemSim (fun m => (MP m).pushVar n₁ n₂ t) (n₁ + 1) (n₂ + 1)
      (k₁ (.var n₁ t)) (k₂ (.var n₂ t))) :
    FixedMemSim MP n₁ n₂ (LeanLCNF.op1 t code as₁ k₁) (LeanLCNF.op1 t code as₂ k₂) := by
  intro n₁' e₁ h; dsimp only [LeanLCNF.op1] at h ⊢
  rw [lm_bind_run] at h; rcases h with ⟨v₁, s₁, hv₁, hr1⟩
  rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hv₁; rcases hv₁ with ⟨rfl, rfl⟩
  rw [lm_bind_run] at hr1; rcases hr1 with ⟨ek₁, end₁, hek₁, hp⟩
  rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
  obtain ⟨hm₁, ek₂, end₂, hek₂, hm₂, hwpk⟩ := hk hek₁
  refine ⟨by omega, .let_ { rs := [t], sig, code, args := as₂ }
    [{ id := n₂, name := "", ty := t }] ek₂, end₂, ?_, by omega, ?_⟩
  · rw [lm_bind_run]; refine ⟨_, n₂ + 1, rfl, ?_⟩; rw [lm_bind_run]; exact ⟨ek₂, end₂, hek₂, rfl⟩
  · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hmp ⟨_, xs, hev, hop⟩
    refine ⟨rfl, xs, by rw [evalArgs_eq_of_argsSim hmp sig (has m)]; exact hev, ?_⟩
    refine OpCode.wp_mono code xs (fun ⟨val, ()⟩ hr => ?_) hop
    exact hwpk Γ Q X (ρ₁.set n₁ t val) J₁ (ρ₂.set n₂ t val) J₂ m ⟨ρ₁, ρ₂, val, hmp, rfl, rfl⟩ hr

private theorem fixedMem_push_loadAt {MP : Mem 64 → EnvPred} {n₁ n₂ : Nat} (t : Ty)
    {x₁ x₂ : LArg} (off : Nat) (hx : ∀ m, ArgSim (MP m) n₁ n₂ x₁ x₂) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ (MP' : Mem 64 → EnvPred) (m₁ m₂ : Nat) (r₁ r₂ : LArg), n₁ ≤ m₁ → n₂ ≤ m₂ →
      (∀ {a b} (m : Mem 64), ArgSim (MP m) n₁ n₂ a b → ArgSim (MP' m) m₁ m₂ a b) →
      (∀ {ts a b} (m : Mem 64), LblSim (MP m) n₁ n₂ ts a b → LblSim (MP' m) m₁ m₂ ts a b) →
      (∀ (m : Mem 64) ρ₁ J₁ ρ₂ J₂, MP' m ρ₁ J₁ ρ₂ J₂ →
        ∃ ρ₁₀ J₁₀ ρ₂₀ J₂₀, MP m ρ₁₀ J₁₀ ρ₂₀ J₂₀ ∧
          VEnvAgreeBelow n₁ ρ₁ ρ₁₀ ∧ VEnvAgreeBelow n₂ ρ₂ ρ₂₀) →
      (∀ m, ArgSim (MP' m) m₁ m₂ r₁ r₂) →
      FixedMemSim MP' m₁ m₂ (k₁ r₁) (k₂ r₂)) :
    FixedMemSim MP n₁ n₂ (loadAt t x₁ off k₁) (loadAt t x₂ off k₂) := by
  have hLoad : ∀ (MP₀ : Mem 64 → EnvPred) (s₁ s₂ : Nat) (a₁ a₂ : LArg), n₁ ≤ s₁ → n₂ ≤ s₂ →
      (∀ {a b} (m : Mem 64), ArgSim (MP m) n₁ n₂ a b → ArgSim (MP₀ m) s₁ s₂ a b) →
      (∀ {ts a b} (m : Mem 64), LblSim (MP m) n₁ n₂ ts a b → LblSim (MP₀ m) s₁ s₂ ts a b) →
      (∀ (m : Mem 64) ρ₁ J₁ ρ₂ J₂, MP₀ m ρ₁ J₁ ρ₂ J₂ →
        ∃ ρ₁₀ J₁₀ ρ₂₀ J₂₀, MP m ρ₁₀ J₁₀ ρ₂₀ J₂₀ ∧
          VEnvAgreeBelow n₁ ρ₁ ρ₁₀ ∧ VEnvAgreeBelow n₂ ρ₂ ρ₂₀) →
      (∀ m, ArgSim (MP₀ m) s₁ s₂ a₁ a₂) →
      FixedMemSim MP₀ s₁ s₂
        (do let v ← freshVar t; pure (.load t a₁ v (← k₁ (vArg v))))
        (do let v ← freshVar t; pure (.load t a₂ v (← k₂ (vArg v)))) := by
    intro MP₀ s₁ s₂ a₁ a₂ hs₁ hs₂ hA₀ hL₀ hB₀ ha n₁' e₁ h
    rw [lm_bind_run] at h; rcases h with ⟨v₁, u₁, hv₁, hr1⟩
    rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hv₁; rcases hv₁ with ⟨rfl, rfl⟩
    rw [lm_bind_run] at hr1; rcases hr1 with ⟨ek₁, end₁, hek₁, hp⟩
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
    obtain ⟨hm₁, ek₂, end₂, hek₂, hm₂, hwpk⟩ :=
      hk (fun m => (MP₀ m).pushVar s₁ s₂ t) (s₁ + 1) (s₂ + 1) (.var s₁ t) (.var s₂ t)
        (by omega) (by omega)
        (fun m h => (hA₀ m h).pushVar_old) (fun m h => (hL₀ m h).pushVar_old)
        (fun m _ J₁ _ J₂ ⟨ρ₁, ρ₂, v, hmp₀, h1, h2⟩ => by
          subst h1 h2
          obtain ⟨ρ₁₀, J₁₀, ρ₂₀, J₂₀, hmp, hag₁, hag₂⟩ := hB₀ m ρ₁ J₁ ρ₂ J₂ hmp₀
          exact ⟨ρ₁₀, J₁₀, ρ₂₀, J₂₀, hmp,
            (VEnvAgreeBelow.set_ge hs₁ ρ₁ t v).trans_le (Nat.le_refl _) hag₁,
            (VEnvAgreeBelow.set_ge hs₂ ρ₂ t v).trans_le (Nat.le_refl _) hag₂⟩)
        (fun m => ArgSim.pushVar_new (MP₀ m) s₁ s₂ t) hek₁
    refine ⟨by omega, .load t a₂ { id := s₂, name := "", ty := t } ek₂, end₂, ?_, by omega, ?_⟩
    · rw [lm_bind_run]; refine ⟨_, s₂ + 1, rfl, ?_⟩; rw [lm_bind_run]; exact ⟨ek₂, end₂, hek₂, rfl⟩
    · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hmp ⟨_, ptr, hev, val, hld, hwpb⟩
      exact ⟨rfl, ptr, by rw [(ha m).2.2.2 ρ₁ J₁ ρ₂ J₂ hmp i64]; exact hev, val, hld,
        hwpk Γ Q X (ρ₁.set s₁ t val) J₁ (ρ₂.set s₂ t val) J₂ m ⟨ρ₁, ρ₂, val, hmp, rfl, rfl⟩ hwpb⟩
  intro n₁' e₁; dsimp only [loadAt, addrOf]
  by_cases h0 : (off == 0) = true
  · simp only [h0, ↓reduceIte]
    exact hLoad MP n₁ n₂ x₁ x₂ (Nat.le_refl _) (Nat.le_refl _)
      (fun _ h => h) (fun _ h => h)
      (fun _ ρ₁ J₁ ρ₂ J₂ h => ⟨ρ₁, J₁, ρ₂, J₂, h, VEnvAgreeBelow.refl _ _, VEnvAgreeBelow.refl _ _⟩)
      hx
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]; unfold add64
    exact fixedMem_push_op1 i64 (.add i64) (fun m => ArgsSim.two (hx m) (imm64_sim ..))
      (hLoad (fun m => (MP m).pushVar n₁ n₂ i64) (n₁ + 1) (n₂ + 1) (.var n₁ i64) (.var n₂ i64)
        (Nat.le_succ _) (Nat.le_succ _)
        (fun _ h => h.pushVar_old) (fun _ h => h.pushVar_old)
        (fun _ _ J₁ _ J₂ ⟨ρ₁, ρ₂, v, hp, h1, h2⟩ => by
          subst h1 h2
          exact ⟨ρ₁, J₁, ρ₂, J₂, hp,
            VEnvAgreeBelow.set_ge (Nat.le_refl _) ρ₁ i64 v,
            VEnvAgreeBelow.set_ge (Nat.le_refl _) ρ₂ i64 v⟩)
        (fun m => ArgSim.pushVar_new (MP m) n₁ n₂ i64))

private theorem lowerCases_fixedMem_sim {MP : Mem 64 → EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx}
    (y : Nat) {alts₁ alts₂ : List (LcPat × LM LExpr)}
    (hvar : ∀ m, ReaderSim n₁ n₂
      (fun p₁ p₂ => p₁.2 = p₂.2 ∧ ArgSim (MP m) n₁ n₂ p₁.1 p₂.1) (c₁.var y) (c₂.var y))
    (halts : FixedAltsSim MP n₁ n₂ alts₁ alts₂) :
    FixedMemSim MP n₁ n₂ (lowerCases c₁ y alts₁) (lowerCases c₂ y alts₂) := by
  intro n₁' e₁ hrun₁
  rw [lowerCases_eq] at hrun₁; rw [lowerCases_eq]
  rw [lm_bind_run] at hrun₁; rcases hrun₁ with ⟨⟨xa₁, yt₁⟩, m₁, hvy₁, hbody₁⟩
  have m_wit : Mem 64 := ∅
  obtain ⟨hm₁_eq, ⟨xa₂, yt₂⟩, hvy₂, hteq, _⟩ := hvar m_wit hvy₁
  cases hm₁_eq; dsimp only at hteq; subst hteq
  have hx : ∀ m, ArgSim (MP m) n₁ n₂ xa₁ xa₂ := fun m => by
    obtain ⟨_, ⟨xa₂', _⟩, hvy₂', _, hxm⟩ := hvar m hvy₁
    rw [hvy₂] at hvy₂'; injection hvy₂' with hp; rcases Prod.mk.inj hp with ⟨hxe, _⟩
    rcases Prod.mk.inj hxe with ⟨rfl, _⟩; exact hxm
  have hsort : FixedAltsSim MP n₁ n₂
      ((alts₁.filter fun p => isCtorPat p.1) ++ (alts₁.filter fun p => !isCtorPat p.1))
      ((alts₂.filter fun p => isCtorPat p.1) ++ (alts₂.filter fun p => !isCtorPat p.1)) :=
    FixedAltsSim.append (halts.filter isCtorPat) (halts.filter fun p => !isCtorPat p)
  have hBody : FixedMemSim MP n₁ n₂
      (lowerCasesBody xa₁ yt₁
        ((alts₁.filter fun p => isCtorPat p.1) ++ (alts₁.filter fun p => !isCtorPat p.1)))
      (lowerCasesBody xa₂ yt₁
        ((alts₂.filter fun p => isCtorPat p.1) ++ (alts₂.filter fun p => !isCtorPat p.1))) := by
    intro end₁ eb₁ hrb₁
    rcases h1 : (alts₁.filter fun p => isCtorPat p.1) ++ (alts₁.filter fun p => !isCtorPat p.1) with
      _ | ⟨⟨p₁, a₁⟩, _ | ⟨b₁, r₁⟩⟩ <;>
    rcases h2 : (alts₂.filter fun p => isCtorPat p.1) ++ (alts₂.filter fun p => !isCtorPat p.1) with
      _ | ⟨⟨p₂, a₂⟩, _ | ⟨b₂, r₂⟩⟩ <;>
    rw [h1, h2] at hsort <;> rw [h1] at hrb₁ <;> dsimp only [lowerCasesBody] at hrb₁ ⊢
    · exact dispatchAlts_fixedMem_sim (as₁ := []) (as₂ := []) 64 hx trivial hrb₁
    · exact False.elim hsort
    · exact False.elim hsort
    · exact False.elim hsort
    · exact hsort.2.1 MP n₁ n₂ (Nat.le_refl _) (Nat.le_refl _) (fun _ h => h) (fun _ h => h)
        (fun _ ρ₁ J₁ ρ₂ J₂ h =>
          ⟨ρ₁, J₁, ρ₂, J₂, h, VEnvAgreeBelow.refl _ _, VEnvAgreeBelow.refl _ _⟩) hrb₁
    · exact False.elim hsort.2.2
    · exact False.elim hsort
    · exact False.elim hsort.2.2
    · revert end₁ eb₁ hrb₁
      let s₁ := (p₁, a₁) :: b₁ :: r₁; let s₂ := (p₂, a₂) :: b₂ :: r₂
      change FixedMemSim MP n₁ n₂
        (if yt₁.isScalar then dispatchAlts xa₁ yt₁.width s₁
         else if yt₁ == .object then loadAt i8 xa₁ 7 fun t => dispatchAlts t 8 s₁
         else if yt₁ == .tagged then lshr64 xa₁ (imm64 1) fun t => dispatchAlts t 64 s₁
         else isScalarObj xa₁ fun s =>
           withJoin1 i64 (fun t => dispatchAlts t 64 s₁) fun j => do
             let ptr ← loadAt i8 xa₁ 7 fun t8 => convW 8 64 t8 fun t => pure (j t)
             let sc ← lshr64 xa₁ (imm64 1) fun t => pure (j t)
             pure (.jnz s sc ptr))
        (if yt₁.isScalar then dispatchAlts xa₂ yt₁.width s₂
         else if yt₁ == .object then loadAt i8 xa₂ 7 fun t => dispatchAlts t 8 s₂
         else if yt₁ == .tagged then lshr64 xa₂ (imm64 1) fun t => dispatchAlts t 64 s₂
         else isScalarObj xa₂ fun s =>
           withJoin1 i64 (fun t => dispatchAlts t 64 s₂) fun j => do
             let ptr ← loadAt i8 xa₂ 7 fun t8 => convW 8 64 t8 fun t => pure (j t)
             let sc ← lshr64 xa₂ (imm64 1) fun t => pure (j t)
             pure (.jnz s sc ptr))
      by_cases hs : yt₁.isScalar = true
      · simp only [hs, ↓reduceIte]; exact dispatchAlts_fixedMem_sim yt₁.width hx hsort
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        by_cases ho : (yt₁ == .object) = true
        · simp only [ho, ↓reduceIte]
          exact fixedMem_push_loadAt i8 7 hx fun MP' m₁ m₂ t₁ t₂ hm₁ hm₂ hA hL hB ht =>
            dispatchAlts_fixedMem_sim 8 ht (hsort.lift hm₁ hm₂ hA hL hB)
        · simp only [ho, Bool.false_eq_true, ↓reduceIte]
          by_cases htg : (yt₁ == .tagged) = true
          · simp only [htg, ↓reduceIte]; unfold lshr64
            exact fixedMem_push_op1 i64 (.lshr i64) (fun m => ArgsSim.two (hx m) (imm64_sim ..))
              (dispatchAlts_fixedMem_sim 64 (fun m => ArgSim.pushVar_new (MP m) n₁ n₂ i64)
                (hsort.lift (Nat.le_succ _) (Nat.le_succ _)
                  (fun _ h => h.pushVar_old) (fun _ h => h.pushVar_old)
                  (fun _ _ J₁ _ J₂ ⟨ρ₁, ρ₂, v, hp, h1, h2⟩ => by
                    subst h1 h2
                    exact ⟨ρ₁, J₁, ρ₂, J₂, hp,
                      VEnvAgreeBelow.set_ge (Nat.le_refl _) ρ₁ i64 v,
                      VEnvAgreeBelow.set_ge (Nat.le_refl _) ρ₂ i64 v⟩)))
          · simp only [htg, Bool.false_eq_true, ↓reduceIte]
            dsimp only [isScalarObj, withJoin1, withJoin]; unfold and64
            refine fixedMem_push_op1 i64 (.and i64) (fun m => ArgsSim.two (hx m) (imm64_sim ..)) ?_
            unfold cmpOp
            refine fixedMem_push_op1 .bool _
              (fun m => ArgsSim.two (ArgSim.pushVar_new (MP m) n₁ n₂ i64) (imm64_sim ..)) ?_
            intro end₁ eOut₁ hrun
            rw [lm_bind_run] at hrun; rcases hrun with ⟨lbl₁, _, hlbl, hg1⟩
            rw [fresh_run, Except.ok.injEq, Prod.mk.injEq] at hlbl; rcases hlbl with ⟨rfl, rfl⟩
            rw [lm_bind_run] at hg1; rcases hg1 with ⟨pvs₁, _, hpvs, hg2⟩
            rw [mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hpvs
            rcases hpvs with ⟨rfl, rfl⟩
            rw [lm_bind_run] at hg2; rcases hg2 with ⟨blk₁, q₁, hblk₁, hg3⟩
            rw [lm_bind_run] at hg3; rcases hg3 with ⟨body₁, end₁', hbody₁, hgp⟩
            rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hgp; rcases hgp with ⟨rfl, rfl⟩
            dsimp only [mkFreshVars, List.map, vArg, List.length] at hblk₁
            let MP₂ : Mem 64 → EnvPred := fun m =>
              ((MP m).pushVar n₁ n₂ i64).pushVar (n₁ + 1) (n₂ + 1) .bool
            let MPL : Mem 64 → EnvPred := fun m ρ₁ J₁' ρ₂ J₂' =>
              ∃ (J₁ J₂ : JEnv) (K₂ : Cont [i64]),
                MP₂ m ρ₁ J₁ ρ₂ J₂ ∧
                J₁' = J₁.set (n₁ + 2) [i64] (fun xs m' => m' = m → K₂ xs m') ∧
                J₂' = J₂.set (n₂ + 2) [i64] K₂
            let MPB : Mem 64 → EnvPred := fun m => (MPL m).pushVar (n₁ + 3) (n₂ + 3) i64
            have hAL : ∀ {a b} (m : Mem 64), ArgSim (MP m) n₁ n₂ a b →
                ArgSim (MPL m) (n₁ + 3) (n₂ + 3) a b := fun m ha => by
              have ha2 := ha.pushVar_old (t := i64) |>.pushVar_old (t := .bool)
              exact ⟨argIdsBelow_mono (Nat.le_succ _) ha2.1,
                argIdsBelow_mono (Nat.le_succ _) ha2.2.1, ha2.2.2.1,
                fun ρ₁ _ ρ₂ _ ⟨J₁, J₂, _, hp, _, _⟩ => ha2.2.2.2 ρ₁ J₁ ρ₂ J₂ hp⟩
            have hLL : ∀ {ts a b} (m : Mem 64), LblSim (MP m) n₁ n₂ ts a b →
                LblSim (MPL m) (n₁ + 3) (n₂ + 3) ts a b := fun m hl => by
              have hl2 := hl.pushVar_old (t := i64) |>.pushVar_old (t := .bool)
              refine ⟨Nat.lt_succ_of_lt hl2.1, Nat.lt_succ_of_lt hl2.2.1, ?_⟩
              rintro ρ₁ _ ρ₂ _ ⟨J₁, J₂, _, hp, rfl, rfl⟩ k₁ hget
              rw [jenv_get_set_ne J₁ (Nat.ne_of_lt hl2.1)] at hget
              rw [jenv_get_set_ne J₂ (Nat.ne_of_lt hl2.2.1)]
              exact hl2.2.2 ρ₁ J₁ ρ₂ J₂ hp k₁ hget
            obtain ⟨hq₁, blk₂, q₂, hblk₂, hq₂, hwpBlk⟩ :=
              dispatchAlts_fixedMem_sim (MP := MPB) (n₁ := n₁ + 2 + 1 + 1)
                (n₂ := n₂ + 2 + 1 + 1) 64
                (fun m => ArgSim.pushVar_new (MPL m) (n₁ + 3) (n₂ + 3) i64)
                (hsort.lift (by omega) (by omega)
                  (fun m h => (hAL m h).pushVar_old) (fun m h => (hLL m h).pushVar_old)
                  (fun _ _ _ _ _ ⟨ρ₁_2, ρ₂_2, tv,
                    ⟨J₁, J₂, _, ⟨ρ₁_1, ρ₂_1, bv, ⟨ρ₁₀, ρ₂₀, av, hmp₀, ha1, ha2⟩, hb1, hb2⟩,
                      _, _⟩, ht1, ht2⟩ => by
                    rw [ht1, ht2, hb1, hb2, ha1, ha2]
                    exact ⟨ρ₁₀, J₁, ρ₂₀, J₂, hmp₀,
                      ((VEnvAgreeBelow.set_ge (n := n₁) (by omega) _ i64 tv).trans_le
                        (Nat.le_refl _)
                        (VEnvAgreeBelow.set_ge (n := n₁) (by omega) _ .bool bv)).trans_le
                        (Nat.le_refl _)
                        (VEnvAgreeBelow.set_ge (Nat.le_refl _) ρ₁₀ i64 av),
                      ((VEnvAgreeBelow.set_ge (n := n₂) (by omega) _ i64 tv).trans_le
                        (Nat.le_refl _)
                        (VEnvAgreeBelow.set_ge (n := n₂) (by omega) _ .bool bv)).trans_le
                        (Nat.le_refl _)
                        (VEnvAgreeBelow.set_ge (Nat.le_refl _) ρ₂₀ i64 av)⟩)) hblk₁
            have hle₁_q : n₁ + 3 ≤ q₁ := by omega
            have hle₂_q : n₂ + 3 ≤ q₂ := by omega
            rw [lm_bind_run] at hbody₁; rcases hbody₁ with ⟨ptr₁, u₁, hptr₁, hb2⟩
            rw [lm_bind_run] at hb2; rcases hb2 with ⟨sc₁, v₁, hsc₁, hbp⟩
            rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hbp; rcases hbp with ⟨rfl, rfl⟩
            have hxa_q : ∀ m, ArgSim (MPL m) q₁ q₂ xa₁ xa₂ := fun m =>
              (hAL m (hx m)).mono hle₁_q hle₂_q fun _ _ _ _ hp => hp
            have hJump : ∀ (MP' : Mem 64 → EnvPred) (w₁ w₂ : Nat) (t₁ t₂ : LArg),
                (∀ m ρ₁ J₁' ρ₂ J₂', MP' m ρ₁ J₁' ρ₂ J₂' →
                  ∃ (J₁ J₂ : JEnv) (K₂ : Cont [i64]),
                    J₁' = J₁.set (n₁ + 2) [i64] (fun xs m' => m' = m → K₂ xs m') ∧
                    J₂' = J₂.set (n₂ + 2) [i64] K₂) →
                (∀ m, ArgSim (MP' m) w₁ w₂ t₁ t₂) →
                FixedMemSim MP' w₁ w₂
                  (pure (.jump (n₁ + 2) [i64] [t₁]))
                  (pure (.jump (n₂ + 2) [i64] [t₂])) := by
              intro MP' w₁ w₂ t₁ t₂ hJ ht z₁ ez₁ hz
              rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hz; rcases hz with ⟨rfl, rfl⟩
              refine ⟨Nat.le_refl _, .jump (n₂ + 2) [i64] [t₂], w₂, rfl, Nat.le_refl _, ?_⟩
              intro Γ _ Q X ρ₁ J₁' ρ₂ J₂' m hmp' ⟨k₁, xs, hget₁, hev₁, hk₁⟩
              obtain ⟨J₁, J₂, K₂, hJ₁, hJ₂⟩ := hJ m ρ₁ J₁' ρ₂ J₂' hmp'
              subst hJ₁ hJ₂
              rw [jenv_get_set_self] at hget₁; injection hget₁ with hkeq; subst hkeq
              exact ⟨K₂, xs, jenv_get_set_self J₂ (n₂ + 2) [i64] K₂,
                by rw [evalArgs_eq_of_argsSim hmp' [i64] (ArgsSim.one (ht m))]; exact hev₁,
                hk₁ rfl⟩
            have hPtrSim : FixedMemSim MPL q₁ q₂
                (loadAt i8 xa₁ 7 fun t8 => convW 8 64 t8 fun t => pure (.jump (n₁ + 2) [i64] [t]))
                (loadAt i8 xa₂ 7 fun t8 =>
                  convW 8 64 t8 fun t => pure (.jump (n₂ + 2) [i64] [t])) := by
              change FixedMemSim MPL q₁ q₂
                (LeanLCNF.op1 i64 (.add i64) [xa₁, imm64 7] fun a => do
                  let v ← freshVar i8
                  pure (.load i8 a v (← LeanLCNF.op1 i64 (.zext 8 64) [vArg v] fun t =>
                    pure (.jump (n₁ + 2) [i64] [t]))))
                (LeanLCNF.op1 i64 (.add i64) [xa₂, imm64 7] fun a => do
                  let v ← freshVar i8
                  pure (.load i8 a v (← LeanLCNF.op1 i64 (.zext 8 64) [vArg v] fun t =>
                    pure (.jump (n₂ + 2) [i64] [t]))))
              refine fixedMem_push_op1 i64 (.add i64)
                (fun m => ArgsSim.two (hxa_q m) (imm64_sim ..)) ?_
              intro z₁ ez₁ hz
              rw [lm_bind_run] at hz; rcases hz with ⟨lv₁, _, hlv₁, hz1⟩
              rw [freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hlv₁; rcases hlv₁ with ⟨rfl, rfl⟩
              rw [lm_bind_run] at hz1; rcases hz1 with ⟨ek₁, endz₁, hek₁, hzp⟩
              rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hzp; rcases hzp with ⟨rfl, rfl⟩
              let MP_p1 : Mem 64 → EnvPred := fun m => (MPL m).pushVar q₁ q₂ i64
              let MP_p2 : Mem 64 → EnvPred := fun m => (MP_p1 m).pushVar (q₁ + 1) (q₂ + 1) i8
              have hZext : FixedMemSim MP_p2 (q₁ + 2) (q₂ + 2)
                  (LeanLCNF.op1 i64 (.zext 8 64) [.var (q₁ + 1) i8] fun t =>
                    pure (.jump (n₁ + 2) [i64] [t]))
                  (LeanLCNF.op1 i64 (.zext 8 64) [.var (q₂ + 1) i8] fun t =>
                    pure (.jump (n₂ + 2) [i64] [t])) :=
                fixedMem_push_op1 i64 (.zext 8 64)
                  (fun m => ArgsSim.one (ArgSim.pushVar_new (MP_p1 m) (q₁ + 1) (q₂ + 1) i8))
                  (hJump _ (q₁ + 3) (q₂ + 3) (.var (q₁ + 2) i64) (.var (q₂ + 2) i64)
                    (fun _ _ _ _ _ ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨J₁, J₂, K₂, _, h1, h2⟩,
                      _, _⟩, _, _⟩, _, _⟩ => ⟨J₁, J₂, K₂, h1, h2⟩)
                    (fun m => ArgSim.pushVar_new (MP_p2 m) (q₁ + 2) (q₂ + 2) i64))
              obtain ⟨hze₁, ek₂, endz₂, hek₂, hze₂, hwp_ze⟩ := hZext hek₁
              refine ⟨by omega, .load i8 (.var q₂ i64) { id := q₂ + 1, name := "", ty := i8 } ek₂,
                endz₂, ?_, by omega, ?_⟩
              · rw [lm_bind_run]; refine ⟨_, q₂ + 2, rfl, ?_⟩
                rw [lm_bind_run]; exact ⟨ek₂, endz₂, hek₂, rfl⟩
              · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hmp₁ ⟨_, ptr, hev, val, hld, hwpb⟩
                have ha_new := ArgSim.pushVar_new (MPL m) q₁ q₂ i64
                exact ⟨rfl, ptr, by rw [ha_new.2.2.2 ρ₁ J₁ ρ₂ J₂ hmp₁ i64]; exact hev, val, hld,
                  hwp_ze Γ Q X (ρ₁.set (q₁ + 1) i8 val) J₁ (ρ₂.set (q₂ + 1) i8 val) J₂ m
                    ⟨ρ₁, ρ₂, val, hmp₁, rfl, rfl⟩ hwpb⟩
            obtain ⟨hu₁, ptr₂, u₂, hptr₂, hu₂, hwp_ptr⟩ := hPtrSim hptr₁
            have hScSim : FixedMemSim MPL u₁ u₂
                (lshr64 xa₁ (imm64 1) fun t => pure (.jump (n₁ + 2) [i64] [t]))
                (lshr64 xa₂ (imm64 1) fun t => pure (.jump (n₂ + 2) [i64] [t])) :=
              fixedMem_push_op1 i64 (.lshr i64)
                (fun m => ArgsSim.two ((hxa_q m).mono hu₁ hu₂ fun _ _ _ _ hp => hp) (imm64_sim ..))
                (hJump _ (u₁ + 1) (u₂ + 1) (.var u₁ i64) (.var u₂ i64)
                  (fun _ _ _ _ _ ⟨_, _, _, ⟨J₁, J₂, K₂, _, h1, h2⟩, _, _⟩ => ⟨J₁, J₂, K₂, h1, h2⟩)
                  (fun m => ArgSim.pushVar_new (MPL m) u₁ u₂ i64))
            obtain ⟨hv₁, sc₂, v₂, hsc₂, hv₂, hwp_sc⟩ := hScSim hsc₁
            refine ⟨by omega,
              .group [(n₂ + 2, [{ id := n₂ + 3, name := "", ty := i64 }], blk₂)]
                (.jnz (.var (n₂ + 1) .bool) sc₂ ptr₂),
              v₂, ?_, by omega, ?_⟩
            · rw [lm_bind_run]; refine ⟨n₂ + 2, n₂ + 3, rfl, ?_⟩
              rw [lm_bind_run]; refine ⟨[{ id := n₂ + 3, name := "", ty := i64 }], n₂ + 4, rfl, ?_⟩
              rw [lm_bind_run]; refine ⟨blk₂, q₂, hblk₂, ?_⟩
              rw [lm_bind_run]; refine ⟨_, v₂, ?_, rfl⟩
              rw [lm_bind_run]; refine ⟨ptr₂, u₂, hptr₂, ?_⟩
              rw [lm_bind_run]; exact ⟨sc₂, v₂, hsc₂, rfl⟩
            · intro Γ _ Q X ρ₁ J₁ ρ₂ J₂ m hmp₂ hwpG
              dsimp only [LExpr.wp, LExpr.closed, lBlockSig, lBlockIds, List.map, JEnv.bind,
                mkFreshVars, VEnv.bind] at hwpG ⊢
              intro ⟨K₂, ()⟩ ⟨hcl₂, _⟩
              let K₁ : Cont [i64] := fun xs m' => m' = m → K₂ xs m'
              have hcl₁ : ∀ (xs : Tup Val [i64]) (m' : Mem 64),
                  LExpr.wp Γ Q X blk₁ (ρ₁.set (n₁ + 3) i64 xs.1) (J₁.set (n₁ + 2) [i64] K₁) m' →
                  K₁ xs m' := by
                rintro ⟨tv, ⟨⟩⟩ m' hwb₁ hmeq; cases hmeq
                exact hcl₂ (tv, ()) m (hwpBlk Γ Q X (ρ₁.set (n₁ + 3) i64 tv)
                  (J₁.set (n₁ + 2) [i64] K₁) (ρ₂.set (n₂ + 3) i64 tv) (J₂.set (n₂ + 2) [i64] K₂) m
                  ⟨ρ₁, ρ₂, tv, ⟨J₁, J₂, K₂, hmp₂, rfl, rfl⟩, rfl, rfl⟩ hwb₁)
              rcases hwpG (K₁, ()) ⟨hcl₁, trivial⟩ with ⟨bv, hev_sc, htb, hfb⟩
              have hmpl : MPL m ρ₁ (J₁.set (n₁ + 2) [i64] K₁) ρ₂ (J₂.set (n₂ + 2) [i64] K₂) :=
                ⟨J₁, J₂, K₂, hmp₂, rfl, rfl⟩
              have hb0 := ArgSim.pushVar_new ((MP m).pushVar n₁ n₂ i64) (n₁ + 1) (n₂ + 1) .bool
              exact ⟨bv, by rw [hb0.2.2.2 ρ₁ J₁ ρ₂ J₂ hmp₂ .bool]; exact hev_sc,
                fun hbt => hwp_sc Γ Q X ρ₁ _ ρ₂ _ m hmpl (htb hbt),
                fun hbf => hwp_ptr Γ Q X ρ₁ _ ρ₂ _ m hmpl (hfb hbf)⟩
  obtain ⟨hb₁, eb₂, end₂, hrb₂, hb₂, hwpb⟩ := hBody hbody₁
  refine ⟨hb₁, eb₂, end₂, ?_, hb₂, hwpb⟩
  rw [lm_bind_run]; exact ⟨(xa₂, yt₁), n₂, hvy₂, hrb₂⟩

private theorem insertPureIntoAlts_hasSelfTail (fn : String) (ar x : Nat) (ty : LcTy)
    {v : LcVal} (hpure : isSinkablePure v = true) :
    ∀ (alts : List (LcPat × LcCode)),
      altsHaveSelfTail fn ar (insertPureIntoAlts (.let_ x ty v ·) x alts) =
        altsHaveSelfTail fn ar alts
  | [] => rfl
  | (_, b) :: rest => by
    dsimp only [insertPureIntoAlts]; unfold altsHaveSelfTail
    rw [insertPureIntoAlts_hasSelfTail fn ar x ty hpure rest]
    cases codeUsesVar x b <;> simp [pure_let_hasSelfTail_eq fn ar x ty hpure b]

theorem CodeSim.sink_into_cases (env : LEnv) (x : Nat) (ty : LcTy) {v : LcVal}
    (y : Nat) (alts : List (LcPat × LcCode))
    (hpure : isSinkablePure v = true) (hxy : (x == y) = false) :
    CodeSim env (.let_ x ty v (.cases y alts))
      (.cases y (insertPureIntoAlts (.let_ x ty v ·) x alts)) := by
  refine ⟨fun fn ar => by
      rw [pure_let_hasSelfTail_eq fn ar x ty hpure]
      unfold hasSelfTail; exact insertPureIntoAlts_hasSelfTail fn ar x ty hpure alts,
    fun {d P n₁ n₂ c₁ c₂} hc hdrop n₁' e₁ hrun₁ => ?_⟩
  have hdrop_alts : d = true → altsHaveSelfTail c₂.fn c₂.params.length alts = false := fun hd => by
    have h := hdrop hd; unfold hasSelfTail at h
    rw [insertPureIntoAlts_hasSelfTail _ _ x ty hpure alts] at h; exact h
  rw [pure_let_lowerCode_eq env c₁ x ty hpure, lowerVal_eq_pbToLM env c₁ ty hpure] at hrun₁
  have hl_cases : ∀ cc a, lowerCode env cc (.cases y a) = lowerCases cc y (lowerAlts env cc a) := by
    intro _ _; unfold lowerCode; rfl
  change (match mkPureVal c₁ ty v n₁ with
    | .error e => Except.error e
    | .ok tr =>
      match (lowerCode env (c₁.bind x tr.res ty) (.cases y alts)).run tr.next with
      | .error e => Except.error e
      | .ok (ek, n') => Except.ok (PureStep.wrap tr.steps ek, n')) = .ok (e₁, n₁') at hrun₁
  cases htr₁ : mkPureVal c₁ ty v n₁ with
  | error _ => rw [htr₁] at hrun₁; cases hrun₁
  | ok tr₁ =>
    rw [htr₁] at hrun₁; dsimp only at hrun₁; rw [hl_cases] at hrun₁
    cases hec₁ : (lowerCases (c₁.bind x tr₁.res ty) y
        (lowerAlts env (c₁.bind x tr₁.res ty) alts)).run tr₁.next with
    | error _ => rw [hec₁] at hrun₁; cases hrun₁
    | ok pc₁ =>
      rcases pc₁ with ⟨ecases₁, end₁⟩
      rw [hec₁, Except.ok.injEq, Prod.mk.injEq] at hrun₁; rcases hrun₁ with ⟨rfl, rfl⟩
      rw [hl_cases]
      obtain ⟨hle_tr₁, hres_tr₁, hrun_tr₂, hwp_tr₁⟩ := mkPureVal_sim ty hpure hc htr₁
      let MP (m : Mem 64) : EnvPred := fun ρ₁' J₁ ρ₂ J₂ =>
        (∃ ρ₁₀, P ρ₁₀ J₁ ρ₂ J₂ ∧ VEnvAgreeBelow n₁ ρ₁' ρ₁₀) ∧
        ∀ (q₂ : Nat), n₂ ≤ q₂ → ∀ {tr₂ : PureTrace}, mkPureVal c₂ ty v q₂ = .ok tr₂ →
          ∀ {ek₂ : LExpr} (Γ₂ : Env) {rs₂ : List Ty} (Q₂ : Post rs₂) (X₂ : XPost)
            (ρ₂_l : VEnv) (J₂_l : JEnv),
            VEnvAgreeBelow n₂ ρ₂_l ρ₂ →
            ∃ ρ₂' : VEnv,
              VEnvAgreeBelow q₂ ρ₂' ρ₂_l ∧
              (∀ τ : Ty, LArg.eval ρ₂' τ tr₂.res = LArg.eval ρ₁' τ tr₁.res) ∧
              (LExpr.wp Γ₂ Q₂ X₂ ek₂ ρ₂' J₂_l m →
                LExpr.wp Γ₂ Q₂ X₂ (PureStep.wrap tr₂.steps ek₂) ρ₂_l J₂_l m)
      have hc_m (m : Mem 64) : LCtxSim d (MP m) tr₁.next n₂ c₁ c₂ :=
        hc.lift
          (fun ha => ⟨argIdsBelow_mono hle_tr₁ ha.1, ha.2.1, ha.2.2.1,
            fun _ J₁ ρ₂ J₂ ⟨⟨ρ₁₀, hp, hag⟩, _⟩ τ =>
              (ha.2.2.2 ρ₁₀ J₁ ρ₂ J₂ hp τ).trans (hag _ ha.1 τ).symm⟩)
          (fun hl => ⟨Nat.lt_of_lt_of_le hl.1 hle_tr₁, hl.2.1,
            fun _ J₁ ρ₂ J₂ ⟨⟨ρ₁₀, hp, _⟩, _⟩ => hl.2.2 ρ₁₀ J₁ ρ₂ J₂ hp⟩)
      have hvy_eq : (c₁.bind x tr₁.res ty).var y = c₁.var y := by
        dsimp only [LCtx.var, LCtx.bind, List.lookup]
        have hyx : (y == x) = false := by rw [Bool.beq_comm]; exact hxy
        simp [hyx]
      have hvar_m : ∀ m, ReaderSim tr₁.next n₂
          (fun p₁ p₂ => p₁.2 = p₂.2 ∧ ArgSim (MP m) tr₁.next n₂ p₁.1 p₂.1)
          ((c₁.bind x tr₁.res ty).var y) (c₂.var y) := fun m => by
        rw [hvy_eq]; exact cvar_reader (hc_m m) y
      have hAlts : ∀ (as : List (LcPat × LcCode)),
          (d = true → altsHaveSelfTail c₂.fn c₂.params.length as = false) →
          FixedAltsSim MP tr₁.next n₂
            (lowerAlts env (c₁.bind x tr₁.res ty) as)
            (lowerAlts env c₂ (insertPureIntoAlts (.let_ x ty v ·) x as)) := by
        intro as; induction as with
        | nil => intro _; trivial
        | cons hd tl ih =>
          rcases hd with ⟨p, b⟩; intro hda
          have hda_b : d = true → hasSelfTail c₂.fn c₂.params.length b = false := fun hd => by
            have h := hda hd; unfold altsHaveSelfTail at h
            rw [Bool.or_eq_false_iff] at h; exact h.1
          have hda_tl : d = true → altsHaveSelfTail c₂.fn c₂.params.length tl = false :=
            fun hd => by
            have h := hda hd; unfold altsHaveSelfTail at h
            rw [Bool.or_eq_false_iff] at h; exact h.2
          dsimp only [lowerAlts, insertPureIntoAlts]
          refine ⟨rfl, fun MP' u₁ u₂ hu₁ hu₂ hA hL hB => ?_, ih hda_tl⟩
          cases hub : codeUsesVar x b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            intro end_u eb₁ hrb₁
            rw [lowerCode_bind_unused env c₁ x tr₁.res ty b hub] at hrb₁
            let P_cold : EnvPred := fun ρ₁_u J₁_u ρ₂_u J₂_u =>
              ∃ m : Mem 64, MP' m ρ₁_u J₁_u ρ₂_u J₂_u
            have hc_cold : LCtxSim d P_cold u₁ u₂ c₁ c₂ :=
              hc.lift
                (fun ha =>
                  have ha0 := fun m => hA m
                    ⟨argIdsBelow_mono hle_tr₁ ha.1, ha.2.1, ha.2.2.1,
                     fun _ J₁ ρ₂ J₂ ⟨⟨ρ₁₀, hp, hag⟩, _⟩ τ =>
                      (ha.2.2.2 ρ₁₀ J₁ ρ₂ J₂ hp τ).trans (hag _ ha.1 τ).symm⟩
                  ⟨(ha0 (∅ : Mem 64)).1, (ha0 (∅ : Mem 64)).2.1, ha.2.2.1,
                   fun _ _ _ _ ⟨m, hmp'⟩ => (ha0 m).2.2.2 _ _ _ _ hmp'⟩)
                (fun hl =>
                  have hl0 := fun m => hL m
                    ⟨Nat.lt_of_lt_of_le hl.1 hle_tr₁, hl.2.1,
                     fun _ J₁ ρ₂ J₂ ⟨⟨ρ₁₀, hp, _⟩, _⟩ => hl.2.2 ρ₁₀ J₁ ρ₂ J₂ hp⟩
                  ⟨(hl0 (∅ : Mem 64)).1, (hl0 (∅ : Mem 64)).2.1,
                   fun _ _ _ _ ⟨m, hmp'⟩ => (hl0 m).2.2 _ _ _ _ hmp'⟩)
            exact FixedMemSim.of_family ((CodeSim.refl env b).2 hc_cold hda_b)
              (fun m => (CodeSim.refl env b).2 ((hc_m m).lift (hA m) (hL m)) hda_b) hrb₁
          · simp only [↓reduceIte]
            rw [pure_let_lowerCode_eq env c₂ x ty hpure, lowerVal_eq_pbToLM env c₂ ty hpure]
            intro end_u eb₁ hrb₁
            obtain ⟨tr₂, htr₂, hle_tr₂, hres_tr₂, hw_tr⟩ := hrun_tr₂ u₂ hu₂
            let P_hot : EnvPred := fun ρ₁_u J₁_u ρ₂_u' J₂_u =>
              ∃ m : Mem 64, ∃ ρ₂_u, MP' m ρ₁_u J₁_u ρ₂_u J₂_u ∧
                VEnvAgreeBelow u₂ ρ₂_u' ρ₂_u ∧
                ∀ τ, LArg.eval ρ₂_u' τ tr₂.res = LArg.eval ρ₁_u τ tr₁.res
            have hc_hot : LCtxSim d P_hot u₁ tr₂.next (c₁.bind x tr₁.res ty)
                (c₂.bind x tr₂.res ty) := by
              have hc₀ : LCtxSim d P_hot u₁ tr₂.next c₁ c₂ :=
                hc.lift
                  (fun ha =>
                    have ha0 := fun m => hA m
                      ⟨argIdsBelow_mono hle_tr₁ ha.1, ha.2.1, ha.2.2.1,
                       fun _ J₁ ρ₂ J₂ ⟨⟨ρ₁₀, hp, hag⟩, _⟩ τ =>
                        (ha.2.2.2 ρ₁₀ J₁ ρ₂ J₂ hp τ).trans (hag _ ha.1 τ).symm⟩
                    ⟨(ha0 (∅ : Mem 64)).1, argIdsBelow_mono hle_tr₂ (ha0 (∅ : Mem 64)).2.1,
                     ha.2.2.1, fun _ _ _ _ ⟨m, ρ₂_u, hmp', hag₂, _⟩ τ =>
                      (hag₂ _ (ha0 m).2.1 τ).trans ((ha0 m).2.2.2 _ _ _ _ hmp' τ)⟩)
                  (fun hl =>
                    have hl0 := fun m => hL m
                      ⟨Nat.lt_of_lt_of_le hl.1 hle_tr₁, hl.2.1,
                       fun _ J₁ ρ₂ J₂ ⟨⟨ρ₁₀, hp, _⟩, _⟩ => hl.2.2 ρ₁₀ J₁ ρ₂ J₂ hp⟩
                    ⟨(hl0 (∅ : Mem 64)).1, Nat.lt_of_lt_of_le (hl0 (∅ : Mem 64)).2.1 hle_tr₂,
                     fun _ _ _ _ ⟨m, _, hmp', _, _⟩ => (hl0 m).2.2 _ _ _ _ hmp'⟩)
              exact hc₀.bind x ty
                ⟨argIdsBelow_mono hu₁ hres_tr₁, hres_tr₂, hw_tr, fun _ _ _ _ ⟨_, _, _, _, hr⟩ => hr⟩
            obtain ⟨hle_b₁, eb₂, end_u₂, hrb₂, hle_b₂, hwp_b⟩ :=
              (CodeSim.refl env b).2 hc_hot hda_b hrb₁
            refine ⟨hle_b₁, PureStep.wrap tr₂.steps eb₂, end_u₂, ?_,
              Nat.le_trans hle_tr₂ hle_b₂,
              fun Γ _ Q X ρ₁_u J₁_u ρ₂_u J₂_u m hmp' hwp_eb₁ => ?_⟩
            · dsimp only [pbToLM, StateT.run] at hrb₂ ⊢
              rw [htr₂]; dsimp only; rw [hrb₂]
            · obtain ⟨ρ₁', _, _, _, ⟨_, hrep⟩, hag₁_u, hag₂_u⟩ :=
                hB m ρ₁_u J₁_u ρ₂_u J₂_u hmp'
              obtain ⟨ρ₂_u', hag₂_u', hev_res, hwrap₂⟩ :=
                hrep u₂ hu₂ htr₂ (ek₂ := eb₂) Γ Q X ρ₂_u J₂_u hag₂_u
              exact hwrap₂ (hwp_b Γ Q X ρ₁_u J₁_u ρ₂_u' J₂_u m (fun h => by cases h)
                ⟨m, ρ₂_u, hmp', hag₂_u',
                  fun τ => (hev_res τ).trans (hag₁_u tr₁.res hres_tr₁ τ).symm⟩
                hwp_eb₁)
      obtain ⟨hb₁, eb₂, end₂, hrb₂, hb₂, hwpb⟩ :=
        lowerCases_fixedMem_sim y hvar_m (hAlts alts hdrop_alts) hec₁
      refine ⟨Nat.le_trans hle_tr₁ hb₁, eb₂, end₂, hrb₂, hb₂,
        fun Γ _ Q X ρ₁ J₁ ρ₂ J₂ m _ hp hwp₁ => ?_⟩
      obtain ⟨ρ₁', _, hag₁, hwp_ec₁, hrep⟩ := hwp_tr₁ Γ Q X ρ₁ J₁ m hwp₁
      exact hwpb Γ Q X ρ₁' J₁ ρ₂ J₂ m
        ⟨⟨ρ₁, hp, hag₁⟩, fun q₂ hq₂ {_} htr₂ {_} Γ₂ {_} Q₂ X₂ ρ₂_l J₂_l hag₂ =>
          hrep q₂ hq₂ htr₂ Γ₂ Q₂ X₂ ρ₂ J₂ ρ₂_l J₂_l hp hag₂⟩
        hwp_ec₁

/-! ## 7. `CodeSim` Structural Congruences, `trySinkPure_sim`, `sinkPureLet_sim`, & Soundness -/

theorem CodeSim.mkLetKeepTail_congr (env : LEnv) (x : Nat) (ty : LcTy) (v : LcVal)
    {k₁ k₂ : LcCode} (hret : isRetVar x k₁ = true → k₂ = k₁) (hk : CodeSim env k₁ k₂) :
    CodeSim env (.let_ x ty v k₁) (mkLetKeepTail x ty v k₁ k₂) :=
  ⟨fun fn ar => by
    rw [mkLetKeepTail_hasSelfTail fn ar x ty v k₁ k₂ hret, hk.1 fn ar]
    conv => rhs; unfold hasSelfTail,
   fun {d P n₁ n₂ c₁ c₂} hc hdrop =>
    lowerCode_mkLetKeepTail_sim (noPanic := false) env x ty v k₁ k₂ hc hret
      (fun hd => by
        have h := hdrop hd
        rw [mkLetKeepTail_hasSelfTail _ _ x ty v k₁ k₂ hret, Bool.or_eq_false_iff,
            ← hc.fn_eq, ← hc.params_eq] at h
        exact h.1)
      (fun _ _ _ _ _ _ _ hfn hps hc' =>
        hk.2 hc' fun hd => by
          have h := hdrop hd
          rw [mkLetKeepTail_hasSelfTail _ _ x ty v k₁ k₂ hret, Bool.or_eq_false_iff] at h
          rw [hfn, hps]; exact h.2)⟩

theorem CodeSim.pure_let_congr (env : LEnv) (x : Nat) (ty : LcTy) {v : LcVal}
    {k₁ k₂ : LcCode} (hpure : isSinkablePure v = true) (hk : CodeSim env k₁ k₂) :
    CodeSim env (.let_ x ty v k₁) (.let_ x ty v k₂) :=
  ⟨fun fn ar => by
    rw [pure_let_hasSelfTail_eq fn ar x ty hpure k₂,
        pure_let_hasSelfTail_eq fn ar x ty hpure k₁, hk.1 fn ar],
   fun {d P n₁ n₂ c₁ c₂} hc hdrop => by
    have hl₁ := pure_let_lowerCode_eq env c₁ x ty hpure k₁
    have hl₂ := pure_let_lowerCode_eq env c₂ x ty hpure k₂
    have hsim : LMSim false P n₁ n₂
        (lowerVal env c₁ ty v fun r => lowerCode env (c₁.bind x r ty) k₁)
        (lowerVal env c₂ ty v fun r => lowerCode env (c₂.bind x r ty) k₂) :=
      lowerVal_sim env ty v hc fun _ _ _ r₁ r₂ _ _ hA hL hr =>
        hk.2 ((hc.lift hA hL).bind x ty hr) fun hd => by
          have h := hdrop hd
          rw [pure_let_hasSelfTail_eq _ _ x ty hpure k₂] at h
          exact h
    exact fun {_ _} h => (LMSim.congr hl₁ hl₂ hsim) h⟩

theorem CodeSim.jp_congr (env : LEnv) (j : Nat) (ps : List LcParam) {b₁ b₂ k₁ k₂ : LcCode}
    (hb : CodeSim env b₁ b₂) (hk : CodeSim env k₁ k₂) :
    CodeSim env (.jp j ps b₁ k₁) (.jp j ps b₂ k₂) :=
  ⟨fun fn ar => by
    conv => lhs; unfold hasSelfTail
    conv => rhs; unfold hasSelfTail
    rw [hb.1 fn ar, hk.1 fn ar],
   fun hc hdrop =>
    lowerCode_jp_sim env j ps b₁ b₂ k₁ k₂ hc
      (fun _ _ _ _ _ _ _ hfn hps hc' =>
        hb.2 hc' fun hd => by
          have h := hdrop hd; unfold hasSelfTail at h
          rw [Bool.or_eq_false_iff] at h; rw [hfn, hps]; exact h.1)
      (fun _ _ _ _ _ _ _ hfn hps hc' =>
        hk.2 hc' fun hd => by
          have h := hdrop hd; unfold hasSelfTail at h
          rw [Bool.or_eq_false_iff] at h; rw [hfn, hps]; exact h.2)⟩

/-- Pointwise `CodeSim` across paired `cases` alternatives. -/
@[expose] def CodeAltsSim (env : LEnv) :
    List (LcPat × LcCode) → List (LcPat × LcCode) → Prop
  | [], [] => True
  | (p₁, b₁) :: r₁, (p₂, b₂) :: r₂ => p₁ = p₂ ∧ CodeSim env b₁ b₂ ∧ CodeAltsSim env r₁ r₂
  | _, _ => False

private theorem altsSim_of_codeSim (env : LEnv) :
    ∀ {alts₁ alts₂ : List (LcPat × LcCode)},
      CodeAltsSim env alts₁ alts₂ →
      (∀ fn ar, altsHaveSelfTail fn ar alts₂ = altsHaveSelfTail fn ar alts₁) ∧
      ∀ {d : Bool} {P : EnvPred} {n₁ n₂ : Nat} {c₁ c₂ : LCtx},
        LCtxSim d P n₁ n₂ c₁ c₂ →
        (d = true → altsHaveSelfTail c₂.fn c₂.params.length alts₂ = false) →
        AltsSim false P n₁ n₂ (lowerAlts env c₁ alts₁) (lowerAlts env c₂ alts₂)
  | [], [], _ => ⟨fun _ _ => rfl, fun _ _ => trivial⟩
  | (_, b₁) :: _, (_, b₂) :: _, ⟨hp, hb, htl⟩ =>
    have ihtl := altsSim_of_codeSim env htl
    ⟨fun fn ar => by unfold altsHaveSelfTail; rw [hb.1 fn ar, ihtl.1 fn ar],
     fun hc hdrop =>
      ⟨hp,
       fun _ _ _ _ _ hA hL =>
        hb.2 (hc.lift hA hL) fun hd => by
          have h := hdrop hd; unfold altsHaveSelfTail at h
          rw [Bool.or_eq_false_iff] at h; exact h.1,
       ihtl.2 hc fun hd => by
        have h := hdrop hd; unfold altsHaveSelfTail at h
        rw [Bool.or_eq_false_iff] at h; exact h.2⟩⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

theorem CodeSim.cases_congr (env : LEnv) (x : Nat) {alts₁ alts₂ : List (LcPat × LcCode)}
    (halts : CodeAltsSim env alts₁ alts₂) :
    CodeSim env (.cases x alts₁) (.cases x alts₂) :=
  have ha := altsSim_of_codeSim env halts
  ⟨fun fn ar => by unfold hasSelfTail; exact ha.1 fn ar,
   fun {d P n₁ n₂ c₁ c₂} hc hdrop => by
    have hl₁ : lowerCode env c₁ (.cases x alts₁) = lowerCases c₁ x (lowerAlts env c₁ alts₁) := by
      unfold lowerCode; rfl
    have hl₂ : lowerCode env c₂ (.cases x alts₂) = lowerCases c₂ x (lowerAlts env c₂ alts₂) := by
      unfold lowerCode; rfl
    have hsim : LMSim false P n₁ n₂
        (lowerCases c₁ x (lowerAlts env c₁ alts₁))
        (lowerCases c₂ x (lowerAlts env c₂ alts₂)) :=
      lowerCases_sim (noPanic := false) x hc (ha.2 hc fun hd => by
        have h := hdrop hd; unfold hasSelfTail at h; exact h)
    exact fun {_ _} h => (LMSim.congr hl₁ hl₂ hsim) h⟩

theorem CodeSim.oset_congr (env : LEnv) (x i : Nat) (y : LcArg) {k₁ k₂ : LcCode}
    (hk : CodeSim env k₁ k₂) : CodeSim env (.oset x i y k₁) (.oset x i y k₂) :=
  ⟨fun fn ar => by unfold hasSelfTail; exact hk.1 fn ar,
   fun hc hdrop => lowerCode_oset_sim env x i y k₁ k₂ hc fun _ _ _ _ _ hA hL =>
    hk.2 (hc.lift hA hL) fun hd => by have h := hdrop hd; unfold hasSelfTail at h; exact h⟩

theorem CodeSim.uset_congr (env : LEnv) (x i y : Nat) {k₁ k₂ : LcCode}
    (hk : CodeSim env k₁ k₂) : CodeSim env (.uset x i y k₁) (.uset x i y k₂) :=
  ⟨fun fn ar => by unfold hasSelfTail; exact hk.1 fn ar,
   fun hc hdrop => lowerCode_uset_sim env x i y k₁ k₂ hc fun _ _ _ _ _ hA hL =>
    hk.2 (hc.lift hA hL) fun hd => by have h := hdrop hd; unfold hasSelfTail at h; exact h⟩

theorem CodeSim.sset_congr (env : LEnv) (x n o y : Nat) (t : LcTy) {k₁ k₂ : LcCode}
    (hk : CodeSim env k₁ k₂) : CodeSim env (.sset x n o y t k₁) (.sset x n o y t k₂) :=
  ⟨fun fn ar => by unfold hasSelfTail; exact hk.1 fn ar,
   fun hc hdrop => lowerCode_sset_sim env x n o y t k₁ k₂ hc fun _ _ _ _ _ hA hL =>
    hk.2 (hc.lift hA hL) fun hd => by have h := hdrop hd; unfold hasSelfTail at h; exact h⟩

theorem CodeSim.setTag_congr (env : LEnv) (x cidx : Nat) {k₁ k₂ : LcCode}
    (hk : CodeSim env k₁ k₂) : CodeSim env (.setTag x cidx k₁) (.setTag x cidx k₂) :=
  ⟨fun fn ar => by unfold hasSelfTail; exact hk.1 fn ar,
   fun hc hdrop => lowerCode_setTag_sim env x cidx k₁ k₂ hc fun _ _ _ _ _ hA hL =>
    hk.2 (hc.lift hA hL) fun hd => by have h := hdrop hd; unfold hasSelfTail at h; exact h⟩

theorem CodeSim.inc_congr (env : LEnv) (x n : Nat) (c : Bool) {k₁ k₂ : LcCode}
    (hk : CodeSim env k₁ k₂) : CodeSim env (.inc x n c k₁) (.inc x n c k₂) :=
  ⟨fun fn ar => by unfold hasSelfTail; exact hk.1 fn ar,
   fun hc hdrop => lowerCode_inc_sim env x n c k₁ k₂ hc fun _ _ _ _ _ hA hL =>
    hk.2 (hc.lift hA hL) fun hd => by have h := hdrop hd; unfold hasSelfTail at h; exact h⟩

theorem CodeSim.dec_congr (env : LEnv) (x n : Nat) (c : Bool) {k₁ k₂ : LcCode}
    (hk : CodeSim env k₁ k₂) : CodeSim env (.dec x n c k₁) (.dec x n c k₂) :=
  ⟨fun fn ar => by unfold hasSelfTail; exact hk.1 fn ar,
   fun hc hdrop => lowerCode_dec_sim env x n c k₁ k₂ hc fun _ _ _ _ _ hA hL =>
    hk.2 (hc.lift hA hL) fun hd => by have h := hdrop hd; unfold hasSelfTail at h; exact h⟩

theorem CodeSim.del_congr (env : LEnv) (x : Nat) {k₁ k₂ : LcCode}
    (hk : CodeSim env k₁ k₂) : CodeSim env (.del x k₁) (.del x k₂) :=
  ⟨fun fn ar => by unfold hasSelfTail; exact hk.1 fn ar,
   fun hc hdrop => lowerCode_del_sim env x k₁ k₂ hc fun _ _ _ _ _ hA hL =>
    hk.2 (hc.lift hA hL) fun hd => by have h := hdrop hd; unfold hasSelfTail at h; exact h⟩

private theorem countUsingAlts_eq_zero_iff (x : Nat) :
    ∀ (alts : List (LcPat × LcCode)), countUsingAlts x alts = 0 → altsUseVar x alts = false
  | [], _ => rfl
  | (_, b) :: rest, h => by
    dsimp only [countUsingAlts, altsUseVar] at h ⊢
    cases hb : codeUsesVar x b
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      simp [countUsingAlts_eq_zero_iff x rest h]
    · simp [hb] at h

private theorem insertPureIntoAlts_codeAltsSim (env : LEnv) (x : Nat)
    (f₁ f₂ : LcCode → LcCode) (hf : ∀ b, CodeSim env (f₁ b) (f₂ b)) :
    ∀ (alts : List (LcPat × LcCode)),
      CodeAltsSim env (insertPureIntoAlts f₁ x alts) (insertPureIntoAlts f₂ x alts)
  | [] => trivial
  | (_, b) :: rest => by
    dsimp only [insertPureIntoAlts]
    refine ⟨rfl, ?_, insertPureIntoAlts_codeAltsSim env x f₁ f₂ hf rest⟩
    cases codeUsesVar x b
    · exact CodeSim.refl env b
    · exact hf b

theorem trySinkPure_sim (env : LEnv) :
    ∀ (fuel : Nat) (x : Nat) (ty : LcTy) {v : LcVal} (k sunk : LcCode),
      isSinkablePure v = true →
      trySinkPure fuel x ty v k = some sunk →
      CodeSim env (.let_ x ty v k) sunk
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, x, ty, v, .cases y alts, sunk, hpure, h => by
    dsimp only [trySinkPure] at h
    cases hxy : x == y
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h0 : (countUsingAlts x alts == 0) = true
      · simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h
        have hunu : codeUsesVar x (.cases y alts) = false := by
          dsimp only [codeUsesVar]
          rw [hxy, Bool.false_or]
          exact countUsingAlts_eq_zero_iff x alts (beq_iff_eq.mp h0)
        exact CodeSim.drop_pure_let env x ty (.cases y alts) hpure hunu
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1 : (countUsingAlts x alts == 1) = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
          refine (CodeSim.sink_into_cases env x ty y alts hpure hxy).trans
            (CodeSim.cases_congr env y (insertPureIntoAlts_codeAltsSim env x
              (.let_ x ty v ·) (fun b => (trySinkPure fuel x ty v b).getD (.let_ x ty v b))
              (fun b => ?_) alts))
          cases hsub : trySinkPure fuel x ty v b with
          | none => exact CodeSim.refl env _
          | some b' => exact trySinkPure_sim env fuel x ty b b' hpure hsub
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hxy, ↓reduceIte] at h; cases h
  | fuel + 1, x, ty, v, .let_ x₂ ty₂ v₂ k₂, sunk, hpure, h => by
    dsimp only [trySinkPure] at h
    by_cases hcond :
        (isSinkablePure v₂ && !(x == x₂) && !valUsesVar x v₂ && !valUsesVar x₂ v) = true
    · simp only [hcond, ↓reduceIte] at h
      cases hsub : trySinkPure fuel x ty v k₂ with
      | none => rw [hsub] at h; cases h
      | some k₂' =>
        rw [hsub, Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨⟨hp₂, hne⟩, hu₁₂⟩, hu₂₁⟩
        exact (CodeSim.swap_pure_lets env ty ty₂ k₂ hpure hp₂ hne hu₁₂ hu₂₁).trans
          (CodeSim.pure_let_congr env x₂ ty₂ hp₂ (trySinkPure_sim env fuel x ty k₂ k₂' hpure hsub))
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | _ + 1, _, _, _, .jp .., _, _, h | _ + 1, _, _, _, .jmp .., _, _, h
  | _ + 1, _, _, _, .ret .., _, _, h | _ + 1, _, _, _, .unreach, _, _, h
  | _ + 1, _, _, _, .oset .., _, _, h | _ + 1, _, _, _, .uset .., _, _, h
  | _ + 1, _, _, _, .sset .., _, _, h | _ + 1, _, _, _, .setTag .., _, _, h
  | _ + 1, _, _, _, .inc .., _, _, h | _ + 1, _, _, _, .dec .., _, _, h
  | _ + 1, _, _, _, .del .., _, _, h => by cases h

private theorem sinkPureLet_isRetVar (x : Nat) :
    ∀ (k : LcCode), isRetVar x k = true → sinkPureLet k = k
  | .ret (.var y), h => rfl
  | .ret .erased, h => by cases h
  | .let_ .., h | .jp .., h | .jmp .., h | .cases .., h | .unreach, h
  | .oset .., h | .uset .., h | .sset .., h | .setTag .., h
  | .inc .., h | .dec .., h | .del .., h => by cases h

mutual
theorem sinkPureLet_sim (env : LEnv) :
    ∀ (code : LcCode), CodeSim env code (sinkPureLet code)
  | .let_ x ty v k => by
    dsimp only [sinkPureLet]
    have ih := sinkPureLet_sim env k
    by_cases hpure : isSinkablePure v = true
    · simp only [hpure, ↓reduceIte]
      cases htry : trySinkPure (codeSinkFuel (sinkPureLet k)) x ty v (sinkPureLet k) with
      | none => exact CodeSim.mkLetKeepTail_congr env x ty v (sinkPureLet_isRetVar x k) ih
      | some sunk =>
        exact (CodeSim.pure_let_congr env x ty hpure ih).trans
          (trySinkPure_sim env _ x ty (sinkPureLet k) sunk hpure htry)
    · simp only [hpure, Bool.false_eq_true, ↓reduceIte]
      exact CodeSim.mkLetKeepTail_congr env x ty v (sinkPureLet_isRetVar x k) ih
  | .jp j ps b k =>
    CodeSim.jp_congr env j ps (sinkPureLet_sim env b) (sinkPureLet_sim env k)
  | .jmp j as => CodeSim.refl env (.jmp j as)
  | .cases x alts =>
    CodeSim.cases_congr env x (sinkPureLetAlts_sim env alts)
  | .ret a => CodeSim.refl env (.ret a)
  | .unreach => CodeSim.refl env .unreach
  | .oset x i y k => CodeSim.oset_congr env x i y (sinkPureLet_sim env k)
  | .uset x i y k => CodeSim.uset_congr env x i y (sinkPureLet_sim env k)
  | .sset x n o y t k => CodeSim.sset_congr env x n o y t (sinkPureLet_sim env k)
  | .setTag x c k => CodeSim.setTag_congr env x c (sinkPureLet_sim env k)
  | .inc x n c k => CodeSim.inc_congr env x n c (sinkPureLet_sim env k)
  | .dec x n c k => CodeSim.dec_congr env x n c (sinkPureLet_sim env k)
  | .del x k => CodeSim.del_congr env x (sinkPureLet_sim env k)

theorem sinkPureLetAlts_sim (env : LEnv) :
    ∀ (alts : List (LcPat × LcCode)), CodeAltsSim env alts (sinkPureLetAlts alts)
  | [] => trivial
  | (_, b) :: rest => ⟨rfl, sinkPureLet_sim env b, sinkPureLetAlts_sim env rest⟩
end

/-- `sinkPureLet` preserves successful `Lower1.lowerCode` lowering. -/
theorem sinkPureLet_lower_ok (env : LEnv) (c : LCtx) (code : LcCode) (n n₁' : Nat) (e₁ : LExpr)
    (hwf : LCtxWf c n) (hrun : (lowerCode env c code).run n = .ok (e₁, n₁')) :
    ∃ e₂ n₂', (lowerCode env c (sinkPureLet code)).run n = .ok (e₂, n₂') := by
  obtain ⟨_, e₂, n₂', hrun₂, _, _⟩ :=
    (sinkPureLet_sim env code).2 hwf.toSim (fun hd => by cases hd) hrun
  exact ⟨e₂, n₂', hrun₂⟩

/-- Headline `LExprSem` forward weakest-precondition soundness of `sinkPureLet` (`<= std3`,
unconditional across all exceptional postconditions `X : XPost`). -/
theorem sinkPureLet_sound (env : LEnv) (c : LCtx) (code : LcCode) (n n₁' : Nat) (e₁ : LExpr)
    (hwf : LCtxWf c n) (hrun : (lowerCode env c code).run n = .ok (e₁, n₁')) :
    ∃ e₂ n₂', (lowerCode env c (sinkPureLet code)).run n = .ok (e₂, n₂') ∧
      ∀ (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
        (ρ : VEnv) (J : JEnv) (m : Mem 64),
        LExpr.wp Γ Q X e₁ ρ J m → LExpr.wp Γ Q X e₂ ρ J m := by
  obtain ⟨_, e₂, n₂', hrun₂, _, hwp⟩ :=
    (sinkPureLet_sim env code).2 hwf.toSim (fun hd => by cases hd) hrun
  exact ⟨e₂, n₂', hrun₂, fun Γ {_} Q X ρ J m h1 =>
    hwp Γ Q X ρ J ρ J m (fun h => by cases h) ⟨rfl, rfl⟩ h1⟩

/-- End-to-end `TFlatFn` / `Func.wp` soundness corollary of `sinkPureLet` via `LExprSem`. -/
theorem sinkPureLet_tflat_sound (env : LEnv) (c : LCtx) (code : LcCode)
    (n n₁' n₂' : Nat) (e₁ e₂ : LExpr) (name : Sym) (ps : List LVar) (ret : Ty)
    (fn₂ : Frontend.C0.TFlatFn)
    (hwf : LCtxWf c n) (hrun₁ : (lowerCode env c code).run n = .ok (e₁, n₁'))
    (hrun₂ : (lowerCode env c (sinkPureLet code)).run n = .ok (e₂, n₂'))
    (hfin : finishFn name ps ret e₂ = .ok fn₂) :
    ∃ tf : TFlat [ret],
      fn₂ = { name, as := ps.map (·.ty), rs := [ret], flat := tf } ∧
      ∀ (Γ : Env) (xs : Tup Val (ps.map (·.ty))) (m : Mem 64) (Q : Post [ret]) (X : XPost),
        LExpr.wp Γ Q X e₁ (VEnv.empty.bind ps (ps.map (·.ty)) xs) JEnv.empty m →
        Func.wp Γ
          ({ name, as := ps.map (·.ty), rs := [ret], flat := tf } : Frontend.C0.TFlatFn).toFn.body
          xs m Q X := by
  obtain ⟨e₂', n₂'', hrun₂', hwp⟩ := sinkPureLet_sound env c code n n₁' e₁ hwf hrun₁
  rw [hrun₂] at hrun₂'; injection hrun₂' with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
  obtain ⟨tf, hfn, htf⟩ := finishFn_wp_of_lExpr hfin
  exact ⟨tf, hfn, fun Γ xs m Q X h1 => htf Γ xs m Q X (hwp Γ Q X _ _ m h1)⟩

end LeanQbe.T.LeanLCNF.Passes.Control
