module

public import LeanQbe.T.LeanLCNF.Mono.Basic
public import LeanQbe.T.LeanLCNF.Mono.Sem
import LeanQbe.T.LeanLCNF.Sem.PLemmas

/-!
# Verified Monomorphic Inlining & Higher-Order Specialization (`LeanLCNF.Mono.InlineSpecialize`)

Formalizes two core optimizing passes of Lean 4's LCNF compiler (`Simp/Inline.lean` and
`Specialize.lean`) at `Phase.mono`:

1. **Verified β-Inlining (`inline`, `inlineMod`)**:
   Inlines non-recursive local `.fun_` calls (`.fvar f args`) and closed `inline = true` top-level
   `.const g args` calls via `+ offset` bound-ID shifting and return-join-point splicing.
   * `inline_mwp`, `inlineMod_mmoduleOk`, `inlineMod_mmoduleOkIdx` (`<= std3`).

2. **Verified Higher-Order Specialization (`specializeCode`, `specializeMod`)**:
   Specializes higher-order calls `f ... cl ...` (where `let cl := .const g capArgs` is a partial
   application) into monomorphic `f__spec` declarations with direct `.const g` and recursive
   `.const f__spec` calls, eliminating closure allocation and indirect application overhead.
   * `specialize_mwp`, `specialize_mmoduleOk`, `specialize_mmoduleOkIdx` (`<= std3`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Mono

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## Part 1. Verified β-Inlining (`inline`, `inline_mwp`, `inlineMod_mmoduleOk`) -/

/-- Shift variable ID `x` by `+ offset` iff `x ∈ bvars`. -/
@[expose] def shiftVar (bvars : List Nat) (offset : Nat) (x : Nat) : Nat :=
  if bvars.contains x then x + offset else x

/-- Shift join-point ID `j` by `+ offset` iff `j ∈ bjps`. -/
@[expose] def shiftJp (bjps : List Nat) (offset : Nat) (j : Nat) : Nat :=
  if bjps.contains j then j + offset else j

/-- Shift an `LcArg` by `+ offset` on bound variables `bvars`. -/
@[expose] def shiftArg (bvars : List Nat) (offset : Nat) : LcArg → LcArg
  | .erased => .erased
  | .var x => .var (shiftVar bvars offset x)

/-- Shift a parameter binder ID unconditionally by `+ offset`. -/
@[expose] def shiftParam (offset : Nat) (p : LcParam) : LcParam :=
  { p with id := p.id + offset }

/-- Shift a list of parameters by `+ offset`. -/
@[expose] def shiftParams (offset : Nat) (ps : List LcParam) : List LcParam :=
  ps.map (shiftParam offset)

/-- Shift variable references inside an `LcMonoVal`. -/
@[expose] def shiftVal (bvars : List Nat) (offset : Nat) : LcMonoVal → LcMonoVal
  | .lit l => .lit l
  | .erased => .erased
  | .copy x => .copy (shiftVar bvars offset x)
  | .ctor layout as => .ctor layout (as.map (shiftArg bvars offset))
  | .proj ci fi x => .proj ci fi (shiftVar bvars offset x)
  | .const g as => .const g (as.map (shiftArg bvars offset))
  | .fvar f as => .fvar (shiftVar bvars offset f) (as.map (shiftArg bvars offset))
  | .box t x => .box t (shiftVar bvars offset x)
  | .unbox x => .unbox (shiftVar bvars offset x)

mutual
/-- Alpha-shift all bound IDs in `c` (plus pre-bound `bvars`/`bjps`) by `+ offset`. -/
@[expose] def shiftCode (bvars bjps : List Nat) (offset : Nat) : LcMonoCode → LcMonoCode
  | .let_ x ty v k =>
    .let_ (x + offset) ty (shiftVal bvars offset v) (shiftCode (x :: bvars) bjps offset k)
  | .fun_ f ps rTy body k =>
    .fun_ (f + offset) (shiftParams offset ps) rTy
      (shiftCode (paramIds ps ++ bvars) [] offset body)
      (shiftCode (f :: bvars) bjps offset k)
  | .jp j ps rTy body k =>
    .jp (j + offset) (shiftParams offset ps) rTy
      (shiftCode (paramIds ps ++ bvars) (j :: bjps) offset body)
      (shiftCode bvars (j :: bjps) offset k)
  | .jmp j as =>
    .jmp (shiftJp bjps offset j) (as.map (shiftArg bvars offset))
  | .cases x rTy alts =>
    .cases (shiftVar bvars offset x) rTy (shiftAlts bvars bjps offset alts)
  | .ret a => .ret (shiftArg bvars offset a)
  | .unreach ty => .unreach ty

/-- Alpha-shift across `List LcMonoAlt`. -/
@[expose] def shiftAlts (bvars bjps : List Nat) (offset : Nat) : List LcMonoAlt → List LcMonoAlt
  | [] => []
  | .alt layout ps b :: rest =>
    .alt layout (shiftParams offset ps) (shiftCode (paramIds ps ++ bvars) bjps offset b) ::
      shiftAlts bvars bjps offset rest
  | .dflt b :: rest =>
    .dflt (shiftCode bvars bjps offset b) :: shiftAlts bvars bjps offset rest
end

/-- Convert an `LcArg` to an `LcMonoVal` copy/erased RHS. -/
@[expose] def argToCopyVal : LcArg → LcMonoVal
  | .erased => .erased
  | .var x => .copy x

/-- Bind shifted formal parameters `ps'` sequentially to caller arguments `args`. -/
@[expose] def bindCallArgs : List LcParam → List LcArg → LcMonoCode → LcMonoCode
  | p :: ps, a :: as, inner => .let_ p.id p.ty (argToCopyVal a) (bindCallArgs ps as inner)
  | _, _, inner => inner

mutual
/-- Rewrite tail `.ret a` leaves of an inlined body to `.jmp jRet [a]`. -/
@[expose] def rewriteRetToJmp (jRet : Nat) : LcMonoCode → LcMonoCode
  | .let_ x ty v k => .let_ x ty v (rewriteRetToJmp jRet k)
  | .fun_ f ps rTy body k => .fun_ f ps rTy body (rewriteRetToJmp jRet k)
  | .jp j ps rTy body k => .jp j ps rTy (rewriteRetToJmp jRet body) (rewriteRetToJmp jRet k)
  | .jmp j as => .jmp j as
  | .cases x rTy alts => .cases x rTy (rewriteRetToJmpAlts jRet alts)
  | .ret a => .jmp jRet [a]
  | .unreach ty => .unreach ty

/-- Map `rewriteRetToJmp` across `cases` alternatives. -/
@[expose] def rewriteRetToJmpAlts (jRet : Nat) : List LcMonoAlt → List LcMonoAlt
  | [] => []
  | .alt layout ps b :: rest =>
    .alt layout ps (rewriteRetToJmp jRet b) :: rewriteRetToJmpAlts jRet rest
  | .dflt b :: rest =>
    .dflt (rewriteRetToJmp jRet b) :: rewriteRetToJmpAlts jRet rest
end

/-- In-scope local `.fun_` inline candidate `(id, params, body)`. -/
structure LocalInlineCand where
  id     : Nat
  params : List LcParam
  body   : LcMonoCode
  deriving Repr, BEq, Inhabited

/-- Evict any local candidate shadowed by newly bound variable IDs `ws`. -/
@[expose] def evictLocalCands (cands : List LocalInlineCand) (ws : List Nat) :
    List LocalInlineCand :=
  cands.filter fun c =>
    !ws.contains c.id &&
      !(eraseNats c.body.freeVars (paramIds c.params)).any (fun u => ws.contains u)

/-- Check if a top-level declaration is eligible as a closed, non-primitive inline template. -/
@[expose] def isClosedInlineDecl (d : LcMonoDecl) : Bool :=
  d.inline && !d.params.isEmpty &&
    !pIsPrimName d.name && !(d.name == "outOfBounds._redArg") &&
    (eraseNats d.body.freeVars (paramIds d.params)).isEmpty &&
    !(codeConsts d.body).contains d.name

/-- Splice an inlined callee `(ps, body)` at `let_ x ty _ k'` using high-water mark `offset > 0`. -/
@[expose] def spliceInlinedCall (x : Nat) (ty : LcTy) (ps : List LcParam) (body : LcMonoCode)
    (args : List LcArg) (offset : Nat) (k' : LcMonoCode) : LcMonoCode :=
  let ps' := shiftParams offset ps
  let body' := shiftCode (paramIds ps) [] offset body
  let jRet := 2 * offset + 1
  .jp jRet [{ id := x, ty := ty }] ty k' (bindCallArgs ps' args (rewriteRetToJmp jRet body'))

mutual
/-- Single-pass verified β-inliner for local `.fun_` and closed `inline = true` top-level calls. -/
@[expose] def inlineStep (topCands : List LcMonoDecl) (localCands : List LocalInlineCand)
    (offset : Nat) : LcMonoCode → LcMonoCode × Nat
  | .let_ x ty v k =>
    let (k', off1) := inlineStep topCands (evictLocalCands localCands [x]) offset k
    match v with
    | .fvar f args =>
      match localCands.find? (fun c => c.id == f && args.length == c.params.length) with
      | some cand =>
        (spliceInlinedCall x ty cand.params cand.body args off1 k', 2 * off1 + 2)
      | none => (.let_ x ty v k', off1)
    | .const g args =>
      match topCands.find? (fun d => d.name == g && args.length == d.params.length) with
      | some d =>
        (spliceInlinedCall x ty d.params d.body args off1 k', 2 * off1 + 2)
      | none => (.let_ x ty v k', off1)
    | _ => (.let_ x ty v k', off1)
  | .fun_ f ps rTy body k =>
    let (body', off1) := inlineStep topCands (evictLocalCands localCands (paramIds ps)) offset body
    let candsK :=
      let base := evictLocalCands localCands [f]
      if !ps.isEmpty && !(eraseNats body'.freeVars (paramIds ps)).contains f then
        { id := f, params := ps, body := body' } :: base
      else
        base
    let (k', off2) := inlineStep topCands candsK off1 k
    (.fun_ f ps rTy body' k', off2)
  | .jp j ps rTy body k =>
    let (body', off1) := inlineStep topCands (evictLocalCands localCands (paramIds ps)) offset body
    let (k', off2) := inlineStep topCands localCands off1 k
    (.jp j ps rTy body' k', off2)
  | .jmp j as => (.jmp j as, offset)
  | .cases x rTy alts =>
    let (alts', off1) := inlineStepAlts topCands localCands offset alts
    (.cases x rTy alts', off1)
  | .ret a => (.ret a, offset)
  | .unreach ty => (.unreach ty, offset)

/-- Thread `inlineStep` across `List LcMonoAlt`. -/
@[expose] def inlineStepAlts (topCands : List LcMonoDecl) (localCands : List LocalInlineCand)
    (offset : Nat) : List LcMonoAlt → List LcMonoAlt × Nat
  | [] => ([], offset)
  | .alt layout ps b :: rest =>
    let (b', off1) := inlineStep topCands (evictLocalCands localCands (paramIds ps)) offset b
    let (rest', off2) := inlineStepAlts topCands localCands off1 rest
    (.alt layout ps b' :: rest', off2)
  | .dflt b :: rest =>
    let (b', off1) := inlineStep topCands localCands offset b
    let (rest', off2) := inlineStepAlts topCands localCands off1 rest
    (.dflt b' :: rest', off2)
end

/-- Standalone local-function inliner on `LcMonoCode` (`topCands = []`). -/
@[expose] def inline (c : LcMonoCode) : LcMonoCode :=
  (inlineStep [] [] (c.maxId + 1) c).1

/-- Whole-module inlining pass (closed `inline = true` top-level decls & local `.fun_`s). -/
@[expose] def inlineMod (m : LcMonoModule) : LcMonoModule :=
  let topCands := m.decls.filter isClosedInlineDecl
  let initOff := m.maxId + 1
  { m with
    decls := m.decls.map fun d =>
      { d with body := (inlineStep topCands [] initOff d.body).1 } }

/-! ### 1.1 Shift, Bounds, and Splice Soundness Lemmas -/

structure ShiftEnvSim (offset : Nat) (bvars bjps : List Nat)
    (F₁ : MFEnv) (J₁ : PJEnv) (ρ₁ : PValEnv)
    (F₂ : MFEnv) (J₂ : PJEnv) (ρ₂ : PValEnv) : Prop where
  pos : 0 < offset
  f_b : ∀ u, u < offset → bvars.contains u = true → MFOptLe (F₁ u) (F₂ (u + offset))
  f_f : ∀ u, u < offset → bvars.contains u = false → MFOptLe (F₁ u) (F₂ u)
  v_b : ∀ u, u < offset → bvars.contains u = true → ρ₂ (u + offset) = ρ₁ u
  v_f : ∀ u, u < offset → bvars.contains u = false → ρ₂ u = ρ₁ u
  j_b : ∀ j, j < offset → bjps.contains j = true → ∀ vs, J₁ j vs → J₂ (j + offset) vs
  j_f : ∀ j, j < offset → bjps.contains j = false → ∀ vs, J₁ j vs → J₂ j vs

private theorem evalShiftArg_eq {offset : Nat} {bvars bjps : List Nat}
    {F₁ F₂ : MFEnv} {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv}
    (hsim : ShiftEnvSim offset bvars bjps F₁ J₁ ρ₁ F₂ J₂ ρ₂)
    (a : LcArg) (ha : argMaxId a < offset) :
    ρ₂.evalArg (shiftArg bvars offset a) = ρ₁.evalArg a := by
  cases a with
  | erased => rfl
  | var x =>
    dsimp only [argMaxId, shiftArg, shiftVar, PValEnv.evalArg] at ha ⊢
    cases hc : bvars.contains x with
    | true => simp [hsim.v_b x ha hc]
    | false => simp [hsim.v_f x ha hc]

private theorem evalShiftArgs_eq {offset : Nat} {bvars bjps : List Nat}
    {F₁ F₂ : MFEnv} {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv}
    (hsim : ShiftEnvSim offset bvars bjps F₁ J₁ ρ₁ F₂ J₂ ρ₂) :
    ∀ (as : List LcArg), argsMaxId as < offset →
      ρ₂.evalArgs (as.map (shiftArg bvars offset)) = ρ₁.evalArgs as
  | [], _ => rfl
  | a :: as, ha => by
    dsimp only [argsMaxId] at ha
    simp only [Nat.max_lt] at ha
    dsimp only [List.map, PValEnv.evalArgs]
    rw [evalShiftArg_eq hsim a ha.1, evalShiftArgs_eq hsim as ha.2]

private theorem contains_cons_ne {x y : Nat} (l : List Nat) (h : x ≠ y) :
    (y :: l).contains x = l.contains x := by
  apply Bool.eq_iff_iff.mpr
  simp [h]

private theorem shiftEnvSim_let {offset x : Nat} {bvars bjps : List Nat}
    {F₁ F₂ : MFEnv} {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv} {r : PVal}
    (hx : x < offset)
    (hsim : ShiftEnvSim offset bvars bjps F₁ J₁ ρ₁ F₂ J₂ ρ₂) :
    ShiftEnvSim offset (x :: bvars) bjps
      (F₁.erase x) J₁ (ρ₁.set x r)
      (F₂.erase (x + offset)) J₂ (ρ₂.set (x + offset) r) where
  pos := hsim.pos
  f_b := fun u hu hc => by
    by_cases hux : u = x
    · subst hux; simp [MFEnv.erase, MFOptLe]
    · have hne : u + offset ≠ x + offset := by omega
      rw [contains_cons_ne bvars hux] at hc
      simp only [MFEnv.erase, hux, hne, ↓reduceIte]
      exact hsim.f_b u hu hc
  f_f := fun u hu hc => by
    have hux : u ≠ x := by intro he; subst he; simp at hc
    rw [contains_cons_ne bvars hux] at hc
    have hne : u ≠ x + offset := by omega
    simp only [MFEnv.erase, hux, hne, ↓reduceIte]
    exact hsim.f_f u hu hc
  v_b := fun u hu hc => by
    by_cases hux : u = x
    · subst hux; simp [PValEnv.set]
    · have hne : u + offset ≠ x + offset := by omega
      rw [contains_cons_ne bvars hux] at hc
      simp only [PValEnv.set, hux, hne, ↓reduceIte]
      exact hsim.v_b u hu hc
  v_f := fun u hu hc => by
    have hux : u ≠ x := by intro he; subst he; simp at hc
    rw [contains_cons_ne bvars hux] at hc
    have hne : u ≠ x + offset := by omega
    simp only [PValEnv.set, hux, hne, ↓reduceIte]
    exact hsim.v_f u hu hc
  j_b := hsim.j_b
  j_f := hsim.j_f

private theorem contains_append_comm_bind :
    ∀ (ps : List LcParam) (bvars : List Nat) (u : Nat),
      (ps.foldl (fun acc p => p.id :: acc) bvars).contains u =
        (paramIds ps ++ bvars).contains u
  | [], _, _ => rfl
  | p :: ps, bvars, u => by
    dsimp only [List.foldl, paramIds, List.map, List.cons_append]
    rw [contains_append_comm_bind ps (p.id :: bvars) u]
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.mem_append, List.mem_cons]
    constructor
    · intro h
      rcases h with hm | h2
      · exact Or.inr (Or.inl hm)
      · rcases h2 with rfl | hb
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hb)
    · intro h
      rcases h with rfl | h2
      · exact Or.inr (Or.inl rfl)
      · rcases h2 with hm | hb
        · exact Or.inl hm
        · exact Or.inr (Or.inr hb)

private theorem shiftEnvSim_rekey_bvars {offset : Nat} {bv₁ bv₂ bjps : List Nat}
    {F₁ F₂ : MFEnv} {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv}
    (heq : ∀ u, bv₁.contains u = bv₂.contains u)
    (h : ShiftEnvSim offset bv₁ bjps F₁ J₁ ρ₁ F₂ J₂ ρ₂) :
    ShiftEnvSim offset bv₂ bjps F₁ J₁ ρ₁ F₂ J₂ ρ₂ where
  pos := h.pos
  f_b := fun u hu hc => h.f_b u hu ((heq u).trans hc)
  f_f := fun u hu hc => h.f_f u hu ((heq u).trans hc)
  v_b := fun u hu hc => h.v_b u hu ((heq u).trans hc)
  v_f := fun u hu hc => h.v_f u hu ((heq u).trans hc)
  j_b := h.j_b
  j_f := h.j_f

private theorem shiftEnvSim_bindAll_fold :
    ∀ (ps : List LcParam) (vs : List PVal) {offset : Nat} {bvars bjps : List Nat}
      {F₁ F₂ : MFEnv} {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv},
      vs.length = ps.length →
      maxParamId ps < offset →
      ShiftEnvSim offset bvars bjps F₁ J₁ ρ₁ F₂ J₂ ρ₂ →
      ShiftEnvSim offset (ps.foldl (fun acc p => p.id :: acc) bvars) bjps
        (F₁.eraseList (paramIds ps)) J₁ (ρ₁.bindAll ps vs)
        (F₂.eraseList (paramIds (shiftParams offset ps))) J₂
        (ρ₂.bindAll (shiftParams offset ps) vs)
  | [], [], _, _, _, _, _, _, _, _, _, _, _, hsim => hsim
  | p :: ps, v :: vs, _, _, _, _, _, _, _, _, _, hlen, hmax, hsim => by
    dsimp only [maxParamId, paramIds, List.map, maxNatList] at hmax
    simp only [Nat.max_lt] at hmax
    have hmaxRest : maxParamId ps < _ := hmax.2
    dsimp only [List.foldl, paramIds, shiftParams, List.map, MFEnv.eraseList,
      PValEnv.bindAll, shiftParam]
    exact shiftEnvSim_bindAll_fold ps vs (Nat.succ.inj hlen) hmaxRest
      (shiftEnvSim_let hmax.1 hsim)

private theorem shiftEnvSim_bindAll {offset : Nat} {bvars bjps : List Nat}
    {F₁ F₂ : MFEnv} {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv}
    (ps : List LcParam) (vs : List PVal) (hlen : vs.length = ps.length)
    (hmax : maxParamId ps < offset)
    (hsim : ShiftEnvSim offset bvars bjps F₁ J₁ ρ₁ F₂ J₂ ρ₂) :
    ShiftEnvSim offset (paramIds ps ++ bvars) bjps
      (F₁.eraseList (paramIds ps)) J₁ (ρ₁.bindAll ps vs)
      (F₂.eraseList (paramIds (shiftParams offset ps))) J₂
      (ρ₂.bindAll (shiftParams offset ps) vs) :=
  shiftEnvSim_rekey_bvars (contains_append_comm_bind ps bvars)
    (shiftEnvSim_bindAll_fold ps vs hlen hmax hsim)

private theorem shiftVal_mwp {ar : PArity} {Δ : PEnv} {offset : Nat} {bvars bjps : List Nat}
    {F₁ F₂ : MFEnv} {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv} {ty : LcTy} {v : LcMonoVal}
    {K₁ K₂ : PPost} {X : PXPost}
    (hv : v.maxId < offset)
    (hsim : ShiftEnvSim offset bvars bjps F₁ J₁ ρ₁ F₂ J₂ ρ₂)
    (hK : ∀ r, K₁ r → K₂ r)
    (h : MVal.wp ar Δ F₁ ρ₁ ty v K₁ X) :
    MVal.wp ar Δ F₂ ρ₂ ty (shiftVal bvars offset v) K₂ X := by
  have hvarEq : ∀ x, x < offset → ρ₂ (shiftVar bvars offset x) = ρ₁ x := fun x hx => by
    dsimp only [shiftVar]
    cases hc : bvars.contains x with
    | true => exact hsim.v_b x hx hc
    | false => exact hsim.v_f x hx hc
  have hfunLe : ∀ f, f < offset → MFOptLe (F₁ f) (F₂ (shiftVar bvars offset f)) := fun f hf => by
    dsimp only [shiftVar]
    cases hc : bvars.contains f with
    | true => exact hsim.f_b f hf hc
    | false => exact hsim.f_f f hf hc
  cases v with
  | lit l => cases l <;> exact hK _ h
  | erased => exact hK _ h
  | copy x =>
    dsimp only [LcMonoVal.maxId, shiftVal, MVal.wp] at hv h ⊢
    rw [hvarEq x hv]
    cases hrx : ρ₁ x with
    | none => rw [hrx] at h; exact False.elim h
    | some r => rw [hrx] at h; exact hK r h
  | ctor layout as =>
    dsimp only [LcMonoVal.maxId, shiftVal, MVal.wp] at hv h ⊢
    rw [evalShiftArgs_eq hsim as hv]
    cases has : ρ₁.evalArgs as with
    | none => rw [has] at h; exact False.elim h
    | some vs =>
      rw [has] at h; dsimp only at h ⊢
      cases hmk : mkMonoCtor ty layout vs with
      | none => rw [hmk] at h; exact False.elim h
      | some r => rw [hmk] at h; exact hK r h
  | proj ci fi x =>
    dsimp only [LcMonoVal.maxId, shiftVal, MVal.wp] at hv h ⊢
    rw [hvarEq x hv]
    cases hp : (ρ₁ x).bind (evalMonoProj ci fi) with
    | none => rw [hp] at h; exact False.elim h
    | some r => rw [hp] at h; exact hK r h
  | const g as =>
    dsimp only [LcMonoVal.maxId, shiftVal, MVal.wp] at hv h ⊢
    have h1 : MVal.wp ar Δ F₂ ρ₂ ty (.const g (as.map (shiftArg bvars offset))) K₁ X := by
      dsimp only [MVal.wp]; rw [evalShiftArgs_eq hsim as hv]; exact h
    exact MVal.wp_frame_conseq (fun _ _ => rfl) (PEnv.le_refl Δ)
      (fun u _ => MFOptLe.refl (F₂ u)) (fun _ _ => rfl) hK (fun _ hc => hc) h1
  | fvar f as =>
    dsimp only [LcMonoVal.maxId, shiftVal] at hv ⊢
    simp only [Nat.max_lt] at hv
    have h1 : MVal.wp ar Δ F₁ ρ₁ ty (.fvar f as) K₂ X :=
      MVal.wp_frame_conseq (fun _ _ => rfl) (PEnv.le_refl Δ)
        (fun u _ => MFOptLe.refl (F₁ u)) (fun _ _ => rfl) hK (fun _ hc => hc) h
    dsimp only [MVal.wp] at h1 ⊢
    rw [evalShiftArgs_eq hsim as hv.2]
    cases has : ρ₁.evalArgs as with
    | none => rw [has] at h1; exact False.elim h1
    | some vs =>
      rw [has] at h1; dsimp only at h1 ⊢
      have hFf := hfunLe f hv.1
      cases hf1 : F₁ f with
      | some p1 =>
        rw [hf1] at h1 hFf
        cases hf2 : F₂ (shiftVar bvars offset f) with
        | none => rw [hf2] at hFf; exact False.elim hFf
        | some p2 =>
          rw [hf2] at hFf
          rcases p1 with ⟨a1, S1⟩; rcases p2 with ⟨a2, S2⟩
          rcases hFf with ⟨rfl, hSle⟩
          dsimp only at h1 ⊢
          by_cases hbad : a1 = 0 ∨ vs.length < a1
          · rw [ite_eq_left hbad] at h1; exact False.elim h1
          · rw [ite_eq_right hbad] at h1 ⊢
            by_cases heq : vs.length = a1
            · rw [ite_eq_left heq] at h1 ⊢
              rcases h1 with ⟨P, E, hS, hP, hE⟩
              exact ⟨P, E, hSle vs P E hS, hP, hE⟩
            · rw [ite_eq_right heq] at h1 ⊢
              rcases h1 with ⟨P, E, hS, hP, hE⟩
              exact ⟨P, E, hSle (vs.take a1) P E hS, hP, hE⟩
      | none =>
        rw [hf1] at h1 hFf
        cases hf2 : F₂ (shiftVar bvars offset f) with
        | some _ => rw [hf2] at hFf; exact False.elim hFf
        | none =>
          dsimp only at h1 ⊢
          rw [hvarEq f hv.1]
          exact h1
  | box t x =>
    dsimp only [LcMonoVal.maxId, shiftVal, MVal.wp] at hv h ⊢
    rw [hvarEq x hv]
    cases hb : (ρ₁ x).bind (PVal.box t) with
    | none => rw [hb] at h; exact False.elim h
    | some r => rw [hb] at h; exact hK r h
  | unbox x =>
    dsimp only [LcMonoVal.maxId, shiftVal, MVal.wp] at hv h ⊢
    rw [hvarEq x hv]
    cases hu : (ρ₁ x).bind (PVal.unbox ty) with
    | none => rw [hu] at h; exact False.elim h
    | some r => rw [hu] at h; exact hK r h

mutual
theorem shiftCode_mwp {ar : PArity} {Δ : PEnv} {offset : Nat} :
    ∀ (c : LcMonoCode) {bvars bjps : List Nat}
      {F₁ F₂ : MFEnv} {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv} {Q : PPost} {X : PXPost},
      c.maxId < offset →
      ShiftEnvSim offset bvars bjps F₁ J₁ ρ₁ F₂ J₂ ρ₂ →
      MWp ar Δ F₁ J₁ ρ₁ Q X c →
      MWp ar Δ F₂ J₂ ρ₂ Q X (shiftCode bvars bjps offset c)
  | .let_ x ty v k, bvars, bjps, F₁, F₂, J₁, J₂, ρ₁, ρ₂, Q, X, hmax, hsim, h => by
    dsimp only [LcMonoCode.maxId, shiftCode, MWp] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    exact shiftVal_mwp hmax.2.1 hsim
      (fun r hk => shiftCode_mwp k hmax.2.2 (shiftEnvSim_let hmax.1 hsim) hk) h
  | .fun_ f ps rTy body k, bvars, bjps, F₁, F₂, J₁, J₂, ρ₁, ρ₂, Q, X, hmax, hsim, h => by
    dsimp only [LcMonoCode.maxId, shiftCode, MWp] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    have hempEq : (shiftParams offset ps).isEmpty = ps.isEmpty := by cases ps <;> rfl
    rw [hempEq]
    by_cases hemp : ps.isEmpty = true
    · rw [ite_eq_left hemp] at h; exact False.elim h
    · rw [ite_eq_right hemp] at h ⊢
      refine shiftCode_mwp k hmax.2.2.2 ?_ h
      refine { pos := hsim.pos, f_b := ?_, f_f := ?_, v_b := ?_, v_f := ?_,
               j_b := hsim.j_b, j_f := hsim.j_f }
      · intro u hu hc
        by_cases huf : u = f
        · subst huf
          simp only [MFEnv.set, ↓reduceIte, MFOptLe, shiftParams, List.length_map, true_and]
          intro as P E ⟨hlen, hb⟩
          have hsimEmptyJp : ShiftEnvSim offset bvars [] F₁ PJEnv.empty ρ₁ F₂ PJEnv.empty ρ₂ :=
            { hsim with
              j_b := fun _ _ _ _ h0 => False.elim h0
              j_f := fun _ _ _ _ h0 => False.elim h0 }
          exact ⟨by simp [hlen],
            shiftCode_mwp body hmax.2.2.1 (shiftEnvSim_bindAll ps as hlen hmax.2.1 hsimEmptyJp) hb⟩
        · have hne : u + offset ≠ f + offset := by omega
          rw [contains_cons_ne bvars huf] at hc
          simp only [MFEnv.set, huf, hne, ↓reduceIte]
          exact hsim.f_b u hu hc
      · intro u hu hc
        have huf : u ≠ f := by intro he; subst he; simp at hc
        rw [contains_cons_ne bvars huf] at hc
        have hne : u ≠ f + offset := by omega
        simp only [MFEnv.set, huf, hne, ↓reduceIte]
        exact hsim.f_f u hu hc
      · intro u hu hc
        by_cases huf : u = f
        · subst huf; simp [valEnvErase]
        · have hne : u + offset ≠ f + offset := by omega
          rw [contains_cons_ne bvars huf] at hc
          simp only [valEnvErase, huf, hne, ↓reduceIte]
          exact hsim.v_b u hu hc
      · intro u hu hc
        have huf : u ≠ f := by intro he; subst he; simp at hc
        rw [contains_cons_ne bvars huf] at hc
        have hne : u ≠ f + offset := by omega
        simp only [valEnvErase, huf, hne, ↓reduceIte]
        exact hsim.v_f u hu hc
  | .jp j ps rTy body k, bvars, bjps, F₁, F₂, J₁, J₂, ρ₁, ρ₂, Q, X, hmax, hsim, h => by
    dsimp only [LcMonoCode.maxId, shiftCode, MWp] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    intro Jj hcl
    have hsimJ : ShiftEnvSim offset bvars (j :: bjps)
        F₁ (J₁.set j Jj) ρ₁ F₂ (J₂.set (j + offset) Jj) ρ₂ := {
      hsim with
      j_b := fun i hi hc vs hJi => by
        by_cases hij : i = j
        · subst hij; simp [PJEnv.set] at hJi ⊢; exact hJi
        · have hne : i + offset ≠ j + offset := by omega
          rw [contains_cons_ne bjps hij] at hc
          simp only [PJEnv.set, hij, hne, ↓reduceIte] at hJi ⊢
          exact hsim.j_b i hi hc vs hJi
      j_f := fun i hi hc vs hJi => by
        have hij : i ≠ j := by intro he; subst he; simp at hc
        rw [contains_cons_ne bjps hij] at hc
        have hne : i ≠ j + offset := by omega
        simp only [PJEnv.set, hij, hne, ↓reduceIte] at hJi ⊢
        exact hsim.j_f i hi hc vs hJi
    }
    refine shiftCode_mwp k hmax.2.2.2 hsimJ (h Jj fun as hlen hbody => ?_)
    have hlen' : as.length = (shiftParams offset ps).length := by simp [shiftParams, hlen]
    exact hcl as hlen'
      (shiftCode_mwp body hmax.2.2.1 (shiftEnvSim_bindAll ps as hlen hmax.2.1 hsimJ) hbody)
  | .jmp j as, bvars, bjps, _, _, J₁, J₂, ρ₁, ρ₂, _, _, hmax, hsim, h => by
    dsimp only [LcMonoCode.maxId, shiftCode, MWp] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    rw [evalShiftArgs_eq hsim as hmax.2]
    cases has : ρ₁.evalArgs as with
    | none => rw [has] at h; exact False.elim h
    | some vs =>
      rw [has] at h; dsimp only at h ⊢
      dsimp only [shiftJp]
      cases hc : bjps.contains j with
      | true => exact hsim.j_b j hmax.1 hc vs h
      | false => exact hsim.j_f j hmax.1 hc vs h
  | .cases x rTy alts, bvars, bjps, F₁, F₂, J₁, J₂, ρ₁, ρ₂, Q, X, hmax, hsim, h => by
    dsimp only [LcMonoCode.maxId, shiftCode, MWp] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    have hxEq : ρ₂ (shiftVar bvars offset x) = ρ₁ x := by
      dsimp only [shiftVar]
      cases hc : bvars.contains x with
      | true => exact hsim.v_b x hmax.1 hc
      | false => exact hsim.v_f x hmax.1 hc
    rw [hxEq]
    cases hrx : ρ₁ x with
    | none => rw [hrx] at h; exact False.elim h
    | some xv =>
      rw [hrx] at h; dsimp only at h ⊢
      cases htag : xv.tag? with
      | none => rw [htag] at h; exact False.elim h
      | some tag =>
        rw [htag] at h; dsimp only at h ⊢
        exact shiftCtorAlts_mwp xv tag alts hmax.2 hsim
          (shiftDfltAlts_mwp alts hmax.2 hsim) h
  | .ret a, bvars, _, _, _, _, _, ρ₁, ρ₂, _, _, hmax, hsim, h => by
    dsimp only [LcMonoCode.maxId, shiftCode, MWp] at hmax h ⊢
    rw [evalShiftArg_eq hsim a hmax]; exact h
  | .unreach _, _, _, _, _, _, _, _, _, _, _, _, _, h => h

theorem shiftCtorAlts_mwp {ar : PArity} {Δ : PEnv} {offset : Nat} (xv : PVal) (tag : Nat) :
    ∀ (alts : List LcMonoAlt) {bvars bjps : List Nat}
      {F₁ F₂ : MFEnv} {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv} {Q : PPost} {X : PXPost}
      {kD₁ kD₂ : Prop},
      LcMonoAlt.maxIdList alts < offset →
      ShiftEnvSim offset bvars bjps F₁ J₁ ρ₁ F₂ J₂ ρ₂ →
      (kD₁ → kD₂) →
      MWpCtorAlts ar Δ F₁ J₁ ρ₁ Q X xv tag alts kD₁ →
      MWpCtorAlts ar Δ F₂ J₂ ρ₂ Q X xv tag (shiftAlts bvars bjps offset alts) kD₂
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, hkD, h => hkD h
  | .alt layout ps b :: rest, bvars, bjps, F₁, F₂, J₁, J₂, ρ₁, ρ₂, Q, X, _, _,
    hmax, hsim, hkD, h => by
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, shiftAlts, MWpCtorAlts] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    by_cases hci : layout.ctor.cidx = tag
    · rw [ite_eq_left hci] at h ⊢
      dsimp only [bindAltParams] at h ⊢
      cases hfs : evalAltFields layout.ctor xv layout.fields with
      | none => rw [hfs] at h; exact False.elim h
      | some fvs =>
        rw [hfs] at h; dsimp only at h ⊢
        have hlenEqB : (fvs.length == (shiftParams offset ps).length) =
            (fvs.length == ps.length) := by simp [shiftParams]
        rw [hlenEqB]
        by_cases hlen : (fvs.length == ps.length) = true
        · rw [ite_eq_left hlen] at h ⊢
          have hlenEq : fvs.length = ps.length := LawfulBEq.eq_of_beq hlen
          exact shiftCode_mwp b hmax.1.2 (shiftEnvSim_bindAll ps fvs hlenEq hmax.1.1 hsim) h
        · rw [ite_eq_right hlen] at h; exact False.elim h
    · rw [ite_eq_right hci] at h ⊢
      exact shiftCtorAlts_mwp xv tag rest hmax.2 hsim hkD h
  | .dflt _ :: rest, _, _, _, _, _, _, _, _, _, _, _, _, hmax, hsim, hkD, h => by
    dsimp only [LcMonoAlt.maxIdList, shiftAlts, MWpCtorAlts] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    exact shiftCtorAlts_mwp xv tag rest hmax.2 hsim hkD h

theorem shiftDfltAlts_mwp {ar : PArity} {Δ : PEnv} {offset : Nat} :
    ∀ (alts : List LcMonoAlt) {bvars bjps : List Nat}
      {F₁ F₂ : MFEnv} {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv} {Q : PPost} {X : PXPost},
      LcMonoAlt.maxIdList alts < offset →
      ShiftEnvSim offset bvars bjps F₁ J₁ ρ₁ F₂ J₂ ρ₂ →
      MWpDfltAlts ar Δ F₁ J₁ ρ₁ Q X alts →
      MWpDfltAlts ar Δ F₂ J₂ ρ₂ Q X (shiftAlts bvars bjps offset alts)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | .dflt b :: _, _, _, _, _, _, _, _, _, _, _, hmax, hsim, h => by
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, shiftAlts, MWpDfltAlts] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    exact shiftCode_mwp b hmax.1 hsim h
  | .alt _ _ _ :: rest, _, _, _, _, _, _, _, _, _, _, hmax, hsim, h => by
    dsimp only [LcMonoAlt.maxIdList, shiftAlts, MWpDfltAlts] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    exact shiftDfltAlts_mwp rest hmax.2 hsim h
end

private theorem shiftVar_lt {bvars : List Nat} {offset x : Nat} (hx : x < offset) :
    shiftVar bvars offset x < 2 * offset := by
  dsimp only [shiftVar]
  by_cases hc : bvars.contains x = true
  · rw [ite_eq_left hc]; omega
  · rw [ite_eq_right hc]; omega

private theorem shiftJp_lt {bjps : List Nat} {offset j : Nat} (hj : j < offset) :
    shiftJp bjps offset j < 2 * offset := by
  dsimp only [shiftJp]
  by_cases hc : bjps.contains j = true
  · rw [ite_eq_left hc]; omega
  · rw [ite_eq_right hc]; omega

private theorem shiftArg_maxId_lt {bvars : List Nat} {offset : Nat} (hpos : 0 < offset)
    (a : LcArg) (ha : argMaxId a < offset) :
    argMaxId (shiftArg bvars offset a) < 2 * offset := by
  cases a with
  | erased => dsimp only [shiftArg, argMaxId]; omega
  | var x => exact shiftVar_lt ha

private theorem shiftArgs_maxId_lt {bvars : List Nat} {offset : Nat} (hpos : 0 < offset) :
    ∀ (as : List LcArg), argsMaxId as < offset →
      argsMaxId (as.map (shiftArg bvars offset)) < 2 * offset
  | [], _ => by dsimp only [List.map, argsMaxId]; omega
  | a :: as, ha => by
    dsimp only [argsMaxId] at ha; simp only [Nat.max_lt] at ha
    dsimp only [List.map, argsMaxId]
    exact Nat.max_lt.mpr ⟨shiftArg_maxId_lt hpos a ha.1, shiftArgs_maxId_lt hpos as ha.2⟩

private theorem shiftParams_maxId_lt {offset : Nat} (hpos : 0 < offset) :
    ∀ (ps : List LcParam), maxParamId ps < offset → maxParamId (shiftParams offset ps) < 2 * offset
  | [], _ => by dsimp only [shiftParams, List.map, maxParamId, paramIds, maxNatList]; omega
  | p :: ps, hp => by
    dsimp only [maxParamId, paramIds, List.map, maxNatList] at hp
    simp only [Nat.max_lt] at hp
    have ih := shiftParams_maxId_lt hpos ps hp.2
    dsimp only [shiftParams, maxParamId, paramIds, List.map, maxNatList, shiftParam] at ih ⊢
    exact Nat.max_lt.mpr ⟨by omega, ih⟩

private theorem shiftVal_maxId_lt {bvars : List Nat} {offset : Nat} (hpos : 0 < offset)
    (v : LcMonoVal) (hv : v.maxId < offset) :
    (shiftVal bvars offset v).maxId < 2 * offset := by
  cases v with
  | lit _ | erased => dsimp only [shiftVal, LcMonoVal.maxId]; omega
  | copy x | proj _ _ x | box _ x | unbox x => exact shiftVar_lt hv
  | ctor _ as | const _ as => exact shiftArgs_maxId_lt hpos as hv
  | fvar f as =>
    dsimp only [LcMonoVal.maxId] at hv; simp only [Nat.max_lt] at hv
    dsimp only [shiftVal, LcMonoVal.maxId]
    exact Nat.max_lt.mpr ⟨shiftVar_lt hv.1, shiftArgs_maxId_lt hpos as hv.2⟩

mutual
private theorem shiftCode_maxId_lt {offset : Nat} (hpos : 0 < offset) :
    ∀ (c : LcMonoCode) (bvars bjps : List Nat),
      c.maxId < offset → (shiftCode bvars bjps offset c).maxId < 2 * offset
  | .let_ x _ v k, bvars, bjps, hm => by
    dsimp only [LcMonoCode.maxId, shiftCode] at hm ⊢; simp only [Nat.max_lt] at hm ⊢
    exact ⟨by omega, shiftVal_maxId_lt hpos v hm.2.1, shiftCode_maxId_lt hpos k _ _ hm.2.2⟩
  | .fun_ f ps _ b k, bvars, bjps, hm => by
    dsimp only [LcMonoCode.maxId, shiftCode] at hm ⊢; simp only [Nat.max_lt] at hm ⊢
    exact ⟨by omega, shiftParams_maxId_lt hpos ps hm.2.1,
      shiftCode_maxId_lt hpos b _ _ hm.2.2.1, shiftCode_maxId_lt hpos k _ _ hm.2.2.2⟩
  | .jp j ps _ b k, bvars, bjps, hm => by
    dsimp only [LcMonoCode.maxId, shiftCode] at hm ⊢; simp only [Nat.max_lt] at hm ⊢
    exact ⟨by omega, shiftParams_maxId_lt hpos ps hm.2.1,
      shiftCode_maxId_lt hpos b _ _ hm.2.2.1, shiftCode_maxId_lt hpos k _ _ hm.2.2.2⟩
  | .jmp j as, bvars, bjps, hm => by
    dsimp only [LcMonoCode.maxId, shiftCode] at hm ⊢; simp only [Nat.max_lt] at hm ⊢
    exact ⟨shiftJp_lt hm.1, shiftArgs_maxId_lt hpos as hm.2⟩
  | .cases x _ alts, bvars, bjps, hm => by
    dsimp only [LcMonoCode.maxId, shiftCode] at hm ⊢; simp only [Nat.max_lt] at hm ⊢
    exact ⟨shiftVar_lt hm.1, shiftAlts_maxId_lt hpos alts bvars bjps hm.2⟩
  | .ret a, bvars, _, hm => shiftArg_maxId_lt hpos a hm
  | .unreach _, _, _, _ => by dsimp only [shiftCode, LcMonoCode.maxId]; omega

private theorem shiftAlts_maxId_lt {offset : Nat} (hpos : 0 < offset) :
    ∀ (alts : List LcMonoAlt) (bvars bjps : List Nat),
      LcMonoAlt.maxIdList alts < offset →
      LcMonoAlt.maxIdList (shiftAlts bvars bjps offset alts) < 2 * offset
  | [], _, _, _ => by dsimp only [shiftAlts, LcMonoAlt.maxIdList]; omega
  | .alt _ ps b :: rest, bvars, bjps, hm => by
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, shiftAlts] at hm ⊢
    simp only [Nat.max_lt] at hm ⊢
    exact ⟨⟨shiftParams_maxId_lt hpos ps hm.1.1, shiftCode_maxId_lt hpos b _ _ hm.1.2⟩,
      shiftAlts_maxId_lt hpos rest bvars bjps hm.2⟩
  | .dflt b :: rest, bvars, bjps, hm => by
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, shiftAlts] at hm ⊢
    simp only [Nat.max_lt] at hm ⊢
    exact ⟨shiftCode_maxId_lt hpos b _ _ hm.1, shiftAlts_maxId_lt hpos rest bvars bjps hm.2⟩
end

mutual
private theorem freeJps_le_maxId :
    ∀ (c : LcMonoCode) {j : Nat}, j ∈ c.freeJps → j ≤ c.maxId
  | .let_ _ _ _ k, _, hj => Nat.le_trans (freeJps_le_maxId k hj)
      (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  | .fun_ _ _ _ _ k, _, hj => Nat.le_trans (freeJps_le_maxId k hj)
      (Nat.le_trans (Nat.le_max_right ..)
        (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))
  | .jp _ _ _ b k, _, hj => by
    dsimp only [LcMonoCode.freeJps, LcMonoCode.maxId] at hj ⊢
    rcases List.mem_append.mp hj with hb | hk
    · rw [mem_eraseNats_iff] at hb
      exact Nat.le_trans (freeJps_le_maxId b hb.1)
        (Nat.le_trans (Nat.le_max_left ..)
          (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))
    · rw [mem_eraseNats_iff] at hk
      exact Nat.le_trans (freeJps_le_maxId k hk.1)
        (Nat.le_trans (Nat.le_max_right ..)
          (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))
  | .jmp _ _, _, hj => by rcases List.mem_singleton.mp hj with rfl; exact Nat.le_max_left ..
  | .cases _ _ alts, _, hj => Nat.le_trans (freeJpsAlts_le_maxId alts hj) (Nat.le_max_right ..)
  | .ret _, _, hj | .unreach _, _, hj => nomatch hj

private theorem freeJpsAlts_le_maxId :
    ∀ (alts : List LcMonoAlt) {j : Nat}, j ∈ LcMonoAlt.freeJpsList alts →
      j ≤ LcMonoAlt.maxIdList alts
  | [], _, hj => nomatch hj
  | .alt _ _ b :: rest, _, hj => by
    dsimp only [LcMonoAlt.freeJpsList, LcMonoAlt.freeJps, LcMonoAlt.maxIdList, LcMonoAlt.maxId]
      at hj ⊢
    rcases List.mem_append.mp hj with hb | hr
    · exact Nat.le_trans (freeJps_le_maxId b hb)
        (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..))
    · exact Nat.le_trans (freeJpsAlts_le_maxId rest hr) (Nat.le_max_right ..)
  | .dflt b :: rest, _, hj => by
    dsimp only [LcMonoAlt.freeJpsList, LcMonoAlt.freeJps, LcMonoAlt.maxIdList, LcMonoAlt.maxId]
      at hj ⊢
    rcases List.mem_append.mp hj with hb | hr
    · exact Nat.le_trans (freeJps_le_maxId b hb) (Nat.le_max_left ..)
    · exact Nat.le_trans (freeJpsAlts_le_maxId rest hr) (Nat.le_max_right ..)
end

private theorem nat_max_mono {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    Nat.max a₁ b₁ ≤ Nat.max a₂ b₂ :=
  Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_max_left ..), Nat.le_trans hb (Nat.le_max_right ..)⟩

private theorem nat_max_push (j a b : Nat) :
    Nat.max a (Nat.max j b) ≤ Nat.max j (Nat.max a b) :=
  Nat.max_le.mpr
    ⟨Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..),
     Nat.max_le.mpr
       ⟨Nat.le_max_left .., Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)⟩⟩

private theorem nat_max_merge (j a b : Nat) :
    Nat.max (Nat.max j a) (Nat.max j b) ≤ Nat.max j (Nat.max a b) :=
  Nat.max_le.mpr
    ⟨Nat.max_le.mpr
       ⟨Nat.le_max_left .., Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)⟩,
     Nat.max_le.mpr
       ⟨Nat.le_max_left .., Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)⟩⟩

mutual
private theorem rewriteRetToJmp_maxId (jRet : Nat) :
    ∀ (c : LcMonoCode), (rewriteRetToJmp jRet c).maxId ≤ Nat.max jRet c.maxId
  | .let_ x _ v k => by
    dsimp only [rewriteRetToJmp, LcMonoCode.maxId]
    have ih := rewriteRetToJmp_maxId jRet k
    exact Nat.le_trans (nat_max_mono (Nat.le_refl x) (nat_max_mono (Nat.le_refl v.maxId) ih))
      (Nat.le_trans (nat_max_mono (Nat.le_refl x) (nat_max_push jRet v.maxId k.maxId))
        (nat_max_push jRet x _))
  | .fun_ f ps _ b k => by
    dsimp only [rewriteRetToJmp, LcMonoCode.maxId]
    have ih := rewriteRetToJmp_maxId jRet k
    have h1 := nat_max_mono (Nat.le_refl b.maxId) ih
    have h2 := Nat.le_trans h1 (nat_max_push jRet b.maxId k.maxId)
    have h3 := Nat.le_trans (nat_max_mono (Nat.le_refl (maxParamId ps)) h2)
      (nat_max_push jRet (maxParamId ps) _)
    exact Nat.le_trans (nat_max_mono (Nat.le_refl f) h3) (nat_max_push jRet f _)
  | .jp j ps _ b k => by
    dsimp only [rewriteRetToJmp, LcMonoCode.maxId]
    have h1 := Nat.le_trans (nat_max_mono (rewriteRetToJmp_maxId jRet b)
      (rewriteRetToJmp_maxId jRet k)) (nat_max_merge jRet b.maxId k.maxId)
    have h2 := Nat.le_trans (nat_max_mono (Nat.le_refl (maxParamId ps)) h1)
      (nat_max_push jRet (maxParamId ps) _)
    exact Nat.le_trans (nat_max_mono (Nat.le_refl j) h2) (nat_max_push jRet j _)
  | .jmp _ _ | .unreach _ => Nat.le_max_right ..
  | .ret a => by
    dsimp only [rewriteRetToJmp, LcMonoCode.maxId, argsMaxId]
    exact nat_max_mono (Nat.le_refl jRet) (Nat.max_le.mpr ⟨Nat.le_refl _, Nat.zero_le _⟩)
  | .cases x _ alts => by
    dsimp only [rewriteRetToJmp, LcMonoCode.maxId]
    exact Nat.le_trans (nat_max_mono (Nat.le_refl x) (rewriteRetToJmpAlts_maxId jRet alts))
      (nat_max_push jRet x _)

private theorem rewriteRetToJmpAlts_maxId (jRet : Nat) :
    ∀ (alts : List LcMonoAlt),
      LcMonoAlt.maxIdList (rewriteRetToJmpAlts jRet alts) ≤ Nat.max jRet (LcMonoAlt.maxIdList alts)
  | [] => Nat.zero_le _
  | .alt _ ps b :: rest => by
    dsimp only [rewriteRetToJmpAlts, LcMonoAlt.maxIdList, LcMonoAlt.maxId]
    have hb := Nat.le_trans
      (nat_max_mono (Nat.le_refl (maxParamId ps)) (rewriteRetToJmp_maxId jRet b))
      (nat_max_push jRet (maxParamId ps) b.maxId)
    exact Nat.le_trans (nat_max_mono hb (rewriteRetToJmpAlts_maxId jRet rest))
      (nat_max_merge jRet _ _)
  | .dflt b :: rest => by
    dsimp only [rewriteRetToJmpAlts, LcMonoAlt.maxIdList, LcMonoAlt.maxId]
    exact Nat.le_trans (nat_max_mono (rewriteRetToJmp_maxId jRet b)
      (rewriteRetToJmpAlts_maxId jRet rest)) (nat_max_merge jRet _ _)
end

private theorem bindCallArgs_maxId {bound : Nat} :
    ∀ (ps : List LcParam) (args : List LcArg) (inner : LcMonoCode),
      maxParamId ps < bound → argsMaxId args < bound → inner.maxId < bound →
      (bindCallArgs ps args inner).maxId < bound
  | [], _, inner, _, _, hi => hi
  | _ :: _, [], inner, _, _, hi => hi
  | p :: ps, a :: as, inner, hp, ha, hi => by
    dsimp only [maxParamId, paramIds, List.map, maxNatList, argsMaxId] at hp ha
    simp only [Nat.max_lt] at hp ha
    have hv : (argToCopyVal a).maxId < bound := by
      cases a <;> dsimp only [argToCopyVal, LcMonoVal.maxId, argMaxId] at ha ⊢ <;> omega
    dsimp only [bindCallArgs, LcMonoCode.maxId]
    exact Nat.max_lt.mpr ⟨hp.1, Nat.max_lt.mpr ⟨hv, bindCallArgs_maxId ps as inner hp.2 ha.2 hi⟩⟩

private theorem spliceInlinedCall_maxId_lt {x : Nat} {ty : LcTy} {ps : List LcParam}
    {body : LcMonoCode} {args : List LcArg} {offset : Nat} {k' : LcMonoCode}
    (hpos : 0 < offset) (hx : x < offset) (hps : maxParamId ps < offset)
    (hbody : body.maxId < offset) (hargs : argsMaxId args < offset) (hk : k'.maxId < offset) :
    (spliceInlinedCall x ty ps body args offset k').maxId < 2 * offset + 2 := by
  dsimp only [spliceInlinedCall, LcMonoCode.maxId, maxParamId, paramIds, List.map, maxNatList]
  have hps' := shiftParams_maxId_lt hpos ps hps
  have hsh := shiftCode_maxId_lt hpos body (paramIds ps) [] hbody
  have hrw : (rewriteRetToJmp (2 * offset + 1) (shiftCode (paramIds ps) [] offset body)).maxId <
      2 * offset + 2 :=
    Nat.lt_of_le_of_lt (rewriteRetToJmp_maxId (2 * offset + 1) _)
      (Nat.max_lt.mpr ⟨by omega, by omega⟩)
  have hbind := bindCallArgs_maxId (bound := 2 * offset + 2)
    (shiftParams offset ps) args
    (rewriteRetToJmp (2 * offset + 1) (shiftCode (paramIds ps) [] offset body))
    (by omega) (by omega) hrw
  simp only [Nat.max_lt]
  exact ⟨by omega, ⟨by omega, by omega⟩, by omega, hbind⟩

mutual
private theorem rewriteRetToJmp_mwp {ar : PArity} {Δ : PEnv} {jRet : Nat}
    {Jj : List PVal → Prop} {Q : PPost} {X : PXPost} {K : PPost}
    (hK : ∀ r, K r → Jj [r]) :
    ∀ (c : LcMonoCode) {F : MFEnv} {J₁ J₂ : PJEnv} {ρ : PValEnv},
      c.maxId < jRet →
      (∀ i, i < jRet → ∀ vs, J₁ i vs → J₂ i vs) →
      J₂ jRet = Jj →
      MWp ar Δ F J₁ ρ K X c →
      MWp ar Δ F J₂ ρ Q X (rewriteRetToJmp jRet c)
  | .let_ _ _ _ k, F, J₁, J₂, ρ, hm, hJ, hjRet, h => by
    dsimp only [LcMonoCode.maxId, rewriteRetToJmp, MWp] at hm h ⊢
    simp only [Nat.max_lt] at hm
    exact MVal.wp_frame_conseq (fun _ _ => rfl) (PEnv.le_refl Δ)
      (fun f _ => MFOptLe.refl (F f)) (fun _ _ => rfl)
      (fun r hk => rewriteRetToJmp_mwp hK k hm.2.2 hJ hjRet hk) (fun _ hc => hc) h
  | .fun_ _ ps _ _ k, _, _, _, _, hm, hJ, hjRet, h => by
    dsimp only [LcMonoCode.maxId, rewriteRetToJmp, MWp] at hm h ⊢
    simp only [Nat.max_lt] at hm
    by_cases hemp : ps.isEmpty = true
    · rw [ite_eq_left hemp] at h; exact False.elim h
    · rw [ite_eq_right hemp] at h ⊢
      exact rewriteRetToJmp_mwp hK k hm.2.2.2 hJ hjRet h
  | .jp j _ _ body k, _, J₁, J₂, _, hm, hJ, hjRet, h => by
    dsimp only [LcMonoCode.maxId, rewriteRetToJmp, MWp] at hm h ⊢
    simp only [Nat.max_lt] at hm
    intro Jj0 hcl
    have hne : j ≠ jRet := by omega
    have hjRet' : (J₂.set j Jj0) jRet = Jj := by simp [PJEnv.set, hne.symm, hjRet]
    have hJ' : ∀ i, i < jRet → ∀ vs, (J₁.set j Jj0) i vs → (J₂.set j Jj0) i vs := by
      intro i hi vs hJi
      dsimp only [PJEnv.set] at hJi ⊢
      by_cases hij : i = j
      · simp [hij] at hJi ⊢; exact hJi
      · simp only [hij, ↓reduceIte] at hJi ⊢; exact hJ i hi vs hJi
    refine rewriteRetToJmp_mwp hK k hm.2.2.2 hJ' hjRet' (h Jj0 fun as hlen hb => ?_)
    exact hcl as hlen (rewriteRetToJmp_mwp hK body hm.2.2.1 hJ' hjRet' hb)
  | .jmp j as, _, _, _, ρ, hm, hJ, _, h => by
    dsimp only [LcMonoCode.maxId, rewriteRetToJmp, MWp] at hm h ⊢
    simp only [Nat.max_lt] at hm
    cases has : ρ.evalArgs as with
    | none => rw [has] at h; exact False.elim h
    | some vs => rw [has] at h; exact hJ j hm.1 vs h
  | .cases x _ alts, _, _, _, ρ, hm, hJ, hjRet, h => by
    dsimp only [LcMonoCode.maxId, rewriteRetToJmp, MWp] at hm h ⊢
    simp only [Nat.max_lt] at hm
    cases hrx : ρ x with
    | none => rw [hrx] at h; exact False.elim h
    | some xv =>
      rw [hrx] at h; dsimp only at h ⊢
      cases htag : xv.tag? with
      | none => rw [htag] at h; exact False.elim h
      | some tag =>
        rw [htag] at h; dsimp only at h ⊢
        exact rewriteRetToJmpCtorAlts_mwp hK xv tag alts hm.2 hJ hjRet
          (rewriteRetToJmpDfltAlts_mwp hK alts hm.2 hJ hjRet) h
  | .ret a, _, _, _, ρ, _, _, hjRet, h => by
    dsimp only [rewriteRetToJmp, MWp, PValEnv.evalArgs] at h ⊢
    cases ha : ρ.evalArg a with
    | none => rw [ha] at h; exact False.elim h
    | some v => rw [ha] at h; dsimp only; rw [hjRet]; exact hK v h
  | .unreach _, _, _, _, _, _, _, _, h => h

private theorem rewriteRetToJmpCtorAlts_mwp {ar : PArity} {Δ : PEnv} {jRet : Nat}
    {Jj : List PVal → Prop} {Q : PPost} {X : PXPost} {K : PPost}
    (hK : ∀ r, K r → Jj [r]) (xv : PVal) (tag : Nat) :
    ∀ (alts : List LcMonoAlt) {F : MFEnv} {J₁ J₂ : PJEnv} {ρ : PValEnv} {kD₁ kD₂ : Prop},
      LcMonoAlt.maxIdList alts < jRet →
      (∀ i, i < jRet → ∀ vs, J₁ i vs → J₂ i vs) →
      J₂ jRet = Jj →
      (kD₁ → kD₂) →
      MWpCtorAlts ar Δ F J₁ ρ K X xv tag alts kD₁ →
      MWpCtorAlts ar Δ F J₂ ρ Q X xv tag (rewriteRetToJmpAlts jRet alts) kD₂
  | [], _, _, _, _, _, _, _, _, _, hkD, h => hkD h
  | .alt layout ps b :: rest, _, _, _, ρ, _, _, hm, hJ, hjRet, hkD, h => by
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, rewriteRetToJmpAlts, MWpCtorAlts] at hm h ⊢
    simp only [Nat.max_lt] at hm
    by_cases hci : layout.ctor.cidx = tag
    · rw [ite_eq_left hci] at h ⊢
      cases hbp : bindAltParams ρ xv layout.ctor layout.fields ps with
      | none => rw [hbp] at h; exact False.elim h
      | some _ => rw [hbp] at h; exact rewriteRetToJmp_mwp hK b hm.1.2 hJ hjRet h
    · rw [ite_eq_right hci] at h ⊢
      exact rewriteRetToJmpCtorAlts_mwp hK xv tag rest hm.2 hJ hjRet hkD h
  | .dflt _ :: rest, _, _, _, _, _, _, hm, hJ, hjRet, hkD, h => by
    dsimp only [LcMonoAlt.maxIdList, rewriteRetToJmpAlts, MWpCtorAlts] at hm h ⊢
    simp only [Nat.max_lt] at hm
    exact rewriteRetToJmpCtorAlts_mwp hK xv tag rest hm.2 hJ hjRet hkD h

private theorem rewriteRetToJmpDfltAlts_mwp {ar : PArity} {Δ : PEnv} {jRet : Nat}
    {Jj : List PVal → Prop} {Q : PPost} {X : PXPost} {K : PPost}
    (hK : ∀ r, K r → Jj [r]) :
    ∀ (alts : List LcMonoAlt) {F : MFEnv} {J₁ J₂ : PJEnv} {ρ : PValEnv},
      LcMonoAlt.maxIdList alts < jRet →
      (∀ i, i < jRet → ∀ vs, J₁ i vs → J₂ i vs) →
      J₂ jRet = Jj →
      MWpDfltAlts ar Δ F J₁ ρ K X alts →
      MWpDfltAlts ar Δ F J₂ ρ Q X (rewriteRetToJmpAlts jRet alts)
  | [], _, _, _, _, _, _, _, h => False.elim h
  | .dflt b :: _, _, _, _, _, hm, hJ, hjRet, h => by
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, rewriteRetToJmpAlts, MWpDfltAlts] at hm h ⊢
    simp only [Nat.max_lt] at hm
    exact rewriteRetToJmp_mwp hK b hm.1 hJ hjRet h
  | .alt _ _ _ :: rest, _, _, _, _, hm, hJ, hjRet, h => by
    dsimp only [LcMonoAlt.maxIdList, rewriteRetToJmpAlts, MWpDfltAlts] at hm h ⊢
    simp only [Nat.max_lt] at hm
    exact rewriteRetToJmpDfltAlts_mwp hK rest hm.2 hJ hjRet h
end

private theorem argsFreeVars_lt_of_maxId_lt :
    ∀ (as : List LcArg) {offset u : Nat},
      argsMaxId as < offset → u ∈ argsFreeVars as → u < offset
  | [], _, _, _, hu => nomatch hu
  | a :: as, offset, u, hm, hu => by
    dsimp only [argsMaxId, argsFreeVars] at hm hu
    simp only [Nat.max_lt] at hm
    rcases List.mem_append.mp hu with ha | has
    · cases a with
      | erased => nomatch ha
      | var z => rcases List.mem_singleton.mp ha with rfl; exact hm.1
    · exact argsFreeVars_lt_of_maxId_lt as hm.2 has

private theorem bindCallArgs_mwp {ar : PArity} {Δ : PEnv} {J : PJEnv} {Q : PPost} {X : PXPost}
    {offset : Nat} :
    ∀ (ps : List LcParam) (args : List LcArg) (vs : List PVal) (F : MFEnv) (ρ : PValEnv)
      (inner : LcMonoCode),
      args.length = ps.length →
      argsMaxId args < offset →
      ρ.evalArgs args = some vs →
      MWp ar Δ (F.eraseList (paramIds (shiftParams offset ps))) J
        (ρ.bindAll (shiftParams offset ps) vs) Q X inner →
      MWp ar Δ F J ρ Q X (bindCallArgs (shiftParams offset ps) args inner)
  | [], [], _, _, _, inner, _, _, _, hinner => hinner
  | p :: ps, a :: as, _, F, ρ, inner, hlen, hmax, hev, hinner => by
    dsimp only [argsMaxId] at hmax; simp only [Nat.max_lt] at hmax
    dsimp only [PValEnv.evalArgs] at hev
    cases h1 : ρ.evalArg a <;> cases h2 : ρ.evalArgs as <;> simp [h1, h2] at hev
    rename_i va vas; subst hev
    dsimp only [shiftParams, List.map, bindCallArgs, MWp, shiftParam, paramIds,
      MFEnv.eraseList, PValEnv.bindAll] at hinner ⊢
    have h2' : (ρ.set (p.id + offset) va).evalArgs as = some vas := by
      rw [evalArgs_agree (ρ₂ := ρ) as (fun u hu => by
        have huLt := argsFreeVars_lt_of_maxId_lt as hmax.2 hu
        have hne : u ≠ p.id + offset := by omega
        dsimp only [PValEnv.set]; exact ite_eq_right hne)]
      exact h2
    have hrec := bindCallArgs_mwp ps as vas (F.erase (p.id + offset)) (ρ.set (p.id + offset) va)
      inner (Nat.succ.inj hlen) hmax.2 h2' hinner
    cases a with
    | erased =>
      dsimp only [PValEnv.evalArg] at h1; injection h1 with h'; subst h'; exact hrec
    | var y =>
      dsimp only [PValEnv.evalArg, argToCopyVal, MVal.wp] at h1 ⊢; rw [h1]; exact hrec

private theorem spliceInlinedCall_mwp {ar : PArity} {Δ : PEnv} {F F_def : MFEnv} {J : PJEnv}
    {ρ ρ_def : PValEnv} {Q : PPost} {X : PXPost}
    {x : Nat} {ty : LcTy} {ps : List LcParam} {body : LcMonoCode}
    {args : List LcArg} {vs : List PVal} {offset : Nat} {k' : LcMonoCode}
    (hpos : 0 < offset) (hps : maxParamId ps < offset)
    (hbody : body.maxId < offset) (hargs : argsMaxId args < offset) (hk : k'.maxId < offset)
    (hlenArgs : args.length = ps.length) (hlenVs : vs.length = ps.length)
    (hev : ρ.evalArgs args = some vs)
    (hF_agree : ∀ u ∈ eraseNats body.freeVars (paramIds ps), MFOptLe (F_def u) (F u))
    (hρ_agree : ∀ u ∈ eraseNats body.freeVars (paramIds ps), ρ u = ρ_def u)
    (hCallee : MWp ar Δ (F_def.eraseList (paramIds ps)) PJEnv.empty
      (ρ_def.bindAll ps vs)
      (fun r => MWp ar Δ (F.erase x) J (ρ.set x r) Q X k') X body) :
    MWp ar Δ F J ρ Q X (spliceInlinedCall x ty ps body args offset k') := by
  have hbodyFrm : MWp ar Δ (F.eraseList (paramIds ps)) PJEnv.empty
      (ρ.bindAll ps vs)
      (fun r => MWp ar Δ (F.erase x) J (ρ.set x r) Q X k') X body :=
    MWp_frame_conseq (PEnv.le_refl Δ) body (fun _ _ => rfl)
      (fun u hu => by
        by_cases hm : u ∈ paramIds ps
        · rw [MFEnv.eraseList_eq_none_of_mem _ _ hm, MFEnv.eraseList_eq_none_of_mem _ _ hm]; trivial
        · rw [MFEnv.eraseList_eq_of_not_mem _ _ hm, MFEnv.eraseList_eq_of_not_mem _ _ hm]
          exact hF_agree u (mem_eraseNats_of_not_mem hu hm))
      (fun _ _ _ hj => hj)
      (fun u hu => by
        by_cases hm : u ∈ paramIds ps
        · exact PValEnv.bindAll_mem_agree ps vs ρ_def ρ hlenVs hm
        · rw [PValEnv.bindAll_eq_of_not_mem _ ps vs hm, PValEnv.bindAll_eq_of_not_mem _ ps vs hm]
          exact (hρ_agree u (mem_eraseNats_of_not_mem hu hm)).symm)
      (fun _ hr => hr) (fun _ hc => hc) hCallee
  have hsim0 : ShiftEnvSim offset [] [] F PJEnv.empty ρ F PJEnv.empty ρ := {
    pos := hpos
    f_b := fun _ _ hc => by simp at hc
    f_f := fun u _ _ => MFOptLe.refl (F u)
    v_b := fun _ _ hc => by simp at hc
    v_f := fun _ _ _ => rfl
    j_b := fun _ _ hc => by simp at hc
    j_f := fun _ _ _ _ hj => hj
  }
  have hsim1 := shiftEnvSim_bindAll ps vs hlenVs hps hsim0
  rw [List.append_nil] at hsim1
  have hShifted := shiftCode_mwp body hbody hsim1 hbodyFrm
  let jRet := 2 * offset + 1
  have hShiftMax : (shiftCode (paramIds ps) [] offset body).maxId < jRet := by
    have hlt := shiftCode_maxId_lt hpos body (paramIds ps) [] hbody; omega
  dsimp only [spliceInlinedCall, MWp]
  intro Jj hcl
  refine bindCallArgs_mwp ps args vs F ρ
    (rewriteRetToJmp jRet (shiftCode (paramIds ps) [] offset body))
    hlenArgs hargs hev ?_
  exact rewriteRetToJmp_mwp (Jj := Jj)
    (hK := fun r hr => by
      refine hcl [r] rfl ?_
      dsimp only [paramIds, List.map, MFEnv.eraseList, PValEnv.bindAll]
      refine MWp_env_agree (fun _ _ => rfl) (fun j hj vs0 hJ0 => ?_) (fun _ _ => rfl) hr
      have hjLe := freeJps_le_maxId k' hj
      have hne : j ≠ jRet := by omega
      dsimp only [PJEnv.set]; rw [ite_eq_right hne]; exact hJ0)
    (shiftCode (paramIds ps) [] offset body) hShiftMax
    (fun _ _ _ h0 => False.elim h0)
    (by dsimp only [PJEnv.set]; exact ite_eq_left rfl) hShifted

/-! ### 1.2 Syntactic High-Water-Mark Bound & `inline_mwp` Proof -/

@[expose] def CandsBoundOk (offset : Nat) (topCands : List LcMonoDecl)
    (localCands : List LocalInlineCand) : Prop :=
  (∀ d ∈ topCands, maxParamId d.params < offset ∧ d.body.maxId < offset) ∧
  (∀ c ∈ localCands, maxParamId c.params < offset ∧ c.body.maxId < offset)

private theorem candsBoundOk_mono {off1 off2 : Nat} {topCands : List LcMonoDecl}
    {localCands : List LocalInlineCand} (hle : off1 ≤ off2)
    (h : CandsBoundOk off1 topCands localCands) : CandsBoundOk off2 topCands localCands :=
  ⟨fun d hd => ⟨Nat.lt_of_lt_of_le (h.1 d hd).1 hle, Nat.lt_of_lt_of_le (h.1 d hd).2 hle⟩,
   fun c hc => ⟨Nat.lt_of_lt_of_le (h.2 c hc).1 hle, Nat.lt_of_lt_of_le (h.2 c hc).2 hle⟩⟩

private theorem candsBoundOk_evict {offset : Nat} {topCands : List LcMonoDecl}
    {localCands : List LocalInlineCand} (ws : List Nat)
    (h : CandsBoundOk offset topCands localCands) :
    CandsBoundOk offset topCands (evictLocalCands localCands ws) :=
  ⟨h.1, fun c hc => h.2 c (List.mem_filter.mp hc).1⟩

mutual
private theorem inlineStep_bounds {topCands : List LcMonoDecl} :
    ∀ (c : LcMonoCode) (localCands : List LocalInlineCand) (offset : Nat),
      0 < offset → c.maxId < offset → CandsBoundOk offset topCands localCands →
      offset ≤ (inlineStep topCands localCands offset c).2 ∧
        (inlineStep topCands localCands offset c).1.maxId <
          (inlineStep topCands localCands offset c).2
  | .let_ x ty v k, localCands, offset, hpos, hmax, hbnd => by
    dsimp only [LcMonoCode.maxId] at hmax; simp only [Nat.max_lt] at hmax
    have ihk := inlineStep_bounds k (evictLocalCands localCands [x]) offset hpos hmax.2.2
      (candsBoundOk_evict [x] hbnd)
    rcases hStepK : inlineStep topCands (evictLocalCands localCands [x]) offset k with ⟨k', off1⟩
    rw [hStepK] at ihk; dsimp only at ihk
    have hpos1 : 0 < off1 := Nat.lt_of_lt_of_le hpos ihk.1
    have hbnd1 := candsBoundOk_mono ihk.1 hbnd
    have hbase : offset ≤ off1 ∧ (LcMonoCode.let_ x ty v k').maxId < off1 := by
      refine ⟨ihk.1, ?_⟩
      dsimp only [LcMonoCode.maxId]; simp only [Nat.max_lt]
      exact ⟨Nat.lt_of_lt_of_le hmax.1 ihk.1, Nat.lt_of_lt_of_le hmax.2.1 ihk.1, ihk.2⟩
    cases v with
    | fvar f args =>
      dsimp only [inlineStep]; rw [hStepK]; dsimp only
      cases hfind : localCands.find? (fun c => c.id == f && args.length == c.params.length) with
      | none => exact hbase
      | some cand =>
        dsimp only
        rcases hbnd1.2 cand (List.mem_of_find?_eq_some hfind) with ⟨hps, hcb⟩
        dsimp only [LcMonoVal.maxId] at hmax
        have hargs : argsMaxId args < off1 :=
          Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hmax.2.1) ihk.1
        exact ⟨by omega, spliceInlinedCall_maxId_lt hpos1
          (Nat.lt_of_lt_of_le hmax.1 ihk.1) hps hcb hargs ihk.2⟩
    | const g args =>
      dsimp only [inlineStep]; rw [hStepK]; dsimp only
      cases hfind : topCands.find? (fun d => d.name == g && args.length == d.params.length) with
      | none => exact hbase
      | some d =>
        dsimp only
        rcases hbnd1.1 d (List.mem_of_find?_eq_some hfind) with ⟨hps, hdb⟩
        have hargs : argsMaxId args < off1 := Nat.lt_of_lt_of_le hmax.2.1 ihk.1
        exact ⟨by omega, spliceInlinedCall_maxId_lt hpos1
          (Nat.lt_of_lt_of_le hmax.1 ihk.1) hps hdb hargs ihk.2⟩
    | lit _ | erased | copy _ | ctor _ _ | proj _ _ _ | box _ _ | unbox _ =>
      dsimp only [inlineStep]; rw [hStepK]; exact hbase
  | .fun_ f ps rTy body k, localCands, offset, hpos, hmax, hbnd => by
    dsimp only [LcMonoCode.maxId, inlineStep] at hmax ⊢; simp only [Nat.max_lt] at hmax
    have ihb := inlineStep_bounds body (evictLocalCands localCands (paramIds ps)) offset
      hpos hmax.2.2.1 (candsBoundOk_evict (paramIds ps) hbnd)
    rcases hStepB : inlineStep topCands (evictLocalCands localCands (paramIds ps)) offset body
      with ⟨body', off1⟩
    rw [hStepB] at ihb; dsimp only at ihb ⊢
    let base := evictLocalCands localCands [f]
    let candsK :=
      if !ps.isEmpty && !(eraseNats body'.freeVars (paramIds ps)).contains f then
        { id := f, params := ps, body := body' } :: base
      else base
    have hbndK : CandsBoundOk off1 topCands candsK := by
      have h0 := candsBoundOk_evict [f] (candsBoundOk_mono ihb.1 hbnd)
      dsimp only [candsK]
      split
      · refine ⟨h0.1, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hr
        · exact ⟨Nat.lt_of_lt_of_le hmax.2.1 ihb.1, ihb.2⟩
        · exact h0.2 c hr
      · exact h0
    have ihk := inlineStep_bounds k candsK off1 (Nat.lt_of_lt_of_le hpos ihb.1)
      (Nat.lt_of_lt_of_le hmax.2.2.2 ihb.1) hbndK
    rcases hStepK : inlineStep topCands candsK off1 k with ⟨k', off2⟩
    rw [hStepK] at ihk; dsimp only at ihk ⊢
    refine ⟨Nat.le_trans ihb.1 ihk.1, ?_⟩
    simp only [Nat.max_lt]
    exact ⟨by omega, by omega, by omega, ihk.2⟩
  | .jp j ps rTy body k, localCands, offset, hpos, hmax, hbnd => by
    dsimp only [LcMonoCode.maxId, inlineStep] at hmax ⊢; simp only [Nat.max_lt] at hmax
    have ihb := inlineStep_bounds body (evictLocalCands localCands (paramIds ps)) offset
      hpos hmax.2.2.1 (candsBoundOk_evict (paramIds ps) hbnd)
    rcases hStepB : inlineStep topCands (evictLocalCands localCands (paramIds ps)) offset body
      with ⟨body', off1⟩
    rw [hStepB] at ihb; dsimp only at ihb ⊢
    have ihk := inlineStep_bounds k localCands off1 (Nat.lt_of_lt_of_le hpos ihb.1)
      (Nat.lt_of_lt_of_le hmax.2.2.2 ihb.1) (candsBoundOk_mono ihb.1 hbnd)
    rcases hStepK : inlineStep topCands localCands off1 k with ⟨k', off2⟩
    rw [hStepK] at ihk; dsimp only at ihk ⊢
    refine ⟨Nat.le_trans ihb.1 ihk.1, ?_⟩
    simp only [Nat.max_lt]
    exact ⟨by omega, by omega, by omega, ihk.2⟩
  | .jmp _ _, _, offset, _, hmax, _ => ⟨Nat.le_refl offset, hmax⟩
  | .cases x rTy alts, localCands, offset, hpos, hmax, hbnd => by
    dsimp only [LcMonoCode.maxId, inlineStep] at hmax ⊢; simp only [Nat.max_lt] at hmax
    have iha := inlineStepAlts_bounds alts localCands offset hpos hmax.2 hbnd
    rcases hStepA : inlineStepAlts topCands localCands offset alts with ⟨alts', off1⟩
    rw [hStepA] at iha; dsimp only at iha ⊢
    refine ⟨iha.1, ?_⟩
    simp only [Nat.max_lt]
    exact ⟨Nat.lt_of_lt_of_le hmax.1 iha.1, iha.2⟩
  | .ret _, _, offset, _, hmax, _ => ⟨Nat.le_refl offset, hmax⟩
  | .unreach _, _, offset, _, hmax, _ => ⟨Nat.le_refl offset, hmax⟩

private theorem inlineStepAlts_bounds {topCands : List LcMonoDecl} :
    ∀ (alts : List LcMonoAlt) (localCands : List LocalInlineCand) (offset : Nat),
      0 < offset → LcMonoAlt.maxIdList alts < offset → CandsBoundOk offset topCands localCands →
      offset ≤ (inlineStepAlts topCands localCands offset alts).2 ∧
        LcMonoAlt.maxIdList (inlineStepAlts topCands localCands offset alts).1 <
          (inlineStepAlts topCands localCands offset alts).2
  | [], _, offset, _, hmax, _ => ⟨Nat.le_refl offset, hmax⟩
  | .alt layout ps b :: rest, localCands, offset, hpos, hmax, hbnd => by
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, inlineStepAlts] at hmax ⊢
    simp only [Nat.max_lt] at hmax
    have ihb := inlineStep_bounds b (evictLocalCands localCands (paramIds ps)) offset
      hpos hmax.1.2 (candsBoundOk_evict (paramIds ps) hbnd)
    rcases hStepB : inlineStep topCands (evictLocalCands localCands (paramIds ps)) offset b
      with ⟨b', off1⟩
    rw [hStepB] at ihb; dsimp only at ihb ⊢
    have ihr := inlineStepAlts_bounds rest localCands off1 (Nat.lt_of_lt_of_le hpos ihb.1)
      (Nat.lt_of_lt_of_le hmax.2 ihb.1) (candsBoundOk_mono ihb.1 hbnd)
    rcases hStepR : inlineStepAlts topCands localCands off1 rest with ⟨rest', off2⟩
    rw [hStepR] at ihr; dsimp only at ihr ⊢
    refine ⟨Nat.le_trans ihb.1 ihr.1, ?_⟩
    simp only [Nat.max_lt]
    exact ⟨⟨by omega, by omega⟩, ihr.2⟩
  | .dflt b :: rest, localCands, offset, hpos, hmax, hbnd => by
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, inlineStepAlts] at hmax ⊢
    simp only [Nat.max_lt] at hmax
    have ihb := inlineStep_bounds b localCands offset hpos hmax.1 hbnd
    rcases hStepB : inlineStep topCands localCands offset b with ⟨b', off1⟩
    rw [hStepB] at ihb; dsimp only at ihb ⊢
    have ihr := inlineStepAlts_bounds rest localCands off1 (Nat.lt_of_lt_of_le hpos ihb.1)
      (Nat.lt_of_lt_of_le hmax.2 ihb.1) (candsBoundOk_mono ihb.1 hbnd)
    rcases hStepR : inlineStepAlts topCands localCands off1 rest with ⟨rest', off2⟩
    rw [hStepR] at ihr; dsimp only at ihr ⊢
    refine ⟨Nat.le_trans ihb.1 ihr.1, ?_⟩
    simp only [Nat.max_lt]
    exact ⟨by omega, ihr.2⟩
end

@[expose] def LocalCandsOk (ar : PArity) (Δ : PEnv) (offset : Nat)
    (cands : List LocalInlineCand) (F : MFEnv) (ρ : PValEnv) : Prop :=
  ∀ c ∈ cands,
    !c.params.isEmpty = true ∧
    maxParamId c.params < offset ∧
    c.body.maxId < offset ∧
    ∃ Sf, F c.id = some (c.params.length, Sf) ∧
      ∀ vs P E, vs.length = c.params.length → Sf vs P E →
        MWp ar Δ (F.eraseList (paramIds c.params)) PJEnv.empty (ρ.bindAll c.params vs) P E c.body

@[expose] def TopCandsOk (ar : PArity) (Δ : PEnv) (offset : Nat)
    (topCands : List LcMonoDecl) : Prop :=
  ∀ d ∈ topCands,
    isClosedInlineDecl d = true ∧
    maxParamId d.params < offset ∧
    d.body.maxId < offset ∧
    ar d.name = some d.params.length ∧
    ∀ vs Q X, vs.length = d.params.length → Δ d.name vs Q X →
      MWp ar Δ MFEnv.empty PJEnv.empty (PValEnv.empty.bindAll d.params vs) Q X d.body

private theorem candsBoundOk_of_ok {ar : PArity} {Δ : PEnv} {offset : Nat}
    {topCands : List LcMonoDecl} {localCands : List LocalInlineCand} {F : MFEnv} {ρ : PValEnv}
    (htop : TopCandsOk ar Δ offset topCands) (hloc : LocalCandsOk ar Δ offset localCands F ρ) :
    CandsBoundOk offset topCands localCands :=
  ⟨fun d hd => ⟨(htop d hd).2.1, (htop d hd).2.2.1⟩,
   fun c hc => ⟨(hloc c hc).2.1, (hloc c hc).2.2.1⟩⟩

private theorem topCandsOk_mono {ar : PArity} {Δ : PEnv} {off1 off2 : Nat}
    {topCands : List LcMonoDecl} (hle : off1 ≤ off2) (h : TopCandsOk ar Δ off1 topCands) :
    TopCandsOk ar Δ off2 topCands :=
  fun d hd =>
    let ⟨h1, h2, h3, h4, h5⟩ := h d hd
    ⟨h1, Nat.lt_of_lt_of_le h2 hle, Nat.lt_of_lt_of_le h3 hle, h4, h5⟩

private theorem localCandsOk_mono {ar : PArity} {Δ : PEnv} {off1 off2 : Nat}
    {cands : List LocalInlineCand} {F : MFEnv} {ρ : PValEnv}
    (hle : off1 ≤ off2) (h : LocalCandsOk ar Δ off1 cands F ρ) :
    LocalCandsOk ar Δ off2 cands F ρ :=
  fun c hc =>
    let ⟨h1, h2, h3, h4⟩ := h c hc
    ⟨h1, Nat.lt_of_lt_of_le h2 hle, Nat.lt_of_lt_of_le h3 hle, h4⟩

private theorem localCandsOk_evict {ar : PArity} {Δ : PEnv} {offset : Nat}
    {cands : List LocalInlineCand} {ws : List Nat} {F₁ F₂ : MFEnv} {ρ₁ ρ₂ : PValEnv}
    (hF : ∀ u, u ∉ ws → F₂ u = F₁ u)
    (hρ : ∀ u, u ∉ ws → ρ₂ u = ρ₁ u)
    (hok : LocalCandsOk ar Δ offset cands F₁ ρ₁) :
    LocalCandsOk ar Δ offset (evictLocalCands cands ws) F₂ ρ₂ := by
  intro c hc
  dsimp only [evictLocalCands] at hc; rw [List.mem_filter] at hc
  rcases hc with ⟨hcMem, hguard⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard
  have hidNot : c.id ∉ ws := fun hm => by
    rw [List.contains_iff_mem.mpr hm] at hguard; simp at hguard
  have hfvNot : ∀ u ∈ eraseNats c.body.freeVars (paramIds c.params), u ∉ ws := fun u hu hm => by
    have hany : (eraseNats c.body.freeVars (paramIds c.params)).any (ws.contains ·) = true :=
      List.any_eq_true.mpr ⟨u, hu, List.contains_iff_mem.mpr hm⟩
    rw [hany] at hguard; simp at hguard
  rcases hok c hcMem with ⟨hne, hps, hbm, Sf, hFSf, hbody⟩
  refine ⟨hne, hps, hbm, Sf, by rw [hF c.id hidNot, hFSf], fun vs P E hlen hSf => ?_⟩
  refine MWp_env_agree (fun u hu => ?_) (fun _ _ _ hj => hj) (fun u hu => ?_)
    (hbody vs P E hlen hSf)
  · by_cases hm : u ∈ paramIds c.params
    · rw [MFEnv.eraseList_eq_none_of_mem _ _ hm, MFEnv.eraseList_eq_none_of_mem _ _ hm]
    · rw [MFEnv.eraseList_eq_of_not_mem _ _ hm, MFEnv.eraseList_eq_of_not_mem _ _ hm]
      exact (hF u (hfvNot u (mem_eraseNats_of_not_mem hu hm))).symm
  · by_cases hm : u ∈ paramIds c.params
    · exact PValEnv.bindAll_mem_agree c.params vs ρ₁ ρ₂ hlen hm
    · rw [PValEnv.bindAll_eq_of_not_mem _ c.params vs hm,
          PValEnv.bindAll_eq_of_not_mem _ c.params vs hm]
      exact (hρ u (hfvNot u (mem_eraseNats_of_not_mem hu hm))).symm

private theorem evalArgs_len_helper {ρ : PValEnv} :
    ∀ (as : List LcArg) (vs : List PVal), ρ.evalArgs as = some vs → vs.length = as.length
  | [], vs, h => by dsimp only [PValEnv.evalArgs] at h; injection h with h'; subst h'; rfl
  | a :: as, _, h => by
    dsimp only [PValEnv.evalArgs] at h
    cases ha : ρ.evalArg a <;> cases hr : ρ.evalArgs as <;> simp [ha, hr] at h
    subst h; simp [evalArgs_len_helper as _ hr]

mutual
/-- General `MWp` preservation theorem for `inlineStep` (`<= std3`). -/
theorem inlineStep_mwp {ar : PArity} {Δ : PEnv} {topCands : List LcMonoDecl} :
    ∀ (c : LcMonoCode) {localCands : List LocalInlineCand} {offset : Nat}
      {F : MFEnv} {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
      0 < offset → c.maxId < offset →
      TopCandsOk ar Δ offset topCands →
      LocalCandsOk ar Δ offset localCands F ρ →
      MWp ar Δ F J ρ Q X c →
      MWp ar Δ F J ρ Q X (inlineStep topCands localCands offset c).1
  | .let_ x ty v k, localCands, offset, F, J, ρ, Q, X, hpos, hmax, htop, hloc, h => by
    dsimp only [LcMonoCode.maxId] at hmax; simp only [Nat.max_lt] at hmax
    have hbndK := inlineStep_bounds k (evictLocalCands localCands [x]) offset hpos hmax.2.2
      (candsBoundOk_evict [x] (candsBoundOk_of_ok htop hloc))
    rcases hStepK : inlineStep topCands (evictLocalCands localCands [x]) offset k with ⟨k', off1⟩
    rw [hStepK] at hbndK; dsimp only at hbndK
    have hoff1Pos : 0 < off1 := Nat.lt_of_lt_of_le hpos hbndK.1
    have hkImp : ∀ r, MWp ar Δ (F.erase x) J (ρ.set x r) Q X k →
        MWp ar Δ (F.erase x) J (ρ.set x r) Q X k' := fun r hr => by
      have hlocK : LocalCandsOk ar Δ offset (evictLocalCands localCands [x])
          (F.erase x) (ρ.set x r) :=
        localCandsOk_evict
          (fun u hu => by
            have hne : u ≠ x := fun he => hu (List.mem_singleton.mpr he)
            simp [MFEnv.erase, hne])
          (fun u hu => by
            have hne : u ≠ x := fun he => hu (List.mem_singleton.mpr he)
            simp [PValEnv.set, hne])
          hloc
      have h0 := inlineStep_mwp k hpos hmax.2.2 htop hlocK hr
      rw [hStepK] at h0; exact h0
    have hDefault : MWp ar Δ F J ρ Q X (.let_ x ty v k') :=
      MVal.wp_frame_conseq (fun _ _ => rfl) (PEnv.le_refl Δ)
        (fun f _ => MFOptLe.refl (F f)) (fun _ _ => rfl) hkImp (fun _ hc => hc) h
    cases v with
    | fvar f args =>
      dsimp only [inlineStep]; rw [hStepK]; dsimp only
      cases hfind : localCands.find? (fun c => c.id == f && args.length == c.params.length) with
      | none => exact hDefault
      | some cand =>
        dsimp only
        have hcMem := List.mem_of_find?_eq_some hfind
        have hcPred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hcPred
        rcases hcPred with ⟨rfl, hlenArgs⟩
        rcases localCandsOk_mono hbndK.1 hloc cand hcMem with
          ⟨_, hpsLt, hbodyLt, Sf, hFSf, hCandBody⟩
        dsimp only [LcMonoVal.maxId] at hmax
        have hargsLt : argsMaxId args < off1 :=
          Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hmax.2.1) hbndK.1
        dsimp only [MWp, MVal.wp] at h
        cases hev : ρ.evalArgs args with
        | none => rw [hev] at h; exact False.elim h
        | some vs =>
          rw [hev, hFSf] at h; dsimp only at h
          have hvsEq : vs.length = cand.params.length :=
            (evalArgs_len_helper args vs hev).trans hlenArgs
          by_cases hbad : cand.params.length = 0 ∨ vs.length < cand.params.length
          · rw [ite_eq_left hbad] at h; exact False.elim h
          · rw [ite_eq_right hbad, ite_eq_left hvsEq] at h
            rcases h with ⟨P, E, hSf, hP, hE⟩
            have hcb := MWp_conseq (PEnv.le_refl Δ) (MFEnv.le_refl _) (PJEnv.le_refl _)
              (fun r hr => hkImp r (hP r hr)) hE (hCandBody vs P E hvsEq hSf)
            exact spliceInlinedCall_mwp hoff1Pos hpsLt hbodyLt hargsLt hbndK.2
              hlenArgs hvsEq hev (fun u _ => MFOptLe.refl (F u)) (fun _ _ => rfl) hcb
    | const g args =>
      dsimp only [inlineStep]; rw [hStepK]; dsimp only
      cases hfind : topCands.find? (fun d => d.name == g && args.length == d.params.length) with
      | none => exact hDefault
      | some d =>
        dsimp only
        have hdMem := List.mem_of_find?_eq_some hfind
        have hdPred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hdPred
        rcases hdPred with ⟨rfl, hlenArgs⟩
        rcases topCandsOk_mono hbndK.1 htop d hdMem with
          ⟨hclosed, hpsLt, hbodyLt, harD, hDeclBody⟩
        dsimp only [isClosedInlineDecl] at hclosed
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hclosed
        rcases hclosed with ⟨⟨⟨⟨⟨_, _⟩, hnotPrim⟩, hnotOob⟩, hfvEmpty⟩, _⟩
        have hargsLt : argsMaxId args < off1 := Nat.lt_of_lt_of_le hmax.2.1 hbndK.1
        dsimp only [MWp, MVal.wp] at h
        cases hev : ρ.evalArgs args with
        | none => rw [hev] at h; exact False.elim h
        | some vs =>
          rw [hev] at h; dsimp only at h
          have hvsEq : vs.length = d.params.length :=
            (evalArgs_len_helper args vs hev).trans hlenArgs
          rw [hnotOob] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          rw [hnotPrim] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          rw [harD] at h; dsimp only at h
          have hnotLt : ¬ (vs.length < d.params.length) := by omega
          rw [ite_eq_right hnotLt, ite_eq_left hvsEq] at h
          rcases h with ⟨P, E, hcall, hP, hE⟩
          have hEmptyErase : MFEnv.empty.eraseList (paramIds d.params) = MFEnv.empty := by
            funext i
            by_cases hi : i ∈ paramIds d.params
            · exact MFEnv.eraseList_eq_none_of_mem _ _ hi
            · exact MFEnv.eraseList_eq_of_not_mem _ _ hi
          have hdb0 := MWp_conseq (PEnv.le_refl Δ) (MFEnv.le_refl _) (PJEnv.le_refl _)
            (fun r hr => hkImp r (hP r hr)) hE (hDeclBody vs P E hvsEq hcall)
          rw [← hEmptyErase] at hdb0
          have hfvNil : eraseNats d.body.freeVars (paramIds d.params) = [] :=
            List.isEmpty_iff.mp hfvEmpty
          exact spliceInlinedCall_mwp (F_def := MFEnv.empty) (ρ_def := PValEnv.empty)
            hoff1Pos hpsLt hbodyLt hargsLt hbndK.2 hlenArgs hvsEq hev
            (fun u hu => by rw [hfvNil] at hu; nomatch hu)
            (fun u hu => by rw [hfvNil] at hu; nomatch hu) hdb0
    | lit _ | erased | copy _ | ctor _ _ | proj _ _ _ | box _ _ | unbox _ =>
      dsimp only [inlineStep]; rw [hStepK]; exact hDefault
  | .fun_ f ps rTy body k, localCands, offset, F, J, ρ, Q, X, hpos, hmax, htop, hloc, h => by
    dsimp only [LcMonoCode.maxId, inlineStep, MWp] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    by_cases hemp : ps.isEmpty = true
    · rw [ite_eq_left hemp] at h; exact False.elim h
    · rw [ite_eq_right hemp] at h
      have hbndB := inlineStep_bounds body (evictLocalCands localCands (paramIds ps)) offset
        hpos hmax.2.2.1 (candsBoundOk_evict (paramIds ps) (candsBoundOk_of_ok htop hloc))
      rcases hStepB : inlineStep topCands (evictLocalCands localCands (paramIds ps)) offset body
        with ⟨body', off1⟩
      rw [hStepB] at hbndB; dsimp only at hbndB ⊢
      rw [ite_eq_right hemp]
      let Sf' : PSpec := fun as P E =>
        as.length = ps.length ∧
        MWp ar Δ (F.eraseList (paramIds ps)) PJEnv.empty (ρ.bindAll ps as) P E body'
      have hk1 : MWp ar Δ (F.set f (ps.length, Sf')) J (valEnvErase ρ f) Q X k := by
        refine MWp_conseq (PEnv.le_refl Δ) ?_ (PJEnv.le_refl J)
          (fun _ hr => hr) (fun _ hc => hc) h
        intro u; dsimp only [MFEnv.set]
        by_cases huf : u = f
        · subst huf; simp only [↓reduceIte, MFOptLe, true_and]
          intro as P E ⟨hlen, hb⟩
          have hlocB : LocalCandsOk ar Δ offset (evictLocalCands localCands (paramIds ps))
              (F.eraseList (paramIds ps)) (ρ.bindAll ps as) :=
            localCandsOk_evict
              (fun z hz => MFEnv.eraseList_eq_of_not_mem F _ hz)
              (fun z hz => PValEnv.bindAll_eq_of_not_mem ρ ps as hz) hloc
          have hb' := inlineStep_mwp body hpos hmax.2.2.1 htop hlocB hb
          rw [hStepB] at hb'; exact ⟨hlen, hb'⟩
        · simp only [huf, ↓reduceIte]; exact MFOptLe.refl (F u)
      let baseK := evictLocalCands localCands [f]
      let candsK :=
        if !ps.isEmpty && !(eraseNats body'.freeVars (paramIds ps)).contains f then
          { id := f, params := ps, body := body' } :: baseK
        else baseK
      have hlocBase : LocalCandsOk ar Δ off1 baseK (F.set f (ps.length, Sf')) (valEnvErase ρ f) :=
        localCandsOk_evict
          (fun u hu => by
            have hne : u ≠ f := fun he => hu (List.mem_singleton.mpr he)
            simp [MFEnv.set, hne])
          (fun u hu => by
            have hne : u ≠ f := fun he => hu (List.mem_singleton.mpr he)
            simp [valEnvErase, hne])
          (localCandsOk_mono hbndB.1 hloc)
      have hlocK : LocalCandsOk ar Δ off1 candsK (F.set f (ps.length, Sf')) (valEnvErase ρ f) := by
        dsimp only [candsK]
        by_cases hguard :
            (!ps.isEmpty && !(eraseNats body'.freeVars (paramIds ps)).contains f) = true
        · rw [ite_eq_left hguard]
          have hguard' := hguard
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard'
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hr
          · refine ⟨by simp [hguard'.1], Nat.lt_of_lt_of_le hmax.2.1 hbndB.1, hbndB.2, Sf',
              by simp [MFEnv.set], fun vs P E hlen hSf' => ?_⟩
            refine MWp_env_agree (fun u hu => ?_) (fun _ _ _ hj => hj) (fun u hu => ?_) hSf'.2
            · by_cases hm : u ∈ paramIds ps
              · rw [MFEnv.eraseList_eq_none_of_mem _ _ hm, MFEnv.eraseList_eq_none_of_mem _ _ hm]
              · rw [MFEnv.eraseList_eq_of_not_mem _ _ hm, MFEnv.eraseList_eq_of_not_mem _ _ hm]
                have hne : u ≠ f := fun he => by
                  rw [List.contains_iff_mem.mpr (he ▸ mem_eraseNats_of_not_mem hu hm)] at hguard'
                  exact Bool.noConfusion hguard'.2
                simp [MFEnv.set, hne]
            · by_cases hm : u ∈ paramIds ps
              · exact PValEnv.bindAll_mem_agree ps vs ρ (valEnvErase ρ f) hlen hm
              · rw [PValEnv.bindAll_eq_of_not_mem _ ps vs hm,
                    PValEnv.bindAll_eq_of_not_mem _ ps vs hm]
                have hne : u ≠ f := fun he => by
                  rw [List.contains_iff_mem.mpr (he ▸ mem_eraseNats_of_not_mem hu hm)] at hguard'
                  exact Bool.noConfusion hguard'.2
                simp [valEnvErase, hne]
          · exact hlocBase c hr
        · rw [ite_eq_right hguard]; exact hlocBase
      exact inlineStep_mwp k (Nat.lt_of_lt_of_le hpos hbndB.1)
        (Nat.lt_of_lt_of_le hmax.2.2.2 hbndB.1) (topCandsOk_mono hbndB.1 htop) hlocK hk1
  | .jp j ps rTy body k, localCands, offset, F, J, ρ, Q, X, hpos, hmax, htop, hloc, h => by
    dsimp only [LcMonoCode.maxId, inlineStep, MWp] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    have hbndB := inlineStep_bounds body (evictLocalCands localCands (paramIds ps)) offset
      hpos hmax.2.2.1 (candsBoundOk_evict (paramIds ps) (candsBoundOk_of_ok htop hloc))
    rcases hStepB : inlineStep topCands (evictLocalCands localCands (paramIds ps)) offset body
      with ⟨body', off1⟩
    rw [hStepB] at hbndB; dsimp only at hbndB ⊢
    intro Jj hcl
    have hk := h Jj fun as hlen hb => hcl as hlen (by
      have hlocB : LocalCandsOk ar Δ offset (evictLocalCands localCands (paramIds ps))
          (F.eraseList (paramIds ps)) (ρ.bindAll ps as) :=
        localCandsOk_evict
          (fun z hz => MFEnv.eraseList_eq_of_not_mem F _ hz)
          (fun z hz => PValEnv.bindAll_eq_of_not_mem ρ ps as hz) hloc
      have hb' := inlineStep_mwp body hpos hmax.2.2.1 htop hlocB hb
      rw [hStepB] at hb'; exact hb')
    exact inlineStep_mwp k (Nat.lt_of_lt_of_le hpos hbndB.1)
      (Nat.lt_of_lt_of_le hmax.2.2.2 hbndB.1) (topCandsOk_mono hbndB.1 htop)
      (localCandsOk_mono hbndB.1 hloc) hk
  | .jmp _ _, _, _, _, _, _, _, _, _, _, _, _, h => h
  | .cases x rTy alts, localCands, offset, F, J, ρ, Q, X, hpos, hmax, htop, hloc, h => by
    dsimp only [LcMonoCode.maxId, inlineStep, MWp] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    cases hrx : ρ x with
    | none => rw [hrx] at h; exact False.elim h
    | some xv =>
      rw [hrx] at h; dsimp only at h ⊢
      cases htag : xv.tag? with
      | none => rw [htag] at h; exact False.elim h
      | some tag =>
        rw [htag] at h; dsimp only at h ⊢
        exact inlineStepCtorAlts_mwp xv tag alts hpos hmax.2 htop hloc
          (inlineStepDfltAlts_mwp alts hpos hmax.2 htop hloc) h
  | .ret _, _, _, _, _, _, _, _, _, _, _, _, h => h
  | .unreach _, _, _, _, _, _, _, _, _, _, _, _, h => h

theorem inlineStepCtorAlts_mwp {ar : PArity} {Δ : PEnv} {topCands : List LcMonoDecl}
    (xv : PVal) (tag : Nat) :
    ∀ (alts : List LcMonoAlt) {localCands : List LocalInlineCand} {offset : Nat}
      {F : MFEnv} {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost} {kD₁ kD₂ : Prop},
      0 < offset → LcMonoAlt.maxIdList alts < offset →
      TopCandsOk ar Δ offset topCands →
      LocalCandsOk ar Δ offset localCands F ρ →
      (kD₁ → kD₂) →
      MWpCtorAlts ar Δ F J ρ Q X xv tag alts kD₁ →
      MWpCtorAlts ar Δ F J ρ Q X xv tag (inlineStepAlts topCands localCands offset alts).1 kD₂
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, hkD, h => hkD h
  | .alt layout ps b :: rest, localCands, offset, F, J, ρ, Q, X, _, _,
    hpos, hmax, htop, hloc, hkD, h => by
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, inlineStepAlts, MWpCtorAlts] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    have hbndB := inlineStep_bounds b (evictLocalCands localCands (paramIds ps)) offset
      hpos hmax.1.2 (candsBoundOk_evict (paramIds ps) (candsBoundOk_of_ok htop hloc))
    rcases hStepB : inlineStep topCands (evictLocalCands localCands (paramIds ps)) offset b
      with ⟨b', off1⟩
    rw [hStepB] at hbndB; dsimp only at hbndB ⊢
    rcases hStepR : inlineStepAlts topCands localCands off1 rest with ⟨rest', off2⟩
    dsimp only [MWpCtorAlts]
    by_cases hci : layout.ctor.cidx = tag
    · rw [ite_eq_left hci] at h ⊢
      dsimp only [bindAltParams] at h ⊢
      cases hfs : evalAltFields layout.ctor xv layout.fields with
      | none => rw [hfs] at h; exact False.elim h
      | some fvs =>
        rw [hfs] at h; dsimp only at h ⊢
        by_cases hlen : (fvs.length == ps.length) = true
        · rw [ite_eq_left hlen] at h ⊢
          have hlocB : LocalCandsOk ar Δ offset (evictLocalCands localCands (paramIds ps))
              (F.eraseList (paramIds ps)) (ρ.bindAll ps fvs) :=
            localCandsOk_evict
              (fun z hz => MFEnv.eraseList_eq_of_not_mem F _ hz)
              (fun z hz => PValEnv.bindAll_eq_of_not_mem ρ ps fvs hz) hloc
          have hb' := inlineStep_mwp b hpos hmax.1.2 htop hlocB h
          rw [hStepB] at hb'; exact hb'
        · rw [ite_eq_right hlen] at h; exact False.elim h
    · rw [ite_eq_right hci] at h ⊢
      have hr := inlineStepCtorAlts_mwp xv tag rest (Nat.lt_of_lt_of_le hpos hbndB.1)
        (Nat.lt_of_lt_of_le hmax.2 hbndB.1) (topCandsOk_mono hbndB.1 htop)
        (localCandsOk_mono hbndB.1 hloc) hkD h
      rw [hStepR] at hr; exact hr
  | .dflt b :: rest, localCands, offset, F, J, ρ, Q, X, _, _,
    hpos, hmax, htop, hloc, hkD, h => by
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, inlineStepAlts, MWpCtorAlts] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    have hbndB := inlineStep_bounds b localCands offset hpos hmax.1
      (candsBoundOk_of_ok htop hloc)
    rcases hStepB : inlineStep topCands localCands offset b with ⟨b', off1⟩
    rw [hStepB] at hbndB; dsimp only at hbndB ⊢
    rcases hStepR : inlineStepAlts topCands localCands off1 rest with ⟨rest', off2⟩
    dsimp only [MWpCtorAlts]
    have hr := inlineStepCtorAlts_mwp xv tag rest (Nat.lt_of_lt_of_le hpos hbndB.1)
      (Nat.lt_of_lt_of_le hmax.2 hbndB.1) (topCandsOk_mono hbndB.1 htop)
      (localCandsOk_mono hbndB.1 hloc) hkD h
    rw [hStepR] at hr; exact hr

theorem inlineStepDfltAlts_mwp {ar : PArity} {Δ : PEnv} {topCands : List LcMonoDecl} :
    ∀ (alts : List LcMonoAlt) {localCands : List LocalInlineCand} {offset : Nat}
      {F : MFEnv} {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost},
      0 < offset → LcMonoAlt.maxIdList alts < offset →
      TopCandsOk ar Δ offset topCands →
      LocalCandsOk ar Δ offset localCands F ρ →
      MWpDfltAlts ar Δ F J ρ Q X alts →
      MWpDfltAlts ar Δ F J ρ Q X (inlineStepAlts topCands localCands offset alts).1
  | [], _, _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | .dflt b :: rest, localCands, offset, F, J, ρ, Q, X, hpos, hmax, htop, hloc, h => by
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, inlineStepAlts, MWpDfltAlts] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    rcases hStepB : inlineStep topCands localCands offset b with ⟨b', off1⟩
    rcases hStepR : inlineStepAlts topCands localCands off1 rest with ⟨rest', off2⟩
    dsimp only [MWpDfltAlts]
    have hb' := inlineStep_mwp b hpos hmax.1 htop hloc h
    rw [hStepB] at hb'; exact hb'
  | .alt _ ps b :: rest, localCands, offset, F, J, ρ, Q, X, hpos, hmax, htop, hloc, h => by
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, inlineStepAlts, MWpDfltAlts] at hmax h ⊢
    simp only [Nat.max_lt] at hmax
    have hbndB := inlineStep_bounds b (evictLocalCands localCands (paramIds ps)) offset
      hpos hmax.1.2 (candsBoundOk_evict (paramIds ps) (candsBoundOk_of_ok htop hloc))
    rcases hStepB : inlineStep topCands (evictLocalCands localCands (paramIds ps)) offset b
      with ⟨b', off1⟩
    rw [hStepB] at hbndB; dsimp only at hbndB ⊢
    rcases hStepR : inlineStepAlts topCands localCands off1 rest with ⟨rest', off2⟩
    dsimp only [MWpDfltAlts]
    have hr := inlineStepDfltAlts_mwp rest (Nat.lt_of_lt_of_le hpos hbndB.1)
      (Nat.lt_of_lt_of_le hmax.2 hbndB.1) (topCandsOk_mono hbndB.1 htop)
      (localCandsOk_mono hbndB.1 hloc) h
    rw [hStepR] at hr; exact hr
end

/-- Standalone `inline` weakest-precondition soundness (`<= std3`). -/
theorem inline_mwp {ar : PArity} {Δ : PEnv} {F : MFEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {c : LcMonoCode}
    (h : MWp ar Δ F J ρ Q X c) :
    MWp ar Δ F J ρ Q X (inline c) :=
  inlineStep_mwp c (by omega) (Nat.lt_succ_self c.maxId)
    (fun _ hd => nomatch hd) (fun _ hc => nomatch hc) h

private theorem decl_le_mod_maxId :
    ∀ (ds : List LcMonoDecl) (acc : Nat) {d : LcMonoDecl},
      d ∈ ds → d.maxId ≤ ds.foldl (fun a x => Nat.max a x.maxId) acc
  | [], _, _, h => nomatch h
  | hd :: tl, acc, d, h => by
    dsimp only [List.foldl]
    rcases List.mem_cons.mp h with rfl | htl
    · have hmono : ∀ (l : List LcMonoDecl) (init : Nat),
          init ≤ l.foldl (fun a x => Nat.max a x.maxId) init := by
        intro l; induction l with
        | nil => intro _; exact Nat.le_refl _
        | cons x xs ih =>
          intro init; exact Nat.le_trans (Nat.le_max_left ..) (ih _)
      exact Nat.le_trans (Nat.le_max_right ..) (hmono tl _)
    · exact decl_le_mod_maxId tl _ htl

private theorem inlineMod_arityOf (m : LcMonoModule) :
    (inlineMod m).arityOf = m.arityOf := by
  funext f
  dsimp only [inlineMod, LcMonoModule.arityOf]
  let fn : LcMonoDecl → LcMonoCode := fun d =>
    (inlineStep (m.decls.filter isClosedInlineDecl) [] (m.maxId + 1) d.body).1
  let extRes := (m.externs.find? (·.name == f)).map (·.params.length)
  have hmap : ∀ (ds : List LcMonoDecl),
      (match (ds.map fun d => { d with body := fn d }).find? (·.name == f) with
       | some d => some d.params.length
       | none => extRes) =
      (match ds.find? (·.name == f) with
       | some d => some d.params.length
       | none => extRes) := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d tl ih =>
      dsimp only [List.map, List.find?]
      cases d.name == f with
      | true => rfl
      | false => exact ih
  exact hmap m.decls

private theorem find_decl_nodup :
    ∀ (ds : List LcMonoDecl) {cd : LcMonoDecl},
      (ds.map (·.name)).Nodup → cd ∈ ds → ds.find? (·.name == cd.name) = some cd
  | [], _, _, h => nomatch h
  | x :: xs, cd, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    dsimp only [List.find?]
    rcases List.mem_cons.mp hmem with rfl | hxs
    · simp
    · have hne : (x.name == cd.name) = false :=
        beq_false_of_ne (fun he => hnd.1 (he ▸ List.mem_map_of_mem hxs))
      rw [hne]; exact find_decl_nodup xs hnd.2 hxs

/-- Whole-module `inlineMod` soundness (requiring distinct declaration names so `m.arityOf`
resolves every top-level `inline = true` candidate uniquely, `<= std3`). -/
theorem inlineMod_mmoduleOk {Δ : PEnv} {m : LcMonoModule}
    (hNodup : (m.decls.map (·.name)).Nodup)
    (hok : MModuleOk Δ m) :
    MModuleOk Δ (inlineMod m) := by
  intro d' hd' as Q X hlen hΔ
  dsimp only [inlineMod] at hd'
  rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
  rw [inlineMod_arityOf]
  have hdMax : d.maxId < m.maxId + 1 :=
    Nat.lt_succ_of_le (decl_le_mod_maxId m.decls 0 hd)
  have hbodyMax : d.body.maxId < m.maxId + 1 :=
    Nat.lt_of_le_of_lt (Nat.le_max_right ..) hdMax
  have htop : TopCandsOk m.arityOf Δ (m.maxId + 1) (m.decls.filter isClosedInlineDecl) := by
    intro cd hcd
    rw [List.mem_filter] at hcd
    rcases hcd with ⟨hcdMem, hclosed⟩
    have hcdMax : cd.maxId < m.maxId + 1 :=
      Nat.lt_succ_of_le (decl_le_mod_maxId m.decls 0 hcdMem)
    have harEq : m.arityOf cd.name = some cd.params.length := by
      dsimp only [LcMonoModule.arityOf]
      rw [find_decl_nodup m.decls hNodup hcdMem]
    exact ⟨hclosed,
      Nat.lt_of_le_of_lt (Nat.le_max_left ..) hcdMax,
      Nat.lt_of_le_of_lt (Nat.le_max_right ..) hcdMax,
      harEq, fun vs Q0 X0 hvlen hΔcd => hok cd hcdMem vs Q0 X0 hvlen hΔcd⟩
  exact inlineStep_mwp d.body (by omega) hbodyMax htop (fun _ hc => nomatch hc)
    (hok d hd as Q X hlen hΔ)

/-! ## Part 2. Verified Higher-Order Specialization (`specializeCode`, `specializeMod`) -/

/-- Remove element at index `i` from a list. -/
@[expose] def eraseIdxList {α : Type} : Nat → List α → List α
  | 0, _ :: xs => xs
  | i + 1, x :: xs => x :: eraseIdxList i xs
  | _, [] => []

/-- Insert `v` at index `i` into a list. -/
@[expose] def insertAtList {α : Type} : Nat → α → List α → List α
  | 0, v, xs => v :: xs
  | i + 1, v, x :: xs => x :: insertAtList i v xs
  | _, v, [] => [v]

/-- Collision-free specialization prefix strictly longer than all existing module symbols. -/
@[expose] def mkSpecPrefixFrom (maxLen : Nat) : String :=
  "_sp" ++ String.ofList (List.replicate (maxLen + 1) '_')

/-- Indexed specialization symbol `pfx ++ "i"^idx` (injective by string length, no `.` dots). -/
@[expose] def mkSpecSym (pfx : String) (idx : Nat) : String :=
  pfx ++ String.ofList (List.replicate idx 'i')

/-- Verified higher-order specialization table entry. -/
structure SpecEntry where
  specName : String
  hoFn     : String
  hoArity  : Nat
  paramIdx : Nat
  targetFn : String
  targetAr : Nat
  numCaps  : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Tracked in-scope partial-application binding `let varId := .const targetFn capArgs`. -/
structure PapBinding where
  varId    : Nat
  targetFn : String
  numCaps  : Nat
  capArgs  : List LcArg
  deriving Repr, BEq, Inhabited

/-- Evict `PapBinding`s shadowed by newly bound variable IDs `ws`. -/
@[expose] def evictPapEnv (papEnv : List PapBinding) (ws : List Nat) : List PapBinding :=
  papEnv.filter fun b =>
    !ws.contains b.varId && !(argsFreeVars b.capArgs).any (fun u => ws.contains u)

/-- Extend arity map `ar` with specialized declarations `entries`. -/
@[expose] def extendSpecArity (entries : List SpecEntry) (ar : PArity) (f : String) :
    Option Nat :=
  match entries.find? (·.specName == f) with
  | some e => some (e.numCaps + (e.hoArity - 1))
  | none => ar f

/-- Extend Tier-P call environment `Δ` with behavioral contracts for `entries`. -/
@[expose] def extendSpecEnv (entries : List SpecEntry) (Δ : PEnv) : PEnv :=
  fun f allArgs Q X =>
    match entries.find? (·.specName == f) with
    | some e =>
      allArgs.length = e.numCaps + (e.hoArity - 1) ∧
      Δ e.hoFn
        (insertAtList e.paramIdx
          (.clo e.targetFn e.targetAr (allArgs.take e.numCaps))
          (allArgs.drop e.numCaps))
        Q X
    | none => Δ f allArgs Q X

/-- Find a matching `(SpecEntry, PapBinding)` pair for a higher-order call `.const f callArgs`. -/
@[expose] def findSpecMatch (entries : List SpecEntry) (papEnv : List PapBinding)
    (f : String) (callArgs : List LcArg) : Option (SpecEntry × PapBinding) :=
  entries.findSome? fun e =>
    if e.hoFn == f && callArgs.length == e.hoArity then
      match (callArgs[e.paramIdx]? : Option LcArg) with
      | some (LcArg.var cl) =>
        match papEnv.find? (fun b =>
            b.varId == cl && b.targetFn == e.targetFn && b.capArgs.length == e.numCaps) with
        | some b => some (e, b)
        | none => none
      | _ => none
    else
      none

mutual
/-- Rewrite higher-order call sites in `c` using `entries` and tracked `papEnv`. -/
@[expose] def specializeCode (entries : List SpecEntry) (papEnv : List PapBinding) :
    LcMonoCode → LcMonoCode
  | .let_ x ty v k =>
    let basePap := evictPapEnv papEnv [x]
    match v with
    | .const g as =>
      match findSpecMatch entries papEnv g as with
      | some (e, b) =>
        let newArgs := b.capArgs ++ eraseIdxList e.paramIdx as
        .let_ x ty (.const e.specName newArgs) (specializeCode entries basePap k)
      | none =>
        let nextPap :=
          match entries.find? (fun e => e.targetFn == g && as.length == e.numCaps) with
          | some e =>
            if !(argsFreeVars as).contains x then
              { varId := x, targetFn := g, numCaps := e.numCaps, capArgs := as } :: basePap
            else basePap
          | none => basePap
        .let_ x ty (.const g as) (specializeCode entries nextPap k)
    | _ =>
      .let_ x ty v (specializeCode entries basePap k)
  | .fun_ f ps rTy body k =>
    .fun_ f ps rTy
      (specializeCode entries (evictPapEnv papEnv (paramIds ps)) body)
      (specializeCode entries (evictPapEnv papEnv [f]) k)
  | .jp j ps rTy body k =>
    .jp j ps rTy
      (specializeCode entries (evictPapEnv papEnv (paramIds ps)) body)
      (specializeCode entries papEnv k)
  | .jmp j as => .jmp j as
  | .cases x rTy alts => .cases x rTy (specializeAlts entries papEnv alts)
  | .ret a => .ret a
  | .unreach ty => .unreach ty

/-- Map `specializeCode` across `List LcMonoAlt`. -/
@[expose] def specializeAlts (entries : List SpecEntry) (papEnv : List PapBinding) :
    List LcMonoAlt → List LcMonoAlt
  | [] => []
  | .alt layout ps b :: rest =>
    .alt layout ps (specializeCode entries (evictPapEnv papEnv (paramIds ps)) b) ::
      specializeAlts entries papEnv rest
  | .dflt b :: rest =>
    .dflt (specializeCode entries papEnv b) :: specializeAlts entries papEnv rest
end

/-! ### 2.1 `specialize_mwp` Proof (`<= std3`) -/

/-- Well-formedness of specialization table `entries` against `ar`. -/
@[expose] def SpecEntriesWf (ar : PArity) (entries : List SpecEntry) : Prop :=
  (∀ e ∈ entries,
    0 < e.hoArity ∧ e.paramIdx < e.hoArity ∧ e.numCaps < e.targetAr ∧
    ar e.hoFn = some e.hoArity ∧ ar e.targetFn = some e.targetAr ∧
    pIsPrimName e.hoFn = false ∧ (e.hoFn == "outOfBounds._redArg") = false ∧
    pIsPrimName e.targetFn = false ∧ (e.targetFn == "outOfBounds._redArg") = false ∧
    pIsPrimName e.specName = false ∧ (e.specName == "outOfBounds._redArg") = false ∧
    ar e.specName = none) ∧
  (entries.map (·.specName)).Nodup

/-- Runtime invariant for tracked `PapBinding`s in `papEnv`. -/
@[expose] def PapEnvOk (entries : List SpecEntry) (F : MFEnv) (ρ : PValEnv)
    (papEnv : List PapBinding) : Prop :=
  ∀ b ∈ papEnv, ∀ e ∈ entries,
    b.targetFn = e.targetFn → b.capArgs.length = e.numCaps →
    F b.varId = none ∧
    ∃ capVals, ρ.evalArgs b.capArgs = some capVals ∧
      ρ b.varId = some (.clo e.targetFn e.targetAr capVals)

private theorem find_specEntry_unique {entries : List SpecEntry}
    (hNodup : (entries.map (·.specName)).Nodup) {e : SpecEntry} (he : e ∈ entries) :
    entries.find? (·.specName == e.specName) = some e := by
  induction entries with
  | nil => nomatch he
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hNodup
    dsimp only [List.find?]
    rcases List.mem_cons.mp he with rfl | htl
    · simp
    · have hne : (hd.specName == e.specName) = false :=
        beq_false_of_ne (fun hEq => hNodup.1 (hEq ▸ List.mem_map_of_mem htl))
      rw [hne]; exact ih hNodup.2 htl

private theorem specName_not_existing {ar : PArity} {entries : List SpecEntry}
    (hwf : SpecEntriesWf ar entries) {g : String} (hg : (ar g).isSome = true) :
    entries.find? (·.specName == g) = none := by
  cases hf : entries.find? (·.specName == g) with
  | none => rfl
  | some e =>
    have heMem := List.mem_of_find?_eq_some hf
    have hePred := List.find?_some hf
    simp only [beq_iff_eq] at hePred
    have harNone := (hwf.1 e heMem).2.2.2.2.2.2.2.2.2.2.2
    rw [hePred] at harNone; rw [harNone] at hg; simp at hg

private theorem evalArgs_append {ρ : PValEnv} :
    ∀ (as₁ as₂ : List LcArg) (vs₁ vs₂ : List PVal),
      ρ.evalArgs as₁ = some vs₁ → ρ.evalArgs as₂ = some vs₂ →
      ρ.evalArgs (as₁ ++ as₂) = some (vs₁ ++ vs₂)
  | [], _, vs₁, _, h1, h2 => by
    dsimp only [PValEnv.evalArgs] at h1; injection h1 with h'; subst h'; exact h2
  | a :: as₁, as₂, _, vs₂, h1, h2 => by
    dsimp only [PValEnv.evalArgs] at h1
    cases ha : ρ.evalArg a <;> cases hrest : ρ.evalArgs as₁ <;> simp [ha, hrest] at h1
    subst h1
    dsimp only [List.cons_append, PValEnv.evalArgs]
    rw [ha, evalArgs_append as₁ as₂ _ vs₂ hrest h2]

private theorem evalArgs_length {ρ : PValEnv} :
    ∀ (as : List LcArg) (vs : List PVal), ρ.evalArgs as = some vs → vs.length = as.length
  | [], vs, h => by dsimp only [PValEnv.evalArgs] at h; injection h with h'; subst h'; rfl
  | a :: as, _, h => by
    dsimp only [PValEnv.evalArgs] at h
    cases ha : ρ.evalArg a <;> cases hr : ρ.evalArgs as <;> simp [ha, hr] at h
    subst h; simp [evalArgs_length as _ hr]

private theorem evalArgs_get_eraseIdx {ρ : PValEnv} :
    ∀ (i : Nat) (as : List LcArg) (vs : List PVal) (cl : Nat) (cv : PVal),
      ρ.evalArgs as = some vs →
      as[i]? = some (.var cl) →
      ρ cl = some cv →
      ρ.evalArgs (eraseIdxList i as) = some (eraseIdxList i vs) ∧
        insertAtList i cv (eraseIdxList i vs) = vs
  | 0, [], _, _, _, _, hget, _ => by simp at hget
  | 0, a :: as, _, cl, cv, hev, hget, hcl => by
    simp only [List.getElem?_cons_zero] at hget
    injection hget with ha; subst ha
    dsimp only [PValEnv.evalArgs, PValEnv.evalArg] at hev
    rw [hcl] at hev
    cases hr : ρ.evalArgs as <;> simp [hr] at hev
    subst hev
    exact ⟨hr, rfl⟩
  | i + 1, [], _, _, _, _, hget, _ => by simp at hget
  | i + 1, a :: as, _, cl, cv, hev, hget, hcl => by
    simp only [List.getElem?_cons_succ] at hget
    dsimp only [PValEnv.evalArgs] at hev
    cases ha : ρ.evalArg a <;> cases hr : ρ.evalArgs as <;> simp [ha, hr] at hev
    subst hev
    rcases evalArgs_get_eraseIdx i as _ cl cv hr hget hcl with ⟨h1, h2⟩
    dsimp only [eraseIdxList, PValEnv.evalArgs, insertAtList]
    rw [ha, h1, h2]
    exact ⟨rfl, rfl⟩

private theorem eraseIdxList_length {α : Type} :
    ∀ (i : Nat) (xs : List α), i < xs.length → (eraseIdxList i xs).length = xs.length - 1
  | 0, _ :: xs, _ => by simp [eraseIdxList]
  | i + 1, _ :: xs, hlt => by
    dsimp only [List.length] at hlt
    have ih := eraseIdxList_length i xs (by omega)
    dsimp only [eraseIdxList, List.length]
    omega

private theorem papEnvOk_evict {entries : List SpecEntry} {papEnv : List PapBinding}
    {ws : List Nat} {F₁ F₂ : MFEnv} {ρ₁ ρ₂ : PValEnv}
    (hF : ∀ u, u ∉ ws → F₂ u = F₁ u)
    (hρ : ∀ u, u ∉ ws → ρ₂ u = ρ₁ u)
    (hok : PapEnvOk entries F₁ ρ₁ papEnv) :
    PapEnvOk entries F₂ ρ₂ (evictPapEnv papEnv ws) := by
  intro b hb e he htf hnc
  dsimp only [evictPapEnv] at hb; rw [List.mem_filter] at hb
  rcases hb with ⟨hbMem, hguard⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard
  have hidNot : b.varId ∉ ws := fun hm => by
    rw [List.contains_iff_mem.mpr hm] at hguard; simp at hguard
  have hargNot : ∀ u ∈ argsFreeVars b.capArgs, u ∉ ws := fun u hu hm => by
    have hany : (argsFreeVars b.capArgs).any (ws.contains ·) = true :=
      List.any_eq_true.mpr ⟨u, hu, List.contains_iff_mem.mpr hm⟩
    rw [hany] at hguard; simp at hguard
  rcases hok b hbMem e he htf hnc with ⟨hFb, capVals, hev, hρb⟩
  refine ⟨by rw [hF b.varId hidNot, hFb], capVals, ?_, by rw [hρ b.varId hidNot, hρb]⟩
  rw [evalArgs_agree b.capArgs (fun u hu => hρ u (hargNot u hu)), hev]

private theorem extendSpecEnv_le {entries : List SpecEntry} {Δ : PEnv}
    (hDisj : ∀ e ∈ entries, ∀ as Q X, ¬ Δ e.specName as Q X) :
    PEnv.le Δ (extendSpecEnv entries Δ) := by
  intro f as Q X h
  dsimp only [extendSpecEnv]
  cases hf : entries.find? (·.specName == f) with
  | none => exact h
  | some e =>
    have hePred := List.find?_some hf
    simp only [beq_iff_eq] at hePred
    exact False.elim (hDisj e (List.mem_of_find?_eq_some hf) as Q X (hePred ▸ h))

private theorem mval_wp_extend_spec {ar : PArity} {Δ : PEnv} {entries : List SpecEntry}
    {F₁ F₂ : MFEnv} {ρ : PValEnv} {ty : LcTy} {v : LcMonoVal} {K₁ K₂ : PPost} {X : PXPost}
    (hDisj : ∀ e ∈ entries, ∀ as Q X, ¬ Δ e.specName as Q X)
    (hFree : ∀ g ∈ valConsts v, entries.find? (·.specName == g) = none)
    (hF : MFEnv.le F₁ F₂)
    (hK : ∀ r, K₁ r → K₂ r)
    (h : MVal.wp ar Δ F₁ ρ ty v K₁ X) :
    MVal.wp (extendSpecArity entries ar) (extendSpecEnv entries Δ) F₂ ρ ty v K₂ X :=
  MVal.wp_frame_conseq
    (fun g hg => by dsimp only [extendSpecArity]; rw [hFree g hg])
    (extendSpecEnv_le hDisj) (fun f _ => hF f) (fun _ _ => rfl) hK (fun _ hc => hc) h

private theorem findSpecMatch_some {entries : List SpecEntry} {papEnv : List PapBinding}
    {g : String} {as : List LcArg} {e : SpecEntry} {b : PapBinding}
    (h : findSpecMatch entries papEnv g as = some (e, b)) :
    e ∈ entries ∧ e.hoFn = g ∧ as.length = e.hoArity ∧
      ∃ cl, as[e.paramIdx]? = some (.var cl) ∧
        b ∈ papEnv ∧ b.varId = cl ∧ b.targetFn = e.targetFn ∧ b.capArgs.length = e.numCaps := by
  dsimp only [findSpecMatch] at h
  rcases List.exists_of_findSome?_eq_some h with ⟨e0, he0Mem, he0Some⟩
  by_cases hcond : (e0.hoFn == g && as.length == e0.hoArity) = true
  · rw [ite_eq_left hcond] at he0Some
    have hc' := hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hc'
    cases hget : as[e0.paramIdx]? with
    | none => rw [hget] at he0Some; simp at he0Some
    | some arg =>
      rw [hget] at he0Some
      cases arg with
      | erased => simp at he0Some
      | var cl =>
        dsimp only at he0Some
        cases hfb : papEnv.find? (fun b0 =>
            b0.varId == cl && b0.targetFn == e0.targetFn && b0.capArgs.length == e0.numCaps) with
        | none => rw [hfb] at he0Some; simp at he0Some
        | some b0 =>
          rw [hfb] at he0Some
          injection he0Some with hp
          injection hp with heEq hbEq
          subst heEq; subst hbEq
          have hbPred := List.find?_some hfb
          simp only [Bool.and_eq_true, beq_iff_eq] at hbPred
          exact ⟨he0Mem, hc'.1, hc'.2, cl, hget, List.mem_of_find?_eq_some hfb,
            hbPred.1.1, hbPred.1.2, hbPred.2⟩
  · rw [ite_eq_right hcond] at he0Some; simp at he0Some

mutual
/-- Code-level `MWp` preservation theorem for `specializeCode` (`<= std3`). -/
theorem specialize_mwp {ar : PArity} {Δ : PEnv} {entries : List SpecEntry}
    (hwf : SpecEntriesWf ar entries)
    (hDisj : ∀ e ∈ entries, ∀ as Q X, ¬ Δ e.specName as Q X) :
    ∀ (c : LcMonoCode) {papEnv : List PapBinding} {F₁ F₂ : MFEnv} {J : PJEnv}
      {ρ : PValEnv} {Q : PPost} {X : PXPost},
      (∀ g ∈ codeConsts c, entries.find? (·.specName == g) = none) →
      MFEnv.le F₁ F₂ →
      PapEnvOk entries F₁ ρ papEnv →
      MWp ar Δ F₁ J ρ Q X c →
      MWp (extendSpecArity entries ar) (extendSpecEnv entries Δ) F₂ J ρ Q X
        (specializeCode entries papEnv c)
  | .let_ x ty v k, papEnv, F₁, F₂, J, ρ, Q, X, hFree, hFle, hpap, h => by
    dsimp only [codeConsts] at hFree
    have hFreeV : ∀ g ∈ valConsts v, entries.find? (·.specName == g) = none :=
      fun g hg => hFree g (List.mem_append_left _ hg)
    have hFreeK : ∀ g ∈ codeConsts k, entries.find? (·.specName == g) = none :=
      fun g hg => hFree g (List.mem_append_right _ hg)
    have hFleErase : MFEnv.le (F₁.erase x) (F₂.erase x) := fun u => by
      by_cases hux : u = x
      · subst hux; simp [MFEnv.erase, MFOptLe]
      · simp only [MFEnv.erase, hux, ↓reduceIte]; exact hFle u
    have hpapBase : ∀ r, PapEnvOk entries (F₁.erase x) (ρ.set x r) (evictPapEnv papEnv [x]) :=
      fun r => papEnvOk_evict
        (fun u hu => by
          have hne : u ≠ x := fun he => hu (List.mem_singleton.mpr he)
          simp [MFEnv.erase, hne])
        (fun u hu => by
          have hne : u ≠ x := fun he => hu (List.mem_singleton.mpr he)
          simp [PValEnv.set, hne])
        hpap
    cases v with
    | const g as =>
      dsimp only [specializeCode]
      cases hmatch : findSpecMatch entries papEnv g as with
      | some pair =>
        rcases pair with ⟨e, b⟩
        dsimp only [MWp]
        rcases findSpecMatch_some hmatch with
          ⟨heMem, rfl, hasLen, cl, hgetCl, hbMem, rfl, hbtf, hbCapLen⟩
        rcases hwf.1 e heMem with
          ⟨hhoPos, hpIdxLt, hncLt, harHo, _, hnoPrimHo, hnoOobHo, _, _,
           hnoPrimSp, hnoOobSp, _⟩
        rcases hpap b hbMem e heMem hbtf hbCapLen with ⟨_, capVals, hcapEv, hρcl⟩
        dsimp only [MWp, MVal.wp] at h
        cases hev : ρ.evalArgs as with
        | none => rw [hev] at h; exact False.elim h
        | some callVals =>
          rw [hev, hnoOobHo, hnoPrimHo, harHo] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hcvLen : callVals.length = e.hoArity :=
            (evalArgs_length as callVals hev).trans hasLen
          have hnotLt : ¬ (callVals.length < e.hoArity) := by omega
          rw [ite_eq_right hnotLt, ite_eq_left hcvLen] at h
          rcases h with ⟨P, E, hcall, hP, hE⟩
          rcases evalArgs_get_eraseIdx e.paramIdx as callVals b.varId
            (.clo e.targetFn e.targetAr capVals) hev hgetCl hρcl with ⟨heraseEv, hinsEq⟩
          have hnewEv := evalArgs_append b.capArgs (eraseIdxList e.paramIdx as)
            capVals (eraseIdxList e.paramIdx callVals) hcapEv heraseEv
          have hcapValsLen : capVals.length = e.numCaps :=
            (evalArgs_length b.capArgs capVals hcapEv).trans hbCapLen
          have heraseLen : (eraseIdxList e.paramIdx callVals).length = e.hoArity - 1 := by
            rw [eraseIdxList_length e.paramIdx callVals (hcvLen ▸ hpIdxLt), hcvLen]
          have hallLen : (capVals ++ eraseIdxList e.paramIdx callVals).length =
              e.numCaps + (e.hoArity - 1) := by simp [hcapValsLen, heraseLen]
          have hfindSp := find_specEntry_unique hwf.2 heMem
          dsimp only [MVal.wp]
          rw [hnewEv, hnoOobSp, hnoPrimSp]
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [extendSpecArity]; rw [hfindSp]; dsimp only
          have hnotLtSp : ¬ ((capVals ++ eraseIdxList e.paramIdx callVals).length <
              e.numCaps + (e.hoArity - 1)) := by omega
          rw [ite_eq_right hnotLtSp, ite_eq_left hallLen]
          refine ⟨P, E, ?_, fun r hr => specialize_mwp hwf hDisj k hFreeK hFleErase
            (hpapBase r) (hP r hr), hE⟩
          dsimp only [extendSpecEnv]; rw [hfindSp]; dsimp only
          have htake : (capVals ++ eraseIdxList e.paramIdx callVals).take e.numCaps = capVals := by
            rw [← hcapValsLen]; exact List.take_left
          have hdrop : (capVals ++ eraseIdxList e.paramIdx callVals).drop e.numCaps =
              eraseIdxList e.paramIdx callVals := by
            rw [← hcapValsLen]; exact List.drop_left
          rw [htake, hdrop, hinsEq]
          exact ⟨hallLen, hcall⟩
      | none =>
        dsimp only [MWp] at h ⊢
        cases hfe : entries.find? (fun e => e.targetFn == g && as.length == e.numCaps) with
        | none =>
          dsimp only
          exact mval_wp_extend_spec hDisj hFreeV hFle
            (fun r hr => specialize_mwp hwf hDisj k hFreeK hFleErase (hpapBase r) hr) h
        | some e0 =>
          dsimp only
          by_cases hxIn : (!(argsFreeVars as).contains x) = true
          · rw [ite_eq_left hxIn]
            have he0Mem := List.mem_of_find?_eq_some hfe
            have he0Pred := List.find?_some hfe
            simp only [Bool.and_eq_true, beq_iff_eq] at he0Pred
            rcases he0Pred with ⟨htf0, hlen0⟩
            rcases hwf.1 e0 he0Mem with
              ⟨_, _, hnc0Lt, _, harT0, _, _, hnoPrimT0, hnoOobT0, _, _, _⟩
            dsimp only [MVal.wp] at h
            cases hev : ρ.evalArgs as with
            | none => rw [hev] at h; exact False.elim h
            | some capVals =>
              have hcopyH := h
              rw [hev] at hcopyH; dsimp only at hcopyH
              have hnotOobG : (g == "outOfBounds._redArg") = false := htf0 ▸ hnoOobT0
              have hnotPrimG : pIsPrimName g = false := htf0 ▸ hnoPrimT0
              have harG : ar g = some e0.targetAr := htf0 ▸ harT0
              rw [hnotOobG, hnotPrimG, harG] at hcopyH
              simp only [Bool.false_eq_true, ↓reduceIte] at hcopyH
              have hcvLen : capVals.length < e0.targetAr := by
                have hl := evalArgs_length as capVals hev; omega
              rw [ite_eq_left hcvLen] at hcopyH
              have h1 : MVal.wp ar Δ F₁ ρ ty (.const g as)
                  (fun r => r = .clo g e0.targetAr capVals ∧
                    MWp ar Δ (F₁.erase x) J (ρ.set x r) Q X k) X := by
                dsimp only [MVal.wp]
                rw [hev]; dsimp only
                rw [hnotOobG, hnotPrimG, harG]
                rw [ite_eq_right (by simp), ite_eq_right (by simp)]
                dsimp only
                rw [ite_eq_left hcvLen]
                exact ⟨rfl, hcopyH⟩
              refine mval_wp_extend_spec hDisj hFreeV hFle (fun r ⟨hrEq, hrWp⟩ => ?_) h1
              refine specialize_mwp hwf hDisj k hFreeK hFleErase ?_ hrWp
              intro b hb e he hbtf hbnc
              rcases List.mem_cons.mp hb with rfl | hbRest
              · dsimp only at hbtf hbnc ⊢
                have hxNotAs : x ∉ argsFreeVars as := fun hm => by
                  rw [List.contains_iff_mem.mpr hm] at hxIn; simp at hxIn
                have hevAfter : (ρ.set x r).evalArgs as = some capVals := by
                  rw [evalArgs_agree (ρ₂ := ρ) as (fun u hu => by
                    have hne : u ≠ x := fun heq => hxNotAs (heq ▸ hu)
                    dsimp only [PValEnv.set]; exact ite_eq_right hne)]; exact hev
                have harT_e : ar e.targetFn = some e.targetAr := (hwf.1 e he).2.2.2.2.1
                have htaEq : e0.targetAr = e.targetAr := by
                  rw [← hbtf] at harT_e
                  have hEqSome : some e0.targetAr = some e.targetAr := harG.symm.trans harT_e
                  injection hEqSome
                refine ⟨by simp [MFEnv.erase], capVals, hevAfter, ?_⟩
                simp [PValEnv.set, hrEq, hbtf, htaEq]
              · exact hpapBase r b hbRest e he hbtf hbnc
          · rw [ite_eq_right hxIn]
            exact mval_wp_extend_spec hDisj hFreeV hFle
              (fun r hr => specialize_mwp hwf hDisj k hFreeK hFleErase (hpapBase r) hr) h
    | lit _ | erased | copy _ | ctor _ _ | proj _ _ _ | fvar _ _ | box _ _ | unbox _ =>
      dsimp only [specializeCode, MWp] at h ⊢
      exact mval_wp_extend_spec hDisj hFreeV hFle
        (fun r hr => specialize_mwp hwf hDisj k hFreeK hFleErase (hpapBase r) hr) h
  | .fun_ f ps rTy body k, papEnv, F₁, F₂, J, ρ, Q, X, hFree, hFle, hpap, h => by
    dsimp only [codeConsts, specializeCode, MWp] at hFree h ⊢
    by_cases hemp : ps.isEmpty = true
    · rw [ite_eq_left hemp] at h; exact False.elim h
    · rw [ite_eq_right hemp] at h ⊢
      let Sf₁ : PSpec := fun as P E =>
        as.length = ps.length ∧
        MWp ar Δ (F₁.eraseList (paramIds ps)) PJEnv.empty (ρ.bindAll ps as) P E body
      have hpapK : PapEnvOk entries (F₁.set f (ps.length, Sf₁)) (valEnvErase ρ f)
          (evictPapEnv papEnv [f]) :=
        papEnvOk_evict
          (fun u hu => by
            have hne : u ≠ f := fun he => hu (List.mem_singleton.mpr he)
            simp [MFEnv.set, hne])
          (fun u hu => by
            have hne : u ≠ f := fun he => hu (List.mem_singleton.mpr he)
            simp [valEnvErase, hne])
          hpap
      refine specialize_mwp hwf hDisj k
        (fun g hg => hFree g (List.mem_append_right _ hg)) ?_ hpapK h
      intro u; dsimp only [MFEnv.set]
      by_cases huf : u = f
      · subst huf; simp only [↓reduceIte, MFOptLe, true_and]
        intro as P E ⟨hlen, hb⟩
        have hFleB : MFEnv.le (F₁.eraseList (paramIds ps)) (F₂.eraseList (paramIds ps)) :=
          fun z => by
            by_cases hm : z ∈ paramIds ps
            · rw [MFEnv.eraseList_eq_none_of_mem _ _ hm,
                  MFEnv.eraseList_eq_none_of_mem _ _ hm]
              trivial
            · rw [MFEnv.eraseList_eq_of_not_mem _ _ hm,
                  MFEnv.eraseList_eq_of_not_mem _ _ hm]
              exact hFle z
        have hpapB : PapEnvOk entries (F₁.eraseList (paramIds ps)) (ρ.bindAll ps as)
            (evictPapEnv papEnv (paramIds ps)) :=
          papEnvOk_evict
            (fun z hz => MFEnv.eraseList_eq_of_not_mem F₁ _ hz)
            (fun z hz => PValEnv.bindAll_eq_of_not_mem ρ ps as hz) hpap
        exact ⟨hlen, specialize_mwp hwf hDisj body
          (fun g hg => hFree g (List.mem_append_left _ hg)) hFleB hpapB hb⟩
      · simp only [huf, ↓reduceIte]; exact hFle u
  | .jp j ps rTy body k, papEnv, F₁, F₂, J, ρ, Q, X, hFree, hFle, hpap, h => by
    dsimp only [codeConsts, specializeCode, MWp] at hFree h ⊢
    intro Jj hcl
    refine specialize_mwp hwf hDisj k
      (fun g hg => hFree g (List.mem_append_right _ hg)) hFle hpap
      (h Jj fun as hlen hb => hcl as hlen ?_)
    have hFleB : MFEnv.le (F₁.eraseList (paramIds ps)) (F₂.eraseList (paramIds ps)) := fun z => by
      by_cases hm : z ∈ paramIds ps
      · rw [MFEnv.eraseList_eq_none_of_mem _ _ hm, MFEnv.eraseList_eq_none_of_mem _ _ hm]; trivial
      · rw [MFEnv.eraseList_eq_of_not_mem _ _ hm, MFEnv.eraseList_eq_of_not_mem _ _ hm]
        exact hFle z
    have hpapB : PapEnvOk entries (F₁.eraseList (paramIds ps)) (ρ.bindAll ps as)
        (evictPapEnv papEnv (paramIds ps)) :=
      papEnvOk_evict
        (fun z hz => MFEnv.eraseList_eq_of_not_mem F₁ _ hz)
        (fun z hz => PValEnv.bindAll_eq_of_not_mem ρ ps as hz) hpap
    exact specialize_mwp hwf hDisj body
      (fun g hg => hFree g (List.mem_append_left _ hg)) hFleB hpapB hb
  | .jmp _ _, _, _, _, _, _, _, _, _, _, _, h => h
  | .cases x rTy alts, papEnv, F₁, F₂, J, ρ, Q, X, hFree, hFle, hpap, h => by
    dsimp only [codeConsts, specializeCode, MWp] at hFree h ⊢
    cases hrx : ρ x with
    | none => rw [hrx] at h; exact False.elim h
    | some xv =>
      rw [hrx] at h; dsimp only at h ⊢
      cases htag : xv.tag? with
      | none => rw [htag] at h; exact False.elim h
      | some tag =>
        rw [htag] at h; dsimp only at h ⊢
        exact specializeCtorAlts_mwp hwf hDisj xv tag alts hFree hFle hpap
          (specializeDfltAlts_mwp hwf hDisj alts hFree hFle hpap) h
  | .ret _, _, _, _, _, _, _, _, _, _, _, h => h
  | .unreach _, _, _, _, _, _, _, _, _, _, _, h => h

theorem specializeCtorAlts_mwp {ar : PArity} {Δ : PEnv} {entries : List SpecEntry}
    (hwf : SpecEntriesWf ar entries)
    (hDisj : ∀ e ∈ entries, ∀ as Q X, ¬ Δ e.specName as Q X)
    (xv : PVal) (tag : Nat) :
    ∀ (alts : List LcMonoAlt) {papEnv : List PapBinding} {F₁ F₂ : MFEnv} {J : PJEnv}
      {ρ : PValEnv} {Q : PPost} {X : PXPost} {kD₁ kD₂ : Prop},
      (∀ g ∈ altsConsts alts, entries.find? (·.specName == g) = none) →
      MFEnv.le F₁ F₂ →
      PapEnvOk entries F₁ ρ papEnv →
      (kD₁ → kD₂) →
      MWpCtorAlts ar Δ F₁ J ρ Q X xv tag alts kD₁ →
      MWpCtorAlts (extendSpecArity entries ar) (extendSpecEnv entries Δ) F₂ J ρ Q X
        xv tag (specializeAlts entries papEnv alts) kD₂
  | [], _, _, _, _, _, _, _, _, _, _, _, _, hkD, h => hkD h
  | .alt layout ps b :: rest, papEnv, F₁, F₂, J, ρ, Q, X, _, _, hFree, hFle, hpap, hkD, h => by
    dsimp only [altsConsts, altConsts, specializeAlts, MWpCtorAlts] at hFree h ⊢
    by_cases hci : layout.ctor.cidx = tag
    · rw [ite_eq_left hci] at h ⊢
      dsimp only [bindAltParams] at h ⊢
      cases hfs : evalAltFields layout.ctor xv layout.fields with
      | none => rw [hfs] at h; exact False.elim h
      | some fvs =>
        rw [hfs] at h; dsimp only at h ⊢
        by_cases hlen : (fvs.length == ps.length) = true
        · rw [ite_eq_left hlen] at h ⊢
          have hFleB : MFEnv.le (F₁.eraseList (paramIds ps)) (F₂.eraseList (paramIds ps)) :=
            fun z => by
              by_cases hm : z ∈ paramIds ps
              · rw [MFEnv.eraseList_eq_none_of_mem _ _ hm,
                    MFEnv.eraseList_eq_none_of_mem _ _ hm]
                trivial
              · rw [MFEnv.eraseList_eq_of_not_mem _ _ hm,
                    MFEnv.eraseList_eq_of_not_mem _ _ hm]
                exact hFle z
          have hpapB : PapEnvOk entries (F₁.eraseList (paramIds ps)) (ρ.bindAll ps fvs)
              (evictPapEnv papEnv (paramIds ps)) :=
            papEnvOk_evict
              (fun z hz => MFEnv.eraseList_eq_of_not_mem F₁ _ hz)
              (fun z hz => PValEnv.bindAll_eq_of_not_mem ρ ps fvs hz) hpap
          exact specialize_mwp hwf hDisj b
            (fun g hg => hFree g (List.mem_append_left _ hg)) hFleB hpapB h
        · rw [ite_eq_right hlen] at h; exact False.elim h
    · rw [ite_eq_right hci] at h ⊢
      exact specializeCtorAlts_mwp hwf hDisj xv tag rest
        (fun g hg => hFree g (List.mem_append_right _ hg)) hFle hpap hkD h
  | .dflt _ :: rest, papEnv, F₁, F₂, J, ρ, Q, X, _, _, hFree, hFle, hpap, hkD, h => by
    dsimp only [altsConsts, specializeAlts, MWpCtorAlts] at hFree h ⊢
    exact specializeCtorAlts_mwp hwf hDisj xv tag rest
      (fun g hg => hFree g (List.mem_append_right _ hg)) hFle hpap hkD h

theorem specializeDfltAlts_mwp {ar : PArity} {Δ : PEnv} {entries : List SpecEntry}
    (hwf : SpecEntriesWf ar entries)
    (hDisj : ∀ e ∈ entries, ∀ as Q X, ¬ Δ e.specName as Q X) :
    ∀ (alts : List LcMonoAlt) {papEnv : List PapBinding} {F₁ F₂ : MFEnv} {J : PJEnv}
      {ρ : PValEnv} {Q : PPost} {X : PXPost},
      (∀ g ∈ altsConsts alts, entries.find? (·.specName == g) = none) →
      MFEnv.le F₁ F₂ →
      PapEnvOk entries F₁ ρ papEnv →
      MWpDfltAlts ar Δ F₁ J ρ Q X alts →
      MWpDfltAlts (extendSpecArity entries ar) (extendSpecEnv entries Δ) F₂ J ρ Q X
        (specializeAlts entries papEnv alts)
  | [], _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | .dflt b :: _, papEnv, F₁, F₂, J, ρ, Q, X, hFree, hFle, hpap, h => by
    dsimp only [altsConsts, altConsts, specializeAlts, MWpDfltAlts] at hFree h ⊢
    exact specialize_mwp hwf hDisj b
      (fun g hg => hFree g (List.mem_append_left _ hg)) hFle hpap h
  | .alt _ _ _ :: rest, papEnv, F₁, F₂, J, ρ, Q, X, hFree, hFle, hpap, h => by
    dsimp only [altsConsts, specializeAlts, MWpDfltAlts] at hFree h ⊢
    exact specializeDfltAlts_mwp hwf hDisj rest
      (fun g hg => hFree g (List.mem_append_right _ hg)) hFle hpap h
end

/-! ### 2.2 Monomorphic Declaration Synthesis (`rewriteSpecBody`, `mkSpecDecl`, `specializeMod`) -/

mutual
/-- Rewrite higher-order parameter calls `.fvar pId dynArgs` into direct `.const targetFn` calls
and recursive self-calls `.const hoFn selfArgs` into `.const specName`. -/
@[expose] def rewriteSpecBody (hoFn specName targetFn : String) (hoArity paramIdx pId : Nat)
    (capVars : List LcArg) : LcMonoCode → LcMonoCode
  | .let_ y ty (.fvar fnId dynArgs) k =>
    let k' := rewriteSpecBody hoFn specName targetFn hoArity paramIdx pId capVars k
    if fnId == pId && !dynArgs.isEmpty then
      .let_ y ty (.const targetFn (capVars ++ dynArgs)) k'
    else
      .let_ y ty (.fvar fnId dynArgs) k'
  | .let_ y ty (.const callee cArgs) k =>
    let k' := rewriteSpecBody hoFn specName targetFn hoArity paramIdx pId capVars k
    if callee == hoFn && cArgs.length == hoArity &&
        (cArgs[paramIdx]? : Option LcArg) == some (.var pId) then
      .let_ y ty (.const specName (capVars ++ eraseIdxList paramIdx cArgs)) k'
    else
      .let_ y ty (.const callee cArgs) k'
  | .let_ y ty v k =>
    .let_ y ty v (rewriteSpecBody hoFn specName targetFn hoArity paramIdx pId capVars k)
  | .fun_ f ps rTy body k =>
    .fun_ f ps rTy
      (rewriteSpecBody hoFn specName targetFn hoArity paramIdx pId capVars body)
      (rewriteSpecBody hoFn specName targetFn hoArity paramIdx pId capVars k)
  | .jp j ps rTy body k =>
    .jp j ps rTy
      (rewriteSpecBody hoFn specName targetFn hoArity paramIdx pId capVars body)
      (rewriteSpecBody hoFn specName targetFn hoArity paramIdx pId capVars k)
  | .jmp j as => .jmp j as
  | .cases x rTy alts =>
    .cases x rTy (rewriteSpecAlts hoFn specName targetFn hoArity paramIdx pId capVars alts)
  | .ret a => .ret a
  | .unreach ty => .unreach ty

/-- Map `rewriteSpecBody` across `cases` alternatives. -/
@[expose] def rewriteSpecAlts (hoFn specName targetFn : String) (hoArity paramIdx pId : Nat)
    (capVars : List LcArg) : List LcMonoAlt → List LcMonoAlt
  | [] => []
  | .alt layout ps b :: rest =>
    .alt layout ps (rewriteSpecBody hoFn specName targetFn hoArity paramIdx pId capVars b) ::
      rewriteSpecAlts hoFn specName targetFn hoArity paramIdx pId capVars rest
  | .dflt b :: rest =>
    .dflt (rewriteSpecBody hoFn specName targetFn hoArity paramIdx pId capVars b) ::
      rewriteSpecAlts hoFn specName targetFn hoArity paramIdx pId capVars rest
end

/-- Synthesize a monomorphic `LcMonoDecl` from a `SpecEntry` and its source `hoDecl` and
`targetDecl`. -/
@[expose] def mkSpecDecl (e : SpecEntry) (hoDecl targetDecl : LcMonoDecl) : Option LcMonoDecl :=
  match hoDecl.params[e.paramIdx]? with
  | none => none
  | some pFn =>
    let baseId := hoDecl.maxId + 1
    let capTys := (targetDecl.params.take e.numCaps).map (·.ty)
    let capParams := (List.range e.numCaps).zip capTys |>.map fun (i, ty) =>
      ({ id := baseId + i, ty := ty } : LcParam)
    let capVars := capParams.map fun p => LcArg.var p.id
    let remParams := eraseIdxList e.paramIdx hoDecl.params
    let body' := rewriteSpecBody e.hoFn e.specName e.targetFn e.hoArity e.paramIdx
      pFn.id capVars hoDecl.body
    some { name := e.specName, params := capParams ++ remParams, retTy := hoDecl.retTy,
           body := body', inline := hoDecl.inline }

/-- Apply a table of `SpecEntry` specializations across an `LcMonoModule`. -/
@[expose] def specializeModWith (entries : List SpecEntry) (m : LcMonoModule) : LcMonoModule :=
  let rewritten := m.decls.map fun d =>
    { d with body := specializeCode entries [] d.body }
  let synth := entries.filterMap fun e =>
    match m.decls.find? (·.name == e.hoFn), m.decls.find? (·.name == e.targetFn) with
    | some hoD, some tgtD => mkSpecDecl e hoD tgtD
    | _, _ => none
  { m with decls := rewritten ++ synth }

end LeanQbe.T.LeanLCNF.Mono
