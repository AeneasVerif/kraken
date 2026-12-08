module

public import LeanQbe.T.LeanLCNF.Mono.Basic
public import LeanQbe.T.LeanLCNF.Mono.Sem
public import LeanQbe.T.LeanLCNF.Mono.ExplicitBoxing
import LeanQbe.T.LeanLCNF.Sem.PLemmas

/-!
# Verified `ToImpure` Lowering (`LeanQbe.T.LeanLCNF.Mono.ToImpure`)

Verified lowering from boxed, lambda-lifted monomorphic LCNF (`LcMonoModule`) to impure LCNF
(`LcModule`), with `<= std3` soundness theorems:

1. **Decidable Readiness Predicate (`LcMonoModule.isImpureReady`)**:
   Checks zero local `.fun_` declarations and ensures every partial application (`.const f as`
   with `as.length < a`) targets a non-primitive declaration in `m.decls`.
2. **Capture-Safe `toImpure : LcMonoModule → LcModule`**:
   Eliminates `.copy` and 0-arg `.fvar` aliases via a substitution map `σ` while allocating
   strictly fresh impure IDs (`≥ d.maxId + 1`) for every binder, lowering constructors to
   `.ctor` + `.uset`/`.sset`, projections to `.oproj`/`.uproj`/`.sproj`, calls to `.fap`/`.pap`/
   over-application `.fap`+`.ap`, and `Alt.alt` binders to explicit field projections.
3. **Soundness & Composition (`<= std3`)**:
   - `toImpure_arityOf`
   - `toImpure_pmoduleOk : m.isImpureReady = true → MModuleOk Δ m → PModuleOk Δ (toImpure m)`
   - `toImpure_pmoduleOkIdx : m.isImpureReady = true → MModuleOkIdx Δ m → PModuleOkIdx Δ _`
   - `explicitBoxing_impureReady : m.boxedNamesFresh = true → (explicitBoxing m).isImpureReady`
   - `explicitBoxing_toImpure_pmoduleOk`, `_allBoxed`, `_idx`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.LeanLCNF.Mono

open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Sem

/-! ## 1. Impure-Readiness Predicate (`isImpureReady`) -/

/-- Decidable check that a monomorphic value has no illegal partial application. -/
def valImpureReady (m : LcMonoModule) : LcMonoVal → Bool
  | .const f as =>
    if isConstPap m.arityOf f as.length then
      !pIsPrimName f && (m.decls.find? (·.name == f)).isSome
    else true
  | _ => true

mutual
/-- Decidable check that `c` has zero local `.fun_`s and every `pap` targets a non-prim decl. -/
def codeImpureReady (m : LcMonoModule) : LcMonoCode → Bool
  | .let_ _ _ v k => valImpureReady m v && codeImpureReady m k
  | .fun_ _ _ _ _ _ => false
  | .jp _ _ _ b k => codeImpureReady m b && codeImpureReady m k
  | .cases _ _ alts => altsImpureReady m alts
  | .jmp _ _ | .ret _ | .unreach _ => true

def altsImpureReady (m : LcMonoModule) : List LcMonoAlt → Bool
  | [] => true
  | .alt _ _ b :: rest | .dflt b :: rest => codeImpureReady m b && altsImpureReady m rest
end

/-- Module-level readiness predicate for `ToImpure`. -/
def LcMonoModule.isImpureReady (m : LcMonoModule) : Bool :=
  m.decls.all fun d => codeImpureReady m d.body

/-! ## 2. Substitution & Lowering Helpers -/

/-- Look up variable ID `x` in newest-first alias/rename map `σ`, defaulting to `x`. -/
def lookupSub (σ : List (Nat × Nat)) (x : Nat) : Nat :=
  (σ.lookup x).getD x

/-- Apply variable substitution `σ` to an `LcArg`. -/
def subArg (σ : List (Nat × Nat)) : LcArg → LcArg
  | .erased => .erased
  | .var x => .var (lookupSub σ x)

/-- Apply variable substitution `σ` to a list of `LcArg`s. -/
def subArgs (σ : List (Nat × Nat)) : List LcArg → List LcArg
  | [] => []
  | a :: as => subArg σ a :: subArgs σ as

/-- Collect object-field arguments in declaration order (mirroring `collectObjFields`). -/
def collectObjArgs : List LcFieldInfo → List LcArg → List LcArg
  | .object _ _ :: fs, a :: as => a :: collectObjArgs fs as
  | _ :: fs, _ :: as => collectObjArgs fs as
  | _, _ => []

/-- Emit `.uset` / `.sset` scalar-field writes after allocating a non-scalar constructor `x'`. -/
def emitScalarWrites (ci : LcCtor) (x' : Nat) :
    List LcFieldInfo → List LcArg → Nat → (Nat → LcCode) → LcCode
  | .usize uIdx :: fs, a :: as, nextId, k =>
    match a with
    | .var y' => .uset x' uIdx y' (emitScalarWrites ci x' fs as nextId k)
    | .erased =>
      .let_ nextId .erased .erased
        (.uset x' uIdx nextId (emitScalarWrites ci x' fs as (nextId + 1) k))
  | .scalar _ off fty :: fs, a :: as, nextId, k =>
    match a with
    | .var y' => .sset x' (ci.size + ci.usize) off y' fty (emitScalarWrites ci x' fs as nextId k)
    | .erased =>
      .let_ nextId .erased .erased
        (.sset x' (ci.size + ci.usize) off nextId fty
          (emitScalarWrites ci x' fs as (nextId + 1) k))
  | _ :: fs, _ :: as, nextId, k => emitScalarWrites ci x' fs as nextId k
  | _, _, nextId, k => k nextId

/-- Emit left-to-right `.oproj`/`.uproj`/`.sproj` binders for an `Alt.alt` constructor arm. -/
def emitAltProjs (ci : LcCtor) (x' : Nat) :
    List LcFieldInfo → List LcParam → List (Nat × Nat) → Nat →
    (List (Nat × Nat) → Nat → LcCode) → LcCode
  | fi :: fs, p :: ps, σ, nextId, k =>
    let rest := emitAltProjs ci x' fs ps ((p.id, nextId) :: σ) (nextId + 1) k
    match fi with
    | .erased | .void => .let_ nextId p.ty .erased rest
    | .object i _ => .let_ nextId p.ty (.oproj i x') rest
    | .usize i => .let_ nextId p.ty (.uproj i x') rest
    | .scalar _ off fty => .let_ nextId fty (.sproj (ci.size + ci.usize) off x') rest
  | _, _, σ, nextId, k => k σ nextId

/-- Allocate fresh impure parameter IDs for a join point while recording their `σ` bindings. -/
def freshJpParams (σ : List (Nat × Nat)) (nextId : Nat) :
    List LcParam → List LcParam × List (Nat × Nat) × Nat
  | [] => ([], σ, nextId)
  | p :: ps =>
    let (ps', σ', nxt) := freshJpParams ((p.id, nextId) :: σ) (nextId + 1) ps
    ({ id := nextId, ty := p.ty, borrow := p.borrow } :: ps', σ', nxt)

/-! ## 3. Core Lowering (`toImpureCode`, `toImpureAlts`, `toImpureDecl`, `toImpure`) -/

mutual
/-- Lower monomorphic `LcMonoCode` to impure `LcCode` with fresh binder allocation. -/
def toImpureCode (m : LcMonoModule) (σ : List (Nat × Nat)) (nextId : Nat) : LcMonoCode → LcCode
  | .let_ x ty v k =>
    let bindFresh (val : LcVal) : LcCode :=
      .let_ nextId ty val (toImpureCode m ((x, nextId) :: σ) (nextId + 1) k)
    match v with
    | .lit l => bindFresh (.lit l)
    | .erased => bindFresh .erased
    | .copy y => toImpureCode m ((x, lookupSub σ y) :: σ) nextId k
    | .box t y => bindFresh (.box t (lookupSub σ y))
    | .unbox y => bindFresh (.unbox (lookupSub σ y))
    | .proj ci fi y =>
      let y' := lookupSub σ y
      let k' := toImpureCode m ((x, nextId) :: σ) (nextId + 1) k
      match fi with
      | .erased | .void => .let_ nextId ty .erased k'
      | .object i _ => .let_ nextId ty (.oproj i y') k'
      | .usize i => .let_ nextId ty (.uproj i y') k'
      | .scalar _ off fty => .let_ nextId fty (.sproj (ci.size + ci.usize) off y') k'
    | .ctor layout as =>
      if layout.ctor.isScalar then
        bindFresh (.ctor layout.ctor [])
      else
        let as' := subArgs σ as
        let objArgs := collectObjArgs layout.fields as'
        .let_ nextId ty (.ctor layout.ctor objArgs)
          (emitScalarWrites layout.ctor nextId layout.fields as' (nextId + 1) fun nxt =>
            toImpureCode m ((x, nextId) :: σ) nxt k)
    | .const f as =>
      let as' := subArgs σ as
      if f == "outOfBounds._redArg" || pIsPrimName f then
        bindFresh (.fap f as')
      else
        match m.arityOf f with
        | none => bindFresh (.fap f as')
        | some a =>
          if as.length < a then
            bindFresh (.pap f as')
          else if as.length == a then
            bindFresh (.fap f as')
          else if a == 0 then
            .unreach
          else
            .let_ nextId .object (.fap f (as'.take a))
              (.let_ (nextId + 1) ty (.ap nextId (as'.drop a))
                (toImpureCode m ((x, nextId + 1) :: σ) (nextId + 2) k))
    | .fvar f as =>
      if as.isEmpty then
        toImpureCode m ((x, lookupSub σ f) :: σ) nextId k
      else
        bindFresh (.ap (lookupSub σ f) (subArgs σ as))
  | .fun_ _ _ _ _ _ => .unreach
  | .jp j ps _ body k =>
    let (ps', σBody, nxtBody) := freshJpParams σ nextId ps
    .jp j ps' (toImpureCode m σBody nxtBody body) (toImpureCode m σ nextId k)
  | .jmp j as => .jmp j (subArgs σ as)
  | .cases x _ alts => .cases (lookupSub σ x) (toImpureAlts m σ nextId (lookupSub σ x) alts)
  | .ret a => .ret (subArg σ a)
  | .unreach _ => .unreach

/-- Lower monomorphic `LcMonoAlt` alternatives to impure `(LcPat × LcCode)` arms. -/
def toImpureAlts (m : LcMonoModule) (σ : List (Nat × Nat)) (nextId x' : Nat) :
    List LcMonoAlt → List (LcPat × LcCode)
  | [] => []
  | .alt layout ps b :: rest =>
    let arm : LcCode :=
      if layout.fields.length == ps.length then
        emitAltProjs layout.ctor x' layout.fields ps σ nextId fun σ' nxt =>
          toImpureCode m σ' nxt b
      else .unreach
    (.ctor layout.ctor.cidx layout.ctor.name, arm) :: toImpureAlts m σ nextId x' rest
  | .dflt b :: rest => (.dflt, toImpureCode m σ nextId b) :: toImpureAlts m σ nextId x' rest
end

/-- Lower one top-level monomorphic declaration to impure `LcDecl`. -/
def toImpureDecl (m : LcMonoModule) (d : LcMonoDecl) : LcDecl :=
  { name := d.name, params := d.params, retTy := d.retTy,
    body := toImpureCode m [] (d.maxId + 1) d.body }

/-- Lower a full `LcMonoModule` to impure `LcModule`. -/
def toImpure (m : LcMonoModule) : LcModule :=
  { name := m.name, roots := m.roots, decls := m.decls.map (toImpureDecl m),
    externs := m.externs,
    snaps := m.snaps.map fun s => { name := s.name, mono := s.pp, impure := "" } }

end LeanQbe.T.LeanLCNF.Mono

end

/-! ## 4. Arity & Simulation Metatheory (`<= std3`) -/

public section

namespace LeanQbe.T.LeanLCNF.Mono

open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Sem

private theorem find_toImpureDecl_map (m : LcMonoModule) (f : String) :
    ((m.decls.map (toImpureDecl m)).find? (·.name == f)).map (·.params.length) =
      (m.decls.find? (·.name == f)).map (·.params.length) := by
  induction m.decls with
  | nil => rfl
  | cons d _ ih =>
    dsimp only [List.map, List.find?]
    rw [show (toImpureDecl m d).name = d.name from rfl]
    cases d.name == f
    · exact ih
    · rfl

/-- `modArityOf (toImpure m)` agrees with `m.decls` parameter lengths (`<= std3`). -/
theorem toImpure_arityOf (m : LcMonoModule) (f : String) :
    modArityOf (toImpure m) f = (m.decls.find? (·.name == f)).map (·.params.length) :=
  find_toImpureDecl_map m f

private theorem toImpure_arityOf_of_decl {m : LcMonoModule} {f : String}
    (h : (m.decls.find? (·.name == f)).isSome = true) :
    modArityOf (toImpure m) f = m.arityOf f := by
  rw [toImpure_arityOf, LcMonoModule.arityOf]
  cases hf : m.decls.find? (·.name == f) with
  | none => simp [hf] at h
  | some d => rfl

/-! ### Substitution & Fresh-ID Invariants -/

private def SubBound (σ : List (Nat × Nat)) (bound nextId : Nat) : Prop :=
  bound ≤ nextId ∧ ∀ u < bound, lookupSub σ u < nextId

private def SubRel (σ : List (Nat × Nat)) (bound : Nat) (ρ ρ' : PValEnv) : Prop :=
  ∀ u < bound, ρ' (lookupSub σ u) = ρ u

private theorem lookupSub_cons_eq (x y : Nat) (σ : List (Nat × Nat)) :
    lookupSub ((x, y) :: σ) x = y := by
  simp [lookupSub, List.lookup]

private theorem lookupSub_cons_ne {x y u : Nat} (hne : u ≠ x) (σ : List (Nat × Nat)) :
    lookupSub ((x, y) :: σ) u = lookupSub σ u := by
  simp [lookupSub, List.lookup, beq_eq_false_iff_ne.mpr hne]

private theorem subBound_init (bound : Nat) : SubBound [] bound bound :=
  ⟨Nat.le_refl _, fun _ hu => hu⟩

private theorem subRel_init (bound : Nat) (ρ : PValEnv) : SubRel [] bound ρ ρ :=
  fun _ _ => rfl

private theorem subBound_alias {σ : List (Nat × Nat)} {bound nextId x y : Nat}
    (hb : SubBound σ bound nextId) (hy : y < bound) :
    SubBound ((x, lookupSub σ y) :: σ) bound nextId :=
  ⟨hb.1, fun u hu => by
    by_cases hux : u = x
    · subst hux; rw [lookupSub_cons_eq]; exact hb.2 y hy
    · rw [lookupSub_cons_ne hux]; exact hb.2 u hu⟩

private theorem subRel_alias {σ : List (Nat × Nat)} {bound x y : Nat}
    {ρ ρ' : PValEnv} {v : PVal} (hrel : SubRel σ bound ρ ρ') (hy : y < bound)
    (hρy : ρ y = some v) : SubRel ((x, lookupSub σ y) :: σ) bound (ρ.set x v) ρ' := by
  intro u hu; by_cases hux : u = x
  · subst hux; rw [lookupSub_cons_eq, hrel y hy, hρy]; simp [PValEnv.set]
  · rw [lookupSub_cons_ne hux, hrel u hu]; simp [PValEnv.set, hux]

private theorem subBound_fresh {σ : List (Nat × Nat)} {bound nextId x : Nat}
    (hb : SubBound σ bound nextId) :
    SubBound ((x, nextId) :: σ) bound (nextId + 1) :=
  ⟨Nat.le_trans hb.1 (Nat.le_succ _), fun u hu => by
    by_cases hux : u = x
    · subst hux; rw [lookupSub_cons_eq]; exact Nat.lt_succ_self _
    · rw [lookupSub_cons_ne hux]; exact Nat.lt_trans (hb.2 u hu) (Nat.lt_succ_self _)⟩

private theorem subBound_mono {σ : List (Nat × Nat)} {bound n₁ n₂ : Nat}
    (hb : SubBound σ bound n₁) (hle : n₁ ≤ n₂) : SubBound σ bound n₂ :=
  ⟨Nat.le_trans hb.1 hle, fun u hu => Nat.lt_of_lt_of_le (hb.2 u hu) hle⟩

private theorem subRel_fresh {σ : List (Nat × Nat)} {bound nextId x : Nat}
    {ρ ρ' : PValEnv} {v : PVal} (hb : SubBound σ bound nextId) (hrel : SubRel σ bound ρ ρ') :
    SubRel ((x, nextId) :: σ) bound (ρ.set x v) (ρ'.set nextId v) := by
  intro u hu; by_cases hux : u = x
  · subst hux; rw [lookupSub_cons_eq]; simp [PValEnv.set]
  · rw [lookupSub_cons_ne hux]
    have hlt := hb.2 u hu
    simp only [PValEnv.set, show lookupSub σ u ≠ nextId by omega, hux, ↓reduceIte]
    exact hrel u hu

private theorem subRel_agree {σ : List (Nat × Nat)} {bound nextId : Nat}
    {ρ ρ₁ ρ₂ : PValEnv} (hb : SubBound σ bound nextId) (hrel : SubRel σ bound ρ ρ₁)
    (hag : ∀ u < nextId, ρ₂ u = ρ₁ u) : SubRel σ bound ρ ρ₂ :=
  fun u hu => (hag _ (hb.2 u hu)).trans (hrel u hu)

private theorem subArgs_length (σ : List (Nat × Nat)) :
    ∀ as : List LcArg, (subArgs σ as).length = as.length
  | [] => rfl
  | _ :: as => congrArg Nat.succ (subArgs_length σ as)

private theorem subArg_maxId_lt {σ : List (Nat × Nat)} {bound nextId : Nat}
    (hb : SubBound σ bound nextId) (hpos : 0 < nextId) :
    ∀ {a : LcArg}, argMaxId a < bound → argMaxId (subArg σ a) < nextId
  | .erased, _ => hpos
  | .var x, hx => hb.2 x hx

private theorem subArgs_maxId_lt {σ : List (Nat × Nat)} {bound nextId : Nat}
    (hb : SubBound σ bound nextId) (hpos : 0 < nextId) :
    ∀ {as : List LcArg}, argsMaxId as < bound → argsMaxId (subArgs σ as) < nextId
  | [], _ => hpos
  | a :: as, hmax => by
    have ⟨ha, has⟩ := Nat.max_lt.mp hmax
    exact Nat.max_lt.mpr ⟨subArg_maxId_lt hb hpos ha, subArgs_maxId_lt hb hpos has⟩

private theorem subRel_evalArg {σ : List (Nat × Nat)} {bound : Nat}
    {ρ ρ' : PValEnv} (hrel : SubRel σ bound ρ ρ') :
    ∀ {a : LcArg}, argMaxId a < bound → ρ'.evalArg (subArg σ a) = ρ.evalArg a
  | .erased, _ => rfl
  | .var x, hx => hrel x hx

private theorem subRel_evalArgs {σ : List (Nat × Nat)} {bound : Nat}
    {ρ ρ' : PValEnv} (hrel : SubRel σ bound ρ ρ') :
    ∀ {as : List LcArg}, argsMaxId as < bound → ρ'.evalArgs (subArgs σ as) = ρ.evalArgs as
  | [], _ => rfl
  | a :: as, hmax => by
    have ⟨ha, has⟩ := Nat.max_lt.mp hmax
    dsimp only [subArgs, PValEnv.evalArgs]
    rw [subRel_evalArg hrel ha, subRel_evalArgs hrel has]

private theorem evalArgs_length {ρ : PValEnv} :
    ∀ {as : List LcArg} {vs : List PVal}, ρ.evalArgs as = some vs → vs.length = as.length
  | [], _, h => by cases h; rfl
  | a :: as, _, h => by
    dsimp only [PValEnv.evalArgs] at h
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as <;> simp [ha, has] at h
    subst h; exact congrArg Nat.succ (evalArgs_length has)

private theorem evalArgs_take (ρ : PValEnv) :
    ∀ (as : List LcArg) (vs : List PVal) (n : Nat),
      ρ.evalArgs as = some vs → ρ.evalArgs (as.take n) = some (vs.take n)
  | _, _, 0, _ => rfl
  | [], _, _ + 1, h => by cases h; rfl
  | a :: as, _, n + 1, h => by
    dsimp only [PValEnv.evalArgs] at h
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as <;> simp [ha, has] at h
    subst h; dsimp only [List.take, PValEnv.evalArgs]; rw [ha, evalArgs_take ρ as _ n has]

private theorem evalArgs_drop (ρ : PValEnv) :
    ∀ (as : List LcArg) (vs : List PVal) (n : Nat),
      ρ.evalArgs as = some vs → ρ.evalArgs (as.drop n) = some (vs.drop n)
  | _, _, 0, h => h
  | [], _, _ + 1, h => by cases h; rfl
  | a :: as, _, n + 1, h => by
    dsimp only [PValEnv.evalArgs] at h
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as <;> simp [ha, has] at h
    subst h; exact evalArgs_drop ρ as _ n has

private theorem evalArgs_agree_lt {ρ₁ ρ₂ : PValEnv} {bound : Nat} (hag : ∀ u < bound, ρ₁ u = ρ₂ u) :
    ∀ {as : List LcArg}, argsMaxId as < bound → ρ₁.evalArgs as = ρ₂.evalArgs as
  | [], _ => rfl
  | a :: as, hmax => by
    have ⟨ha, has⟩ := Nat.max_lt.mp hmax
    dsimp only [PValEnv.evalArgs]
    have h1 : ρ₁.evalArg a = ρ₂.evalArg a := by
      cases a with
      | erased => rfl
      | var x => exact hag x ha
    rw [h1, evalArgs_agree_lt hag has]

private theorem argsMaxId_drop_le :
    ∀ (as : List LcArg) (n : Nat), argsMaxId (as.drop n) ≤ argsMaxId as
  | _, 0 => Nat.le_refl _
  | [], _ + 1 => Nat.zero_le _
  | _ :: as, n + 1 => Nat.le_trans (argsMaxId_drop_le as n) (Nat.le_max_right ..)

private theorem evalArgs_collectObjArgs {ρ : PValEnv} :
    ∀ (fs : List LcFieldInfo) {as : List LcArg} {vs : List PVal},
      ρ.evalArgs as = some vs →
      ρ.evalArgs (collectObjArgs fs as) = some (collectObjFields fs vs)
  | [], _, _, _ => rfl
  | fi :: _, [], vs, h => by cases h; cases fi <;> rfl
  | fi :: fs, a :: as, _, h => by
    dsimp only [PValEnv.evalArgs] at h
    cases ha : ρ.evalArg a <;> cases has : ρ.evalArgs as <;> simp [ha, has] at h; subst h
    cases fi with
    | object _ _ =>
      dsimp only [collectObjArgs, collectObjFields, PValEnv.evalArgs]
      rw [ha, evalArgs_collectObjArgs fs has]
    | erased | void | usize _ | scalar _ _ _ =>
      exact evalArgs_collectObjArgs fs has

private theorem MFEnv.erase_empty (x : Nat) : MFEnv.empty.erase x = MFEnv.empty := by
  funext i; dsimp only [MFEnv.erase, MFEnv.empty]; split <;> rfl

private theorem MFEnv.eraseList_empty :
    ∀ xs : List Nat, MFEnv.empty.eraseList xs = MFEnv.empty
  | [] => rfl
  | _ :: xs => by dsimp only [MFEnv.eraseList]; rw [MFEnv.erase_empty, MFEnv.eraseList_empty xs]

/-! ### Helper Simulations (`emitScalarWrites`, `emitAltProjs`, `freshJpParams`) -/

private theorem emitScalarWrites_sim {ar : PArity} {Δ : PEnv} {J : PJEnv}
    {Q : PPost} {X : PXPost} {ci : LcCtor} {x' : Nat} :
    ∀ (fs : List LcFieldInfo) (as' : List LcArg) (vs : List PVal)
      (cur finalV : PVal) (nextId : Nat) (ρ_cur : PValEnv) (k : Nat → LcCode),
      x' < nextId → argsMaxId as' < x' → ρ_cur x' = some cur →
      ρ_cur.evalArgs as' = some vs → writeScalarFields ci cur fs vs = some finalV →
      (∀ nxt ρ_end, nextId ≤ nxt → (∀ u < x', ρ_end u = ρ_cur u) → ρ_end x' = some finalV →
        PWp ar Δ J ρ_end Q X (k nxt)) →
      PWp ar Δ J ρ_cur Q X (emitScalarWrites ci x' fs as' nextId k)
  | [], [], vs, cur, finalV, nextId, ρ_cur, k, _, _, hcur, hev, hw, hk => by
    cases hev; injection hw with h; subst h
    exact hk nextId ρ_cur (Nat.le_refl _) (fun _ _ => rfl) hcur
  | [], _ :: _, vs, _, _, _, _, _, _, _, _, hev, hw, _ => by
    have hlen := evalArgs_length hev; cases vs with
    | nil => simp at hlen
    | cons _ _ => cases hw
  | fi :: _, [], vs, _, _, _, _, _, _, _, _, hev, hw, _ => by
    cases hev; cases fi <;> cases hw
  | fi :: fs, a :: as', vs, cur, finalV, nextId, ρ_cur, k, hxN, hmax, hcur, hev, hw, hk => by
    dsimp only [PValEnv.evalArgs] at hev
    cases ha : ρ_cur.evalArg a <;> cases has : ρ_cur.evalArgs as' <;> simp [ha, has] at hev
    subst hev; rename_i v vs'; have ⟨haLt, hasLt⟩ := Nat.max_lt.mp hmax
    have hsetAg : ∀ (nxtV : PVal) u, u < x' → (ρ_cur.set x' nxtV) u = ρ_cur u := fun nxtV u hu => by
      simp [PValEnv.set, show u ≠ x' by omega]
    cases fi with
    | erased | void | object _ _ =>
      exact emitScalarWrites_sim fs as' vs' cur finalV nextId ρ_cur k hxN hasLt hcur has hw hk
    | usize uIdx =>
      dsimp only [writeScalarFields] at hw
      cases hu : cur.setUsize uIdx v <;> simp [hu] at hw; rename_i nxtCur
      cases a with
      | var y' =>
        dsimp only [PValEnv.evalArg] at ha; dsimp only [emitScalarWrites, PWp]
        rw [hcur, ha]; dsimp only; rw [hu]
        refine emitScalarWrites_sim fs as' vs' nxtCur finalV nextId (ρ_cur.set x' nxtCur) k
          hxN hasLt (by simp [PValEnv.set])
          (by rw [evalArgs_agree_lt (hsetAg nxtCur) hasLt, has]) hw fun nxt ρ_end hle hag hfin =>
            hk nxt ρ_end hle (fun u hu => (hag u hu).trans (hsetAg nxtCur u hu)) hfin
      | erased =>
        cases ha; dsimp only [emitScalarWrites, PWp, PVal.wp]
        have h1 : (ρ_cur.set nextId .erased) x' = some cur := by
          simp [PValEnv.set, show x' ≠ nextId by omega, hcur]
        have h2 : (ρ_cur.set nextId .erased) nextId = some .erased := by simp [PValEnv.set]
        rw [h1, h2]; dsimp only; rw [hu]
        have hag2 : ∀ u < x', ((ρ_cur.set nextId .erased).set x' nxtCur) u = ρ_cur u :=
          fun u hu => by simp [PValEnv.set, show u ≠ x' by omega, show u ≠ nextId by omega]
        refine emitScalarWrites_sim fs as' vs' nxtCur finalV (nextId + 1) _ k
          (Nat.lt_succ_of_lt hxN) hasLt (by simp [PValEnv.set])
          (by rw [evalArgs_agree_lt hag2 hasLt, has]) hw fun nxt ρ_end hle hag hfin =>
            hk nxt ρ_end (Nat.le_trans (Nat.le_succ _) hle)
              (fun u hu => (hag u hu).trans (hag2 u hu)) hfin
    | scalar _ off fty =>
      dsimp only [writeScalarFields] at hw
      cases hs : cur.setScalar (ci.size + ci.usize) off fty v <;> simp [hs] at hw; rename_i nxtCur
      cases a with
      | var y' =>
        dsimp only [PValEnv.evalArg] at ha; dsimp only [emitScalarWrites, PWp]
        rw [hcur, ha]; dsimp only; rw [hs]
        refine emitScalarWrites_sim fs as' vs' nxtCur finalV nextId (ρ_cur.set x' nxtCur) k
          hxN hasLt (by simp [PValEnv.set])
          (by rw [evalArgs_agree_lt (hsetAg nxtCur) hasLt, has]) hw fun nxt ρ_end hle hag hfin =>
            hk nxt ρ_end hle (fun u hu => (hag u hu).trans (hsetAg nxtCur u hu)) hfin
      | erased =>
        cases ha; dsimp only [emitScalarWrites, PWp, PVal.wp]
        have h1 : (ρ_cur.set nextId .erased) x' = some cur := by
          simp [PValEnv.set, show x' ≠ nextId by omega, hcur]
        have h2 : (ρ_cur.set nextId .erased) nextId = some .erased := by simp [PValEnv.set]
        rw [h1, h2]; dsimp only; rw [hs]
        have hag2 : ∀ u < x', ((ρ_cur.set nextId .erased).set x' nxtCur) u = ρ_cur u :=
          fun u hu => by simp [PValEnv.set, show u ≠ x' by omega, show u ≠ nextId by omega]
        refine emitScalarWrites_sim fs as' vs' nxtCur finalV (nextId + 1) _ k
          (Nat.lt_succ_of_lt hxN) hasLt (by simp [PValEnv.set])
          (by rw [evalArgs_agree_lt hag2 hasLt, has]) hw fun nxt ρ_end hle hag hfin =>
            hk nxt ρ_end (Nat.le_trans (Nat.le_succ _) hle)
              (fun u hu => (hag u hu).trans (hag2 u hu)) hfin

private theorem emitAltProjs_sim {ar : PArity} {Δ : PEnv} {J : PJEnv}
    {Q : PPost} {X : PXPost} {ci : LcCtor} {xv : PVal} {bound x' : Nat} :
    ∀ (fs : List LcFieldInfo) (ps : List LcParam) (fvs : List PVal)
      (σ : List (Nat × Nat)) (nextId : Nat) (ρ ρ' : PValEnv)
      (k : List (Nat × Nat) → Nat → LcCode),
      SubBound σ bound nextId → SubRel σ bound ρ ρ' →
      x' < nextId → ρ' x' = some xv →
      evalAltFields ci xv fs = some fvs → fvs.length = ps.length →
      (∀ σ' nxt ρ_end, SubBound σ' bound nxt → SubRel σ' bound (ρ.bindAll ps fvs) ρ_end →
        PWp ar Δ J ρ_end Q X (k σ' nxt)) →
      PWp ar Δ J ρ' Q X (emitAltProjs ci x' fs ps σ nextId k)
  | [], [], fvs, σ, nextId, ρ, ρ', k, hb, hrel, _, _, hev, _, hk => by
    cases hev; exact hk σ nextId ρ' hb hrel
  | [], _ :: _, fvs, _, _, _, _, _, _, _, _, _, hev, hlen, _ => by
    cases hev; simp at hlen
  | _ :: _, [], fvs, _, _, _, _, _, _, _, _, _, hev, hlen, _ => by
    have h1 := evalAltFields_length ci xv _ fvs hev
    simp only [List.length_cons, List.length_nil] at h1 hlen; omega
  | fi :: fs, p :: ps, fvs, σ, nextId, ρ, ρ', k, hb, hrel, hxN, hxVal, hev, hlen, hk => by
    dsimp only [evalAltFields] at hev
    cases hpr : evalMonoProj ci fi xv <;> cases hrest : evalAltFields ci xv fs <;>
      simp [hpr, hrest] at hev; subst hev; rename_i fv fvs'
    have hx' : (ρ'.set nextId fv) x' = some xv := by
      simp [PValEnv.set, show x' ≠ nextId by omega, hxVal]
    have hrec : PWp ar Δ J (ρ'.set nextId fv) Q X
        (emitAltProjs ci x' fs ps ((p.id, nextId) :: σ) (nextId + 1) k) :=
      emitAltProjs_sim fs ps fvs' ((p.id, nextId) :: σ) (nextId + 1) (ρ.set p.id fv)
        (ρ'.set nextId fv) k (subBound_fresh hb) (subRel_fresh hb hrel)
        (Nat.lt_succ_of_lt hxN) hx' hrest (Nat.succ.inj hlen) hk
    cases fi with
    | erased | void =>
      dsimp only [evalMonoProj] at hpr; injection hpr with h; subst h; exact hrec
    | object i _ =>
      dsimp only [evalMonoProj] at hpr; dsimp only [emitAltProjs, PWp, PVal.wp]
      rw [hxVal, Option.bind_some, hpr]; exact hrec
    | usize i =>
      dsimp only [evalMonoProj] at hpr; dsimp only [emitAltProjs, PWp, PVal.wp]
      rw [hxVal, Option.bind_some, hpr]; exact hrec
    | scalar _ off fty =>
      dsimp only [evalMonoProj] at hpr; dsimp only [emitAltProjs, PWp, PVal.wp]
      rw [hxVal, Option.bind_some, hpr]; exact hrec

private theorem freshJpParams_props {bound : Nat} :
    ∀ (ps : List LcParam) (σ : List (Nat × Nat)) (nextId : Nat)
      (vs : List PVal) (ρ ρ' : PValEnv),
      SubBound σ bound nextId → SubRel σ bound ρ ρ' → vs.length = ps.length →
      (freshJpParams σ nextId ps).1.length = ps.length ∧
      SubBound (freshJpParams σ nextId ps).2.1 bound (freshJpParams σ nextId ps).2.2 ∧
      SubRel (freshJpParams σ nextId ps).2.1 bound
        (ρ.bindAll ps vs) (ρ'.bindAll (freshJpParams σ nextId ps).1 vs)
  | [], σ, nextId, [], ρ, ρ', hb, hrel, _ => ⟨rfl, hb, hrel⟩
  | [], _, _, _ :: _, _, _, _, _, hlen => nomatch hlen
  | _ :: _, _, _, [], _, _, _, _, hlen => nomatch hlen
  | p :: ps, σ, nextId, v :: vs, ρ, ρ', hb, hrel, hlen => by
    have ⟨hl, hb', hrel'⟩ := freshJpParams_props ps ((p.id, nextId) :: σ) (nextId + 1) vs
      (ρ.set p.id v) (ρ'.set nextId v) (subBound_fresh hb) (subRel_fresh hb hrel)
      (Nat.succ.inj hlen)
    exact ⟨congrArg Nat.succ hl, hb', hrel'⟩

private theorem freshJpParams_length :
    ∀ (ps : List LcParam) (σ : List (Nat × Nat)) (nextId : Nat),
      (freshJpParams σ nextId ps).1.length = ps.length
  | [], _, _ => rfl
  | p :: ps, σ, nextId => congrArg Nat.succ (freshJpParams_length ps ((p.id, nextId) :: σ) _)

/-! ### Main Code & Alt Simulation (`toImpureCode_sim`) -/

mutual
private theorem toImpureCode_sim {m : LcMonoModule} {Δ : PEnv} (bound : Nat) :
    ∀ (c : LcMonoCode) (σ : List (Nat × Nat)) (nextId : Nat),
      c.maxId < bound → codeImpureReady m c = true →
      SubBound σ bound nextId →
      ∀ {J : PJEnv} {ρ ρ' : PValEnv} {Q : PPost} {X : PXPost},
        SubRel σ bound ρ ρ' →
        MWp m.arityOf Δ MFEnv.empty J ρ Q X c →
        PWp (modArityOf (toImpure m)) Δ J ρ' Q X (toImpureCode m σ nextId c)
  | .let_ x ty v k, σ, nextId, hmax, hready, hb, J, ρ, ρ', Q, X, hrel, h => by
    dsimp only [LcMonoCode.maxId, codeImpureReady, MWp, toImpureCode] at hmax hready h ⊢
    have ⟨hxB, hvkB⟩ := Nat.max_lt.mp hmax; have ⟨hvB, hkB⟩ := Nat.max_lt.mp hvkB
    have ⟨hvR, hkR⟩ := Bool.and_eq_true .. |>.mp hready
    have hpos : 0 < nextId := Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le hxB hb.1)
    have hkFresh : ∀ r, MWp m.arityOf Δ (MFEnv.empty.erase x) J (ρ.set x r) Q X k →
        PWp (modArityOf (toImpure m)) Δ J (ρ'.set nextId r) Q X
          (toImpureCode m ((x, nextId) :: σ) (nextId + 1) k) := fun r hwk =>
      toImpureCode_sim bound k ((x, nextId) :: σ) (nextId + 1) hkB hkR (subBound_fresh hb)
        (subRel_fresh hb hrel) (by rwa [MFEnv.erase_empty] at hwk)
    cases v with
    | lit l => cases l <;> exact hkFresh _ h
    | erased => exact hkFresh .erased h
    | copy y =>
      dsimp only [MVal.wp] at h; cases hy : ρ y <;> simp [hy] at h; rename_i r
      exact toImpureCode_sim bound k ((x, lookupSub σ y) :: σ) nextId hkB hkR
        (subBound_alias hb hvB) (subRel_alias hrel hvB hy) (by rwa [MFEnv.erase_empty] at h)
    | box t y =>
      dsimp only [MVal.wp] at h; cases hy : ρ y <;> simp [hy] at h; rename_i yv
      cases hbx : PVal.box t yv <;> simp [hbx] at h; rename_i r
      dsimp only [PWp, PVal.wp]; rw [hrel y hvB, hy, Option.bind_some, hbx]; exact hkFresh r h
    | unbox y =>
      dsimp only [MVal.wp] at h; cases hy : ρ y <;> simp [hy] at h; rename_i yv
      cases hub : PVal.unbox ty yv <;> simp [hub] at h; rename_i r
      dsimp only [PWp, PVal.wp]; rw [hrel y hvB, hy, Option.bind_some, hub]; exact hkFresh r h
    | proj ci fi y =>
      dsimp only [MVal.wp] at h; cases hy : ρ y <;> simp [hy] at h; rename_i xv
      cases hpr : evalMonoProj ci fi xv <;> simp [hpr] at h; rename_i r
      cases fi with
      | erased | void =>
        dsimp only [evalMonoProj] at hpr; injection hpr with hr; subst hr; exact hkFresh .erased h
      | object i _ =>
        dsimp only [evalMonoProj] at hpr; dsimp only [PWp, PVal.wp]
        rw [hrel y hvB, hy, Option.bind_some, hpr]; exact hkFresh r h
      | usize i =>
        dsimp only [evalMonoProj] at hpr; dsimp only [PWp, PVal.wp]
        rw [hrel y hvB, hy, Option.bind_some, hpr]; exact hkFresh r h
      | scalar _ off fty =>
        dsimp only [evalMonoProj] at hpr; dsimp only [PWp, PVal.wp]
        rw [hrel y hvB, hy, Option.bind_some, hpr]; exact hkFresh r h
    | ctor layout as =>
      dsimp only; dsimp only [MVal.wp] at h
      cases has : ρ.evalArgs as <;> simp [has] at h; rename_i vs
      cases hmk : mkMonoCtor ty layout vs <;> simp [hmk] at h; rename_i r
      unfold mkMonoCtor at hmk
      by_cases hlen : vs.length = layout.fields.length
      · rw [ite_eq_right (by simp [hlen])] at hmk
        by_cases hsc : layout.ctor.isScalar = true
        · rw [ite_eq_left hsc] at hmk ⊢; dsimp only [PWp, PVal.wp]
          rw [show ρ'.evalArgs [] = some [] from rfl]; dsimp only; rw [hmk]; exact hkFresh r h
        · rw [ite_eq_right hsc] at hmk ⊢; dsimp only at hmk
          by_cases hsz : (collectObjFields layout.fields vs).length = layout.ctor.size
          · rw [ite_eq_left (beq_iff_eq.mpr hsz)] at hmk
            have has' : ρ'.evalArgs (subArgs σ as) = some vs := by
              rw [subRel_evalArgs hrel hvB, has]
            have hobj : ρ'.evalArgs (collectObjArgs layout.fields (subArgs σ as)) =
                some (collectObjFields layout.fields vs) :=
              evalArgs_collectObjArgs layout.fields has'
            dsimp only [PWp, PVal.wp]; rw [hobj]; dsimp only
            rw [PVal.mkCtor, ite_eq_right hsc, ite_eq_left (beq_iff_eq.mpr hsz)]
            have hmax' := subArgs_maxId_lt hb hpos hvB
            have hag0 : ∀ u < nextId, (ρ'.set nextId (PVal.ctor layout.ctor.cidx
                (collectObjFields layout.fields vs)
                (List.replicate (8 * layout.ctor.usize + layout.ctor.ssize) 0))) u = ρ' u :=
              fun u hu => by simp [PValEnv.set, show u ≠ nextId by omega]
            refine emitScalarWrites_sim layout.fields (subArgs σ as) vs _ r (nextId + 1) _ _
              (Nat.lt_succ_self _) hmax' (by simp [PValEnv.set])
              (by rw [evalArgs_agree_lt hag0 hmax', has']) hmk fun nxt ρ_end hle hag hfin => ?_
            have hrelEnd : SubRel ((x, nextId) :: σ) bound (ρ.set x r) ρ_end := by
              intro u hu; by_cases hux : u = x
              · subst hux; rw [lookupSub_cons_eq, hfin]; simp [PValEnv.set]
              · rw [lookupSub_cons_ne hux]
                rw [hag _ (hb.2 u hu), hag0 _ (hb.2 u hu), hrel u hu]; simp [PValEnv.set, hux]
            exact toImpureCode_sim bound k ((x, nextId) :: σ) nxt hkB hkR
              (subBound_mono (subBound_fresh hb) hle) hrelEnd (by rwa [MFEnv.erase_empty] at h)
          · rw [ite_eq_right (by simp [hsz])] at hmk; cases hmk
      · rw [ite_eq_left (by simp [hlen])] at hmk; cases hmk
    | const f as =>
      dsimp only; dsimp only [MVal.wp] at h
      cases has : ρ.evalArgs as <;> simp [has] at h; rename_i vs
      have hvsLen := evalArgs_length has
      have has' : ρ'.evalArgs (subArgs σ as) = some vs := by rw [subRel_evalArgs hrel hvB, has]
      by_cases hoob : f = "outOfBounds._redArg"
      · have hoobB : (f == "outOfBounds._redArg") = true := beq_iff_eq.mpr hoob
        rw [ite_eq_left hoob] at h; rw [ite_eq_left (by simp [hoobB])]
        dsimp only [PWp, PVal.wp]; rw [has']; dsimp only; rw [ite_eq_left hoobB]
        rcases vs with _ | ⟨dv, _ | _⟩ <;> try exact False.elim h
        exact hkFresh dv h
      · have hoobB : (f == "outOfBounds._redArg") = false := beq_eq_false_iff_ne.mpr hoob
        rw [ite_eq_right hoob] at h
        by_cases hp : pIsPrimName f = true
        · rw [ite_eq_left hp] at h; rw [ite_eq_left (by simp [hoobB, hp])]
          dsimp only [PWp, PVal.wp]; rw [has']; dsimp only
          rw [ite_eq_right (by simp [hoobB]), ite_eq_left hp]
          cases hpr : primP f vs with
          | some r => simp only [hpr] at h ⊢; exact hkFresh r h
          | none =>
            simp only [hpr] at h; cases har : m.arityOf f <;> simp [har] at h
            rename_i a; have hpap : isConstPap m.arityOf f as.length = true := by
              unfold isConstPap; rw [ite_eq_right (by simp [hoobB]), har]
              exact decide_eq_true (by omega : as.length < a)
            dsimp only [valImpureReady] at hvR; rw [ite_eq_left hpap, hp] at hvR; cases hvR
        · rw [ite_eq_right hp] at h; rw [ite_eq_right (by simp [hoobB, hp])]
          cases har : m.arityOf f with
          | none =>
            simp only [har] at h; rcases h with ⟨P, E, hcall, hP, hE⟩
            dsimp only [PWp, PVal.wp]; rw [has']; dsimp only
            rw [ite_eq_right (by simp [hoobB]), ite_eq_right hp]
            exact ⟨P, E, hcall, fun r hr => hkFresh r (hP r hr), hE⟩
          | some a =>
            simp only [har] at h; dsimp only
            by_cases hlt : as.length < a
            · have hltV : vs.length < a := by omega
              rw [ite_eq_left hlt]; rw [ite_eq_left hltV] at h
              have hpap : isConstPap m.arityOf f as.length = true := by
                unfold isConstPap; rw [ite_eq_right (by simp [hoobB]), har]
                exact decide_eq_true hlt
              dsimp only [valImpureReady] at hvR; rw [ite_eq_left hpap] at hvR
              have hdecl := (Bool.and_eq_true .. |>.mp hvR).2
              dsimp only [PWp, PVal.wp]; rw [toImpure_arityOf_of_decl hdecl, har, has']
              dsimp only; rw [ite_eq_left hltV]; exact hkFresh _ h
            · have hgeV : ¬ vs.length < a := by omega
              rw [ite_eq_right hlt]; rw [ite_eq_right hgeV] at h
              by_cases heq : as.length = a
              · have heqV : vs.length = a := by omega
                rw [ite_eq_left (beq_iff_eq.mpr heq)]; rw [ite_eq_left heqV] at h
                rcases h with ⟨P, E, hcall, hP, hE⟩
                dsimp only [PWp, PVal.wp]; rw [has']; dsimp only
                rw [ite_eq_right (by simp [hoobB]), ite_eq_right hp]
                exact ⟨P, E, hcall, fun r hr => hkFresh r (hP r hr), hE⟩
              · have hneV : ¬ vs.length = a := by omega
                rw [ite_eq_right (by simp [heq])]; rw [ite_eq_right hneV] at h
                rcases h with ⟨ha0, P, E, hcall, hP, hE⟩
                rw [ite_eq_right (by simp [ha0])]
                dsimp only [PWp, PVal.wp]
                rw [evalArgs_take ρ' (subArgs σ as) vs a has']; dsimp only
                rw [ite_eq_right (by simp [hoobB]), ite_eq_right hp]
                refine ⟨P, E, hcall, fun r hr => ?_, hE⟩
                have hdropM : argsMaxId ((subArgs σ as).drop a) < nextId :=
                  Nat.lt_of_le_of_lt (argsMaxId_drop_le ..) (subArgs_maxId_lt hb hpos hvB)
                have hagN : ∀ u < nextId, (ρ'.set nextId r) u = ρ' u := fun u hu => by
                  simp [PValEnv.set, show u ≠ nextId by omega]
                rw [show (ρ'.set nextId r) nextId = some r by simp [PValEnv.set],
                  evalArgs_agree_lt hagN hdropM, evalArgs_drop ρ' (subArgs σ as) vs a has']
                refine PApply_conseq (PEnv.le_refl Δ) (fun res hres => ?_) (fun _ hc => hc)
                  r (vs.drop a) (hP r hr)
                have hrel2 : SubRel ((x, nextId + 1) :: σ) bound (ρ.set x res)
                    ((ρ'.set nextId r).set (nextId + 1) res) := by
                  intro u hu; by_cases hux : u = x
                  · subst hux; rw [lookupSub_cons_eq]; simp [PValEnv.set]
                  · rw [lookupSub_cons_ne hux]; have hltU := hb.2 u hu
                    simp only [PValEnv.set, show lookupSub σ u ≠ nextId + 1 by omega,
                      show lookupSub σ u ≠ nextId by omega, hux, ↓reduceIte]
                    exact hrel u hu
                have hb2 : SubBound ((x, nextId + 1) :: σ) bound (nextId + 2) :=
                  subBound_fresh (subBound_mono hb (Nat.le_succ _))
                exact toImpureCode_sim bound k ((x, nextId + 1) :: σ) (nextId + 2) hkB hkR
                  hb2 hrel2 (by rwa [MFEnv.erase_empty] at hres)
    | fvar f as =>
      dsimp only; have ⟨hfB, hasB⟩ := Nat.max_lt.mp hvB; dsimp only [MVal.wp] at h
      cases has : ρ.evalArgs as <;> simp [has, MFEnv.empty] at h; rename_i vs
      cases hf : ρ f <;> simp [hf] at h; rename_i fn
      by_cases hemp : as.isEmpty = true
      · rw [ite_eq_left hemp]
        have hvsNil : vs = [] := by cases as with | nil => cases has; rfl | cons _ _ => cases hemp
        rw [ite_eq_left hvsNil] at h
        exact toImpureCode_sim bound k ((x, lookupSub σ f) :: σ) nextId hkB hkR
          (subBound_alias hb hfB) (subRel_alias hrel hfB hf) (by rwa [MFEnv.erase_empty] at h)
      · rw [ite_eq_right hemp]
        have hvsNe : vs ≠ [] := by
          cases as with
          | nil => exact absurd rfl hemp
          | cons _ _ =>
            have hlen := evalArgs_length has
            cases vs with | nil => simp at hlen | cons _ _ => exact List.cons_ne_nil _ _
        rw [ite_eq_right hvsNe] at h; dsimp only [PWp, PVal.wp]
        rw [hrel f hfB, hf, subRel_evalArgs hrel hasB, has]
        exact PApply_conseq (PEnv.le_refl Δ) (fun r hr => hkFresh r hr) (fun _ hc => hc) fn vs h
  | .fun_ _ _ _ _ _, _, _, _, hready, _, _, _, _, _, _, _, _ => by cases hready
  | .jp j ps _ body k, σ, nextId, hmax, hready, hb, J, ρ, ρ', Q, X, hrel, h => by
    dsimp only [LcMonoCode.maxId, codeImpureReady, MWp, toImpureCode, PWp] at hmax hready h ⊢
    have ⟨_, hbkB⟩ := Nat.max_lt.mp (Nat.max_lt.mp hmax).2
    have ⟨hbodyB, hkB⟩ := Nat.max_lt.mp hbkB
    have ⟨hbR, hkR⟩ := Bool.and_eq_true .. |>.mp hready
    intro Jj hcl'
    have hcl : ∀ as, as.length = ps.length →
        MWp m.arityOf Δ (MFEnv.empty.eraseList (paramIds ps)) (J.set j Jj) (ρ.bindAll ps as)
          Q X body → Jj as := fun as hlen hbody => by
      have ⟨hpl, hb', hrel'⟩ := freshJpParams_props ps σ nextId as ρ ρ' hb hrel hlen
      rw [MFEnv.eraseList_empty] at hbody
      exact hcl' as (hpl.symm ▸ hlen)
        (toImpureCode_sim bound body _ _ hbodyB hbR hb' hrel' hbody)
    exact toImpureCode_sim bound k σ nextId hkB hkR hb hrel (h Jj hcl)
  | .jmp j as, σ, _, hmax, _, _, _, ρ, ρ', _, _, hrel, h => by
    dsimp only [LcMonoCode.maxId, MWp, toImpureCode, PWp] at hmax h ⊢
    rw [subRel_evalArgs hrel (Nat.max_lt.mp hmax).2]; exact h
  | .cases x _ alts, σ, nextId, hmax, hready, hb, _, ρ, ρ', _, _, hrel, h => by
    dsimp only [LcMonoCode.maxId, codeImpureReady, MWp, toImpureCode, PWp] at hmax hready h ⊢
    have ⟨hxB, haltsB⟩ := Nat.max_lt.mp hmax
    cases hx : ρ x <;> simp [hx] at h; rename_i xv
    have hρ'x : ρ' (lookupSub σ x) = some xv := by rw [hrel x hxB, hx]
    rw [hρ'x, Option.bind_some]
    cases htag : xv.tag? <;> simp [htag] at h ⊢
    exact toImpureCtorAlts_sim bound alts σ nextId (lookupSub σ x) haltsB hready hb
      (hb.2 x hxB) hρ'x hrel (toImpureDfltAlts_sim bound alts σ nextId (lookupSub σ x)
        haltsB hready hb hrel) h
  | .ret a, σ, _, hmax, _, _, _, ρ, ρ', _, _, hrel, h => by
    dsimp only [LcMonoCode.maxId, MWp, toImpureCode, PWp] at hmax h ⊢
    rw [subRel_evalArg hrel hmax]; exact h
  | .unreach _, _, _, _, _, _, _, _, _, _, _, _, h => h

private theorem toImpureCtorAlts_sim {m : LcMonoModule} {Δ : PEnv} (bound : Nat) :
    ∀ (alts : List LcMonoAlt) (σ : List (Nat × Nat)) (nextId x' : Nat),
      LcMonoAlt.maxIdList alts < bound → altsImpureReady m alts = true →
      SubBound σ bound nextId → x' < nextId →
      ∀ {J : PJEnv} {ρ ρ' : PValEnv} {Q : PPost} {X : PXPost} {xv : PVal} {tag : Nat}
        {kD kD' : Prop},
        ρ' x' = some xv → SubRel σ bound ρ ρ' → (kD → kD') →
        MWpCtorAlts m.arityOf Δ MFEnv.empty J ρ Q X xv tag alts kD →
        PWpCtorAlts (modArityOf (toImpure m)) Δ J ρ' Q X tag
          (toImpureAlts m σ nextId x' alts) kD'
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hkD, h => hkD h
  | .alt layout ps b :: rest, σ, nextId, x', hmax, hready, hb, hxN,
    _, _, _, _, _, xv, tag, _, _, hxVal, hrel, hkD, h => by
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, altsImpureReady, MWpCtorAlts,
      toImpureAlts, PWpCtorAlts] at hmax hready h ⊢
    have ⟨hpbB, hrB⟩ := Nat.max_lt.mp hmax; have hbB := (Nat.max_lt.mp hpbB).2
    have ⟨hbR, hrR⟩ := Bool.and_eq_true .. |>.mp hready
    by_cases hci : layout.ctor.cidx = tag
    · rw [ite_eq_left hci] at h ⊢; dsimp only [bindAltParams] at h
      cases hev : evalAltFields layout.ctor xv layout.fields <;> simp [hev] at h; rename_i fvs
      by_cases hlen : fvs.length = ps.length
      · rw [ite_eq_left hlen] at h; dsimp only at h
        have hfl : layout.fields.length = ps.length := by
          have := evalAltFields_length layout.ctor xv layout.fields fvs hev; omega
        rw [ite_eq_left (beq_iff_eq.mpr hfl)]; rw [MFEnv.eraseList_empty] at h
        exact emitAltProjs_sim layout.fields ps fvs σ nextId _ _ _ hb hrel hxN hxVal hev hlen
          fun σ' nxt ρ_end hb' hrel' =>
            toImpureCode_sim bound b σ' nxt hbB hbR hb' hrel' h
      · rw [ite_eq_right hlen] at h; exact False.elim h
    · rw [ite_eq_right hci] at h ⊢
      exact toImpureCtorAlts_sim bound rest σ nextId x' hrB hrR hb hxN hxVal hrel hkD h
  | .dflt _ :: rest, σ, nextId, x', hmax, hready, hb, hxN,
    _, _, _, _, _, _, _, _, _, hxVal, hrel, hkD, h => by
    dsimp only [LcMonoAlt.maxIdList, altsImpureReady, MWpCtorAlts, toImpureAlts, PWpCtorAlts]
      at hmax hready h ⊢
    exact toImpureCtorAlts_sim bound rest σ nextId x' (Nat.max_lt.mp hmax).2
      (Bool.and_eq_true .. |>.mp hready).2 hb hxN hxVal hrel hkD h

private theorem toImpureDfltAlts_sim {m : LcMonoModule} {Δ : PEnv} (bound : Nat) :
    ∀ (alts : List LcMonoAlt) (σ : List (Nat × Nat)) (nextId x' : Nat),
      LcMonoAlt.maxIdList alts < bound → altsImpureReady m alts = true →
      SubBound σ bound nextId →
      ∀ {J : PJEnv} {ρ ρ' : PValEnv} {Q : PPost} {X : PXPost},
        SubRel σ bound ρ ρ' →
        MWpDfltAlts m.arityOf Δ MFEnv.empty J ρ Q X alts →
        PWpDfltAlts (modArityOf (toImpure m)) Δ J ρ' Q X (toImpureAlts m σ nextId x' alts)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | .dflt b :: _, σ, nextId, _, hmax, hready, hb, _, _, _, _, _, hrel, h => by
    dsimp only [LcMonoAlt.maxIdList, LcMonoAlt.maxId, altsImpureReady, MWpDfltAlts,
      toImpureAlts, PWpDfltAlts] at hmax hready h ⊢
    exact toImpureCode_sim bound b σ nextId (Nat.max_lt.mp hmax).1
      (Bool.and_eq_true .. |>.mp hready).1 hb hrel h
  | .alt _ _ _ :: rest, σ, nextId, x', hmax, hready, hb, _, _, _, _, _, hrel, h => by
    dsimp only [LcMonoAlt.maxIdList, altsImpureReady, MWpDfltAlts, toImpureAlts, PWpDfltAlts]
      at hmax hready h ⊢
    exact toImpureDfltAlts_sim bound rest σ nextId x' (Nat.max_lt.mp hmax).2
      (Bool.and_eq_true .. |>.mp hready).2 hb hrel h
end

/-! ## 5. Top-Level `ToImpure` Soundness Theorems (`<= std3`) -/

/-- Closed `ToImpure` soundness: `MModuleOk Δ m → PModuleOk Δ (toImpure m)` (`<= std3`). -/
theorem toImpure_pmoduleOk {m : LcMonoModule} {Δ : PEnv}
    (hready : m.isImpureReady = true) (hm : MModuleOk Δ m) :
    PModuleOk Δ (toImpure m) := by
  intro d hd as Q X hlen hcall
  rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
  dsimp only [toImpureDecl] at hlen hcall ⊢
  exact toImpureCode_sim (d₀.maxId + 1) d₀.body [] (d₀.maxId + 1)
    (Nat.lt_succ_of_le (Nat.le_max_right ..))
    (List.all_eq_true.mp hready d₀ hd₀) (subBound_init _) (subRel_init _ _)
    (hm d₀ hd₀ as Q X hlen hcall)

/-- Measure-indexed `ToImpure` soundness for recursive modules (`<= std3`). -/
theorem toImpure_pmoduleOkIdx {m : LcMonoModule} {Δ : Nat → PEnv}
    (hready : m.isImpureReady = true) (hm : MModuleOkIdx Δ m) :
    PModuleOkIdx Δ (toImpure m) := by
  rcases hm with ⟨hmono, hdecls⟩
  refine ⟨hmono, fun k d hd as Q X hlen hcall => ?_⟩
  rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
  dsimp only [toImpureDecl] at hlen hcall ⊢
  exact toImpureCode_sim (d₀.maxId + 1) d₀.body [] (d₀.maxId + 1)
    (Nat.lt_succ_of_le (Nat.le_max_right ..))
    (List.all_eq_true.mp hready d₀ hd₀) (subBound_init _) (subRel_init _ _)
    (hdecls k d₀ hd₀ as Q X hlen hcall)

/-! ## 6. `ExplicitBoxing` → `isImpureReady` & Composed End-to-End Theorems (`<= std3`) -/

private theorem castArgTo_impureReady (m' : LcMonoModule) (vTys : List (Nat × LcTy))
    (nextId : Nat) (a : LcArg) (expTy : LcTy) (k : LcArg → Nat → LcMonoCode)
    (hk : ∀ a' n, codeImpureReady m' (k a' n) = true) :
    codeImpureReady m' (castArgTo vTys nextId a expTy k) = true := by
  unfold castArgTo; cases a with
  | erased => exact hk _ _
  | var _ => dsimp only; split; exact hk _ _; split <;> exact hk _ _

private theorem castArgsTo_impureReady (m' : LcMonoModule) (vTys : List (Nat × LcTy)) :
    ∀ (as : List LcArg) (ts : List LcTy) (nextId : Nat) (k : List LcArg → Nat → LcMonoCode),
      (∀ as' n, as'.length = as.length → codeImpureReady m' (k as' n) = true) →
      codeImpureReady m' (castArgsTo vTys nextId as ts k) = true
  | [], _, _, _, hk => hk [] _ rfl
  | a :: as, [], _, _, hk => hk (a :: as) _ rfl
  | a :: as, t :: ts, nextId, _, hk =>
    castArgTo_impureReady m' vTys nextId a t _ fun a' nxt1 =>
      castArgsTo_impureReady m' vTys as ts nxt1 _ fun as' nxt2 hlen =>
        hk (a' :: as') nxt2 (congrArg Nat.succ hlen)

private theorem castResult_impureReady (m' : LcMonoModule) (x : Nat) (rawTy expTy : LcTy)
    (rhs : LcMonoVal) (nextId : Nat) (k : Nat → LcMonoCode)
    (hrhs : valImpureReady m' rhs = true) (hk : ∀ n, codeImpureReady m' (k n) = true) :
    codeImpureReady m' (castResult x rawTy expTy rhs nextId k) = true := by
  unfold castResult; split
  · dsimp only [codeImpureReady]; rw [hrhs, hk]; rfl
  · split
    · dsimp only [codeImpureReady]; rw [hrhs, hk]; rfl
    · dsimp only [codeImpureReady]; rw [hrhs, hk]; rfl

private theorem boxAltBindersAll_impureReady (m' : LcMonoModule) :
    ∀ (fs : List LcFieldInfo) (ps : List LcParam) (nextId : Nat) (b : LcMonoCode),
      codeImpureReady m' b = true →
      codeImpureReady m' ((boxAltBindersAll fs ps nextId).2.1 b) = true
  | [], _, _, _, hb | _ :: _, [], _, _, hb => hb
  | fi :: fs, p :: ps, nextId, b, hb => by
    dsimp only [boxAltBindersAll, codeImpureReady]
    have hval : valImpureReady m' (if (fieldRawTy fi).isScalar && !p.ty.isScalar then
        .box (fieldRawTy fi) nextId
      else if !(fieldRawTy fi).isScalar && p.ty.isScalar then .unbox nextId
      else .copy nextId) = true := by split; rfl; split <;> rfl
    rw [hval, Bool.true_and]; exact boxAltBindersAll_impureReady m' fs ps (nextId + 1) b hb

private theorem boxConstLet_impureReady {m : LcMonoModule} (hfresh : m.boxedNamesFresh = true)
    (vTys : List (Nat × LcTy)) (nextId x : Nat) (ty : LcTy) (f : String) (as : List LcArg)
    (kCont : Nat → LcMonoCode) (hfMem : f ∈ boxModuleNames m)
    (hpapMem : isConstPap m.arityOf f as.length = true → f ∈ collectPapTargets m)
    (hk : ∀ n, codeImpureReady (explicitBoxing m) (kCont n) = true) :
    codeImpureReady (explicitBoxing m) (boxConstLet m vTys nextId x ty f as kCont) = true := by
  unfold boxConstLet
  have harOrig := explicitBoxing_arityOf_orig m hfresh hfMem
  have hnotPapVal : ∀ (bs : List LcArg), isConstPap m.arityOf f as.length = false →
      bs.length = as.length → valImpureReady (explicitBoxing m) (.const f bs) = true :=
    fun bs hnp hlen => by
      dsimp only [valImpureReady]
      have hnp' : isConstPap (explicitBoxing m).arityOf f bs.length = false := by
        unfold isConstPap at hnp ⊢; rw [harOrig, hlen]; exact hnp
      rw [hnp']; rfl
  by_cases hoob : (f == "outOfBounds._redArg") = true
  · rw [ite_eq_left hoob]; dsimp only [codeImpureReady, valImpureReady, isConstPap]
    simp only [hoob, ↓reduceIte, Bool.false_eq_true, Bool.true_and]; exact hk nextId
  · rw [ite_eq_right hoob]
    by_cases hpap : isConstPap m.arityOf f as.length = true
    · rw [ite_eq_left hpap]
      have hfPap := hpapMem hpap
      have hpapDef := hpap; unfold isConstPap at hpapDef; rw [ite_eq_right hoob] at hpapDef
      cases har : m.arityOf f <;> simp [har] at hpapDef
      have hsm := sigOf_arityOf m f; rw [har] at hsm
      cases hsig : m.sigOf f <;> simp [hsig] at hsm
      rename_i sig; rcases sig with ⟨pts, rty⟩
      have hfind := explicitBoxing_find_wrapper m hfresh hfPap hsig
      refine castArgsTo_impureReady (explicitBoxing m) vTys as _ nextId _ fun as' nxt _ => ?_
      dsimp only [codeImpureReady, valImpureReady]
      rw [hk nxt, Bool.and_true]
      split
      · rw [mkBoxedSym_not_prim, hfind]; rfl
      · rfl
    · rw [ite_eq_right hpap]
      have hnp : isConstPap m.arityOf f as.length = false := Bool.eq_false_iff.mpr hpap
      have hplain : codeImpureReady (explicitBoxing m) (.let_ x ty (.const f as) (kCont nextId)) =
          true := by
        dsimp only [codeImpureReady]; rw [hnotPapVal as hnp rfl, hk nextId]; rfl
      by_cases hp : pIsPrimName f = true
      · rw [ite_eq_left hp]
        cases m.sigOf f with
        | none => exact hplain
        | some sig =>
          dsimp only; split
          · exact castArgsTo_impureReady (explicitBoxing m) vTys as sig.1 nextId _
              fun as' nxt hlen => castResult_impureReady (explicitBoxing m) x sig.2 ty
                (.const f as') nxt kCont (hnotPapVal as' hnp hlen) hk
          · exact hplain
      · rw [ite_eq_right hp]
        cases m.sigOf f with
        | none => exact hplain
        | some sig =>
          dsimp only; split
          · exact castArgsTo_impureReady (explicitBoxing m) vTys as sig.1 nextId _
              fun as' nxt hlen => castResult_impureReady (explicitBoxing m) x sig.2 ty
                (.const f as') nxt kCont (hnotPapVal as' hnp hlen) hk
          · split
            · exact castArgsTo_impureReady (explicitBoxing m) vTys (as.take sig.1.length) sig.1
                nextId _ fun as1 nxt1 hl1 =>
                castArgsTo_impureReady (explicitBoxing m) vTys (as.drop sig.1.length) _ nxt1 _
                  fun as2 nxt2 hl2 =>
                    castResult_impureReady (explicitBoxing m) x .tobject ty (.const f (as1 ++ as2))
                      nxt2 kCont (hnotPapVal (as1 ++ as2) hnp (by
                        rw [List.length_append, hl1, hl2, ← List.length_append,
                          List.take_append_drop])) hk
            · rfl

mutual
private theorem boxCode_impureReady {m : LcMonoModule} (hfresh : m.boxedNamesFresh = true) :
    ∀ (c : LcMonoCode) (vTys : List (Nat × LcTy)) (jpTys : List (Nat × List LcTy))
      (retTy : LcTy) (nextId : Nat),
      (∀ g ∈ codeConsts c, g ∈ boxModuleNames m) →
      (∀ g ∈ codePapTargets m.arityOf c, g ∈ collectPapTargets m) →
      codeImpureReady (explicitBoxing m) (boxCode m vTys jpTys retTy nextId c) = true
  | .let_ x ty v k, vTys, jpTys, retTy, nextId, hconsts, hpaps => by
    dsimp only [codeConsts, codePapTargets, boxCode] at hconsts hpaps ⊢
    have hk : ∀ n, codeImpureReady (explicitBoxing m)
        (boxCode m ((x, ty) :: vTys) jpTys retTy n k) = true := fun n =>
      boxCode_impureReady hfresh k ((x, ty) :: vTys) jpTys retTy n
        (fun g hg => hconsts g (List.mem_append_right _ hg))
        (fun g hg => hpaps g (List.mem_append_right _ hg))
    cases v with
    | lit _ | erased | box _ _ | unbox _ => exact hk nextId
    | copy y =>
      dsimp only [codeImpureReady]; rw [hk nextId, Bool.and_true]
      unfold boxCopyVal; dsimp only; split; rfl; split <;> rfl
    | ctor layout as =>
      dsimp only; split
      · exact hk nextId
      · split
        · exact castArgsTo_impureReady (explicitBoxing m) vTys as _ nextId _ fun _ nxt _ => hk nxt
        · rfl
    | proj ci fi y => exact castResult_impureReady (explicitBoxing m) x _ ty _ nextId _ rfl hk
    | const f as =>
      exact boxConstLet_impureReady hfresh vTys nextId x ty f as _
        (hconsts f (List.mem_append_left _ (List.mem_singleton.mpr rfl)))
        (fun hcc => hpaps f (List.mem_append_left _ (by
          dsimp only [valPapTargets]; rw [ite_eq_left hcc]; exact List.mem_singleton.mpr rfl))) hk
    | fvar f as =>
      dsimp only; split
      · dsimp only [codeImpureReady]; rw [hk nextId, Bool.and_true]
        unfold boxCopyVal; dsimp only; split; rfl; split <;> rfl
      · exact castArgsTo_impureReady (explicitBoxing m) vTys as _ nextId _ fun _ nxt _ =>
          castResult_impureReady (explicitBoxing m) x .tobject ty _ nxt _ rfl hk
  | .fun_ _ _ _ _ _, _, _, _, _, _, _ | .unreach _, _, _, _, _, _, _ => rfl
  | .jp _ _ _ b k, vTys, jpTys, retTy, nextId, hconsts, hpaps => by
    dsimp only [codeConsts, codePapTargets, boxCode, codeImpureReady] at hconsts hpaps ⊢
    rw [boxCode_impureReady hfresh b _ _ retTy nextId
          (fun g hg => hconsts g (List.mem_append_left _ hg))
          (fun g hg => hpaps g (List.mem_append_left _ hg)),
        boxCode_impureReady hfresh k _ _ retTy nextId
          (fun g hg => hconsts g (List.mem_append_right _ hg))
          (fun g hg => hpaps g (List.mem_append_right _ hg))]; rfl
  | .jmp j as, vTys, jpTys, _, nextId, _, _ => by
    dsimp only [boxCode]; cases jpTys.lookup j with
    | none => rfl
    | some pts =>
      exact castArgsTo_impureReady (explicitBoxing m) vTys as pts nextId _ fun _ _ _ => rfl
  | .cases _ _ alts, vTys, jpTys, retTy, nextId, hconsts, hpaps =>
    boxAlts_impureReady hfresh alts vTys jpTys retTy nextId hconsts hpaps
  | .ret a, vTys, _, retTy, nextId, _, _ =>
    castArgTo_impureReady (explicitBoxing m) vTys nextId a retTy _ fun _ _ => rfl

private theorem boxAlts_impureReady {m : LcMonoModule} (hfresh : m.boxedNamesFresh = true) :
    ∀ (alts : List LcMonoAlt) (vTys : List (Nat × LcTy)) (jpTys : List (Nat × List LcTy))
      (retTy : LcTy) (nextId : Nat),
      (∀ g ∈ altsConsts alts, g ∈ boxModuleNames m) →
      (∀ g ∈ altsPapTargets m.arityOf alts, g ∈ collectPapTargets m) →
      altsImpureReady (explicitBoxing m) (boxAlts m vTys jpTys retTy nextId alts) = true
  | [], _, _, _, _, _, _ => rfl
  | .alt layout ps b :: rest, vTys, jpTys, retTy, nextId, hconsts, hpaps => by
    dsimp only [altsConsts, altConsts, altsPapTargets, altPapTargets, boxAlts, altsImpureReady]
      at hconsts hpaps ⊢
    have hr := boxAlts_impureReady hfresh rest vTys jpTys retTy nextId
      (fun g hg => hconsts g (List.mem_append_right _ hg))
      (fun g hg => hpaps g (List.mem_append_right _ hg))
    rw [hr, Bool.and_true]; split
    · exact boxAltBindersAll_impureReady (explicitBoxing m) layout.fields ps nextId _
        (boxCode_impureReady hfresh b _ jpTys retTy _
          (fun g hg => hconsts g (List.mem_append_left _ hg))
          (fun g hg => hpaps g (List.mem_append_left _ hg)))
    · exact boxCode_impureReady hfresh b _ jpTys retTy nextId
        (fun g hg => hconsts g (List.mem_append_left _ hg))
        (fun g hg => hpaps g (List.mem_append_left _ hg))
  | .dflt b :: rest, vTys, jpTys, retTy, nextId, hconsts, hpaps => by
    dsimp only [altsConsts, altConsts, altsPapTargets, altPapTargets, boxAlts, altsImpureReady]
      at hconsts hpaps ⊢
    rw [boxCode_impureReady hfresh b vTys jpTys retTy nextId
          (fun g hg => hconsts g (List.mem_append_left _ hg))
          (fun g hg => hpaps g (List.mem_append_left _ hg)),
        boxAlts_impureReady hfresh rest vTys jpTys retTy nextId
          (fun g hg => hconsts g (List.mem_append_right _ hg))
          (fun g hg => hpaps g (List.mem_append_right _ hg))]; rfl
end

private theorem mkBoxedUnboxes_impureReady (m' : LcMonoModule) (n : Nat) :
    ∀ (i : Nat) (pts : List LcTy) (tail : LcMonoCode),
      codeImpureReady m' tail = true →
      codeImpureReady m' (mkBoxedUnboxes n i pts tail) = true
  | _, [], _, h => h
  | i, t :: pts, tail, h => by
    dsimp only [mkBoxedUnboxes]
    cases t.isScalar <;> exact mkBoxedUnboxes_impureReady m' n (i + 1) pts tail h

/-- `explicitBoxing m` is always `isImpureReady` whenever `m.boxedNamesFresh = true` (`<= std3`). -/
theorem explicitBoxing_impureReady {m : LcMonoModule} (hfresh : m.boxedNamesFresh = true) :
    (explicitBoxing m).isImpureReady = true := by
  dsimp only [LcMonoModule.isImpureReady, explicitBoxing]
  rw [List.all_eq_true]; intro d hd
  rcases List.mem_append.mp hd with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨d₀, hd₀, rfl⟩
    exact boxCode_impureReady hfresh d₀.body _ [] d₀.retTy _
      (fun _ hg => List.mem_append_right _ (List.mem_flatMap.mpr ⟨d₀, hd₀, hg⟩))
      (fun _ hg => mem_dedupStr_iff.mpr (List.mem_flatMap.mpr ⟨d₀, hd₀, hg⟩))
  · rcases mem_synthBoxedWrappers_exists h2 with ⟨f, _, pts, rty, hsig, rfl⟩
    dsimp only [mkBoxedWrapper]
    refine mkBoxedUnboxes_impureReady (explicitBoxing m) pts.length 0 pts _ ?_
    dsimp only [codeImpureReady, valImpureReady]
    have har : (explicitBoxing m).arityOf f = some pts.length := by
      rw [explicitBoxing_arityOf_orig m hfresh (sigOf_mem_boxModuleNames hsig),
        ← sigOf_arityOf m f, hsig]; rfl
    have hnp : isConstPap (explicitBoxing m).arityOf f (mkBoxedCallArgs pts.length 0 pts).length =
        false := by
      unfold isConstPap; rw [har, mkBoxedCallArgs_length]
      split
      · rfl
      · exact decide_eq_false (Nat.lt_irrefl _)
    rw [hnp]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and]; cases rty.isScalar <;> rfl

/-- Composed `ExplicitBoxing → ToImpure` soundness (`<= std3`). -/
theorem explicitBoxing_toImpure_pmoduleOk {m : LcMonoModule} {Δ : PEnv}
    (hfresh : m.boxedNamesFresh = true) (hwf : m.boxTypedWf = true)
    (hprimSig : PrimSigOk m) (hΔfresh : BoxFreshEnv m Δ)
    (hΔty : EnvBoxTyped m Δ) (hprim : PrimPapOk m Δ) (hm : MModuleOk Δ m) :
    PModuleOk (boxEnv m Δ) (toImpure (explicitBoxing m)) :=
  toImpure_pmoduleOk (explicitBoxing_impureReady hfresh)
    (explicitBoxing_sim hfresh hwf hprimSig hΔfresh hΔty hprim hm)

/-- Composed all-boxed `ExplicitBoxing → ToImpure` soundness (`<= std3`). -/
theorem explicitBoxing_toImpure_pmoduleOk_allBoxed {m : LcMonoModule} {Δ : PEnv}
    (hfresh : m.boxedNamesFresh = true) (hall : m.isAllBoxed = true)
    (hΔfresh : BoxFreshEnv m Δ) (hprim : PrimPapOk m Δ)
    (har : ∀ f pts rty, m.sigOf f = some (pts, rty) →
      ∀ as Q X, Δ f as Q X → as.length = pts.length)
    (hm : MModuleOk Δ m) :
    PModuleOk (boxEnv m Δ) (toImpure (explicitBoxing m)) :=
  toImpure_pmoduleOk (explicitBoxing_impureReady hfresh)
    (explicitBoxing_sim_allBoxed hfresh hall hΔfresh hprim har hm)

/-- Composed measure-indexed `ExplicitBoxing → ToImpure` soundness (`<= std3`). -/
theorem explicitBoxing_toImpure_pmoduleOk_idx {m : LcMonoModule} {Δ : Nat → PEnv}
    (hfresh : m.boxedNamesFresh = true) (hwf : m.boxTypedWf = true)
    (hprimSig : PrimSigOk m) (hΔfresh : ∀ k, BoxFreshEnv m (Δ k))
    (hΔty : ∀ k, EnvBoxTyped m (Δ k)) (hprim : ∀ k, PrimPapOk m (Δ k))
    (hm : MModuleOkIdx Δ m) :
    PModuleOkIdx (boxEnvIdx m Δ) (toImpure (explicitBoxing m)) :=
  toImpure_pmoduleOkIdx (explicitBoxing_impureReady hfresh)
    (explicitBoxing_sim_idx hfresh hwf hprimSig hΔfresh hΔty hprim hm)

end LeanQbe.T.LeanLCNF.Mono

end
