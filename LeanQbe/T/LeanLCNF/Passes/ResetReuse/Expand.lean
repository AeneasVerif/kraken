module

public import LeanQbe.T.LeanLCNF.Basic
public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.Insert

/-!
# Pure `expandResetReuse` Compiler Pass for Impure `LeanLCNF` (`Passes.ResetReuse.Expand`)

Total, kernel-reducible implementation of Lean 4's `ExpandResetReuse` pass
(`Lean.Compiler.IR.ExpandResetReuse` / `Lean.Compiler.LCNF.ExpandResetReuse`), lowering
abstract `LcVal.reset` / `LcVal.reuse` pairs into explicit reference-count checks
(`LcVal.isShared`), join points, fast-path in-place mutations (`oset`, `uset`, `sset`,
`setTag`, `del`, field `dec`), and slow-path fresh `.ctor` allocations:

1. **Fast-path field release (`releaseFieldsM`)**: when `!isShared orig` (`m_rc == 1`), projects
   and decrements each of the `n` object fields of `orig` and overwrites each slot with `.erased`
   (`1#64`), passing `orig` and `shVar = 0#8` to `resetJp`.
2. **Slow-path parent release**: when `isShared orig` (`m_rc != 1`), decrements `orig` as an
   unchecked heap `.object` (`dec origObj 1 false`) and passes `.erased` (`1#64`) and
   `shVar = 1#8` to `resetJp`.
3. **Continuation expansion (`processResetContM`)**: inside `resetJp (tok, shParam)`, rewrites
   `.dec tok 1` into `.del tok` (`lcnf_free_obj` on the empty shell) and expands
   `let z := reuse tok ci upd args; k'` into `reuseJp (z)` dispatching on `shParam`:
   fast-path `(if upd then setTag tok ci.cidx) + oset tok 0 args[0] ...` vs
   slow-path `let fresh := ctor ci args` (followed by any `.uset`/`.sset` scalar updates on `z`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.ResetReuse

open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Passes

/-! ## 1. Fast-Path Field Release and `oset` Chain Builders -/

/-- Emit sequential `oset tok idx a` writes for `args` starting at field `idx`. -/
@[expose] def osetChain (tok idx : Nat) : List LcArg → LcCode → LcCode
  | [], k => k
  | a :: as, k => .oset tok idx a (osetChain tok (idx + 1) as k)

/-- Release `rem` object fields of an exclusive cell `orig` starting at `fi`: project field `fi`,
decrement it (`dec tmp 1 true`), and overwrite slot `fi` with `.erased` (`1#64`). -/
@[expose] def releaseFieldsM (orig fi rem : Nat) (k : LcCode) : PassM LcCode :=
  match rem with
  | 0 => pure k
  | r + 1 => do
    let tmp ← freshId
    let rest ← releaseFieldsM orig (fi + 1) r k
    pure (.let_ tmp .tobject (.oproj fi orig)
      (.dec tmp 1 true
        (.oset orig fi .erased rest)))

/-! ## 2. Continuation Expander (`processResetContM`) -/

mutual
/-- Expand all matching `.reuse tok ...` and `.dec tok 1 ...` sites for reset token `tok`
(guarded by `shParam : .uint8 := isShared orig`) across an already-inner-expanded continuation. -/
@[expose] def processResetContM (tok orig shParam : Nat) : LcCode → PassM LcCode
  | .dec y n chk k => do
    let k' ← processResetContM tok orig shParam k
    if y == tok && n == 1 then
      pure (.del tok k')
    else
      pure (.dec y n chk k')
  | .let_ z ty (.reuse y ci upd args) k => do
    let k' ← processResetContM tok orig shParam k
    if y == tok then
      let reuseJp ← freshId
      let freshAlloc ← freshId
      let sets := osetChain tok 0 args (.jmp reuseJp [.var tok])
      let fast := if upd then .setTag tok ci.cidx sets else sets
      let slow : LcCode :=
        .let_ freshAlloc ty (.ctor ci args) (.jmp reuseJp [.var freshAlloc])
      pure <|
        .jp reuseJp [{ id := z, ty := ty }] k'
          (.cases shParam
            [ (.ctor 0 "Bool.false", fast)
            , (.ctor 1 "Bool.true", slow) ])
    else
      pure (.let_ z ty (.reuse y ci upd args) k')
  | .let_ z ty v k => do
    if z == tok then
      pure (.let_ z ty v k)
    else
      pure (.let_ z ty v (← processResetContM tok orig shParam k))
  | .jp j ps body k => do
    let k' ← processResetContM tok orig shParam k
    if ps.any (·.id == tok) then
      pure (.jp j ps body k')
    else
      let body' ← processResetContM tok orig shParam body
      pure (.jp j ps body' k')
  | .cases discr alts => do
    pure (.cases discr (← processResetContAltsM tok orig shParam alts))
  | .oset x i y k => do
    pure (.oset x i y (← processResetContM tok orig shParam k))
  | .uset x i y k => do
    pure (.uset x i y (← processResetContM tok orig shParam k))
  | .sset x n off y ty k => do
    pure (.sset x n off y ty (← processResetContM tok orig shParam k))
  | .setTag x cidx k => do
    pure (.setTag x cidx (← processResetContM tok orig shParam k))
  | .inc x n chk k => do
    pure (.inc x n chk (← processResetContM tok orig shParam k))
  | .del x k => do
    pure (.del x (← processResetContM tok orig shParam k))
  | c => pure c

/-- Map `processResetContM` across `cases` alternatives. -/
@[expose] def processResetContAltsM (tok orig shParam : Nat) :
    List (LcPat × LcCode) → PassM (List (LcPat × LcCode))
  | [] => pure []
  | (pat, b) :: rest => do
    let b' ← processResetContM tok orig shParam b
    let rest' ← processResetContAltsM tok orig shParam rest
    pure ((pat, b') :: rest')
end

/-! ## 3. Main `expandResetReuse` Pass -/

mutual
/-- Expand all `.reset`/`.reuse` pairs in `c` bottom-up using fresh IDs from `PassM`. -/
@[expose] def expandResetReuseM : LcCode → PassM LcCode
  | .let_ tok ty (.reset n orig) k => do
    let kExp ← expandResetReuseM k
    if !ty.isScalar && ty.width == 64 && tok != orig then
      let resetJp ← freshId
      let shParam ← freshId
      let shVar ← freshId
      let origObj ← freshId
      let kProc ← processResetContM tok orig shParam kExp
      let fast ← releaseFieldsM orig 0 n (.jmp resetJp [.var orig, .var shVar])
      let slow : LcCode :=
        .let_ origObj .object (.box .object orig)
          (.dec origObj 1 false (.jmp resetJp [.erased, .var shVar]))
      pure <|
        .jp resetJp [{ id := tok, ty := ty }, { id := shParam, ty := .uint8 }]
          kProc
          (.let_ shVar .uint8 (.isShared orig)
            (.cases shVar
              [ (.ctor 0 "Bool.false", fast)
              , (.ctor 1 "Bool.true", slow) ]))
    else
      pure (.let_ tok ty (.reset n orig) kExp)
  | .let_ x ty v k => do
    pure (.let_ x ty v (← expandResetReuseM k))
  | .jp j ps body k => do
    let body' ← expandResetReuseM body
    let k' ← expandResetReuseM k
    pure (.jp j ps body' k')
  | .cases x alts => do
    pure (.cases x (← expandAltsM alts))
  | .oset x i y k => do pure (.oset x i y (← expandResetReuseM k))
  | .uset x i y k => do pure (.uset x i y (← expandResetReuseM k))
  | .sset x n off y ty k => do pure (.sset x n off y ty (← expandResetReuseM k))
  | .setTag x cidx k => do pure (.setTag x cidx (← expandResetReuseM k))
  | .inc x n chk k => do pure (.inc x n chk (← expandResetReuseM k))
  | .dec x n chk k => do pure (.dec x n chk (← expandResetReuseM k))
  | .del x k => do pure (.del x (← expandResetReuseM k))
  | c => pure c

/-- Map `expandResetReuseM` over `cases` alternatives. -/
@[expose] def expandAltsM : List (LcPat × LcCode) → PassM (List (LcPat × LcCode))
  | [] => pure []
  | (pat, b) :: rest => do
    let b' ← expandResetReuseM b
    let rest' ← expandAltsM rest
    pure ((pat, b') :: rest')
end

section ExpandStepEqs
section Process
variable {tok orig shParam : Nat}

theorem processResetContM_eq_1 {y n : Nat} {chk : Bool} {k : LcCode} :
    processResetContM tok orig shParam (.dec y n chk k) = (
      do
      let k' ← processResetContM tok orig shParam k
      if y == tok && n == 1 then pure (.del tok k') else pure (.dec y n chk k')) := rfl
theorem processResetContM_eq_2 {z : Nat} {ty : LcTy} {y : Nat} {ci : LcCtor} {upd : Bool}
    {args : List LcArg} {k : LcCode} :
    processResetContM tok orig shParam (.let_ z ty (.reuse y ci upd args) k) = (
      do
      let k' ← processResetContM tok orig shParam k
      if y == tok then
        let reuseJp ← freshId
        let freshAlloc ← freshId
        let sets := osetChain tok 0 args (.jmp reuseJp [.var tok])
        let fast := if upd then .setTag tok ci.cidx sets else sets
        let slow : LcCode :=
          .let_ freshAlloc ty (.ctor ci args) (.jmp reuseJp [.var freshAlloc])
        pure <|
          .jp reuseJp [{ id := z, ty := ty }] k'
            (.cases shParam [(.ctor 0 "Bool.false", fast), (.ctor 1 "Bool.true", slow)])
      else pure (.let_ z ty (.reuse y ci upd args) k')) := rfl
theorem processResetContM_eq_3 (tok orig shParam z : Nat) (ty : LcTy) (v : LcVal) (k : LcCode)
    (hnr : ∀ y ci u as, v ≠ .reuse y ci u as) :
    processResetContM tok orig shParam (.let_ z ty v k) =
      (if z == tok then pure (.let_ z ty v k)
       else do pure (.let_ z ty v (← processResetContM tok orig shParam k))) := by
  cases v <;> first | rfl | exact False.elim (hnr _ _ _ _ rfl)
theorem processResetContM_eq_4 {j : Nat} {ps : List LcParam} {body k : LcCode} :
    processResetContM tok orig shParam (.jp j ps body k) = (
      do
      let k' ← processResetContM tok orig shParam k
      if ps.any (·.id == tok) then pure (.jp j ps body k')
      else
        let body' ← processResetContM tok orig shParam body
        pure (.jp j ps body' k')) := rfl
theorem processResetContM_eq_5 {discr : Nat} {alts : List (LcPat × LcCode)} :
    processResetContM tok orig shParam (.cases discr alts) = (
      do
      pure (.cases discr (← processResetContAltsM tok orig shParam alts))) := rfl
theorem processResetContM_eq_6 {x i : Nat} {y : LcArg} {k : LcCode} :
    processResetContM tok orig shParam (.oset x i y k) = (
      do
      pure (.oset x i y (← processResetContM tok orig shParam k))) := rfl
theorem processResetContM_eq_7 {x i y : Nat} {k : LcCode} :
    processResetContM tok orig shParam (.uset x i y k) = (
      do
      pure (.uset x i y (← processResetContM tok orig shParam k))) := rfl
theorem processResetContM_eq_8 {x n off y : Nat} {ty : LcTy} {k : LcCode} :
    processResetContM tok orig shParam (.sset x n off y ty k) = (
      do
      pure (.sset x n off y ty (← processResetContM tok orig shParam k))) := rfl
theorem processResetContM_eq_9 {x cidx : Nat} {k : LcCode} :
    processResetContM tok orig shParam (.setTag x cidx k) = (
      do
      pure (.setTag x cidx (← processResetContM tok orig shParam k))) := rfl
theorem processResetContM_eq_10 {x n : Nat} {chk : Bool} {k : LcCode} :
    processResetContM tok orig shParam (.inc x n chk k) = (
      do
      pure (.inc x n chk (← processResetContM tok orig shParam k))) := rfl
theorem processResetContM_eq_11 {x : Nat} {k : LcCode} :
    processResetContM tok orig shParam (.del x k) = (
      do
      pure (.del x (← processResetContM tok orig shParam k))) := rfl
theorem processResetContAltsM_eq_1 :
    processResetContAltsM tok orig shParam [] = pure [] := rfl
theorem processResetContAltsM_eq_2 {pat : LcPat} {b : LcCode} {rest : List (LcPat × LcCode)} :
    processResetContAltsM tok orig shParam ((pat, b) :: rest) = (
      do
      let b' ← processResetContM tok orig shParam b
      let rest' ← processResetContAltsM tok orig shParam rest
      pure ((pat, b') :: rest')) := rfl
end Process

theorem expandResetReuseM_eq_1 {tok : Nat} {ty : LcTy} {n orig : Nat} {k : LcCode} :
    expandResetReuseM (.let_ tok ty (.reset n orig) k) = (
      do
      let kExp ← expandResetReuseM k
      if !ty.isScalar && ty.width == 64 && tok != orig then
        let resetJp ← freshId
        let shParam ← freshId
        let shVar ← freshId
        let origObj ← freshId
        let kProc ← processResetContM tok orig shParam kExp
        let fast ← releaseFieldsM orig 0 n (.jmp resetJp [.var orig, .var shVar])
        let slow : LcCode :=
          .let_ origObj .object (.box .object orig)
            (.dec origObj 1 false (.jmp resetJp [.erased, .var shVar]))
        pure <|
          .jp resetJp [{ id := tok, ty := ty }, { id := shParam, ty := .uint8 }]
            kProc
            (.let_ shVar .uint8 (.isShared orig)
              (.cases shVar [(.ctor 0 "Bool.false", fast), (.ctor 1 "Bool.true", slow)]))
      else pure (.let_ tok ty (.reset n orig) kExp)) := rfl
theorem expandResetReuseM_eq_2 (x : Nat) (ty : LcTy) (v : LcVal) (k : LcCode)
    (hnr : ∀ m o, v ≠ .reset m o) :
    expandResetReuseM (.let_ x ty v k) = (do pure (.let_ x ty v (← expandResetReuseM k))) := by
  cases v <;> first | rfl | exact False.elim (hnr _ _ rfl)
theorem expandResetReuseM_eq_3 {j : Nat} {ps : List LcParam} {body k : LcCode} :
    expandResetReuseM (.jp j ps body k) = (
      do
      let body' ← expandResetReuseM body
      let k' ← expandResetReuseM k
      pure (.jp j ps body' k')) := rfl
theorem expandResetReuseM_eq_4 {x : Nat} {alts : List (LcPat × LcCode)} :
    expandResetReuseM (.cases x alts) = (
      do pure (.cases x (← expandAltsM alts))) := rfl
theorem expandResetReuseM_eq_5 {x i : Nat} {y : LcArg} {k : LcCode} :
    expandResetReuseM (.oset x i y k) = (
      do pure (.oset x i y (← expandResetReuseM k))) := rfl
theorem expandResetReuseM_eq_6 {x i y : Nat} {k : LcCode} :
    expandResetReuseM (.uset x i y k) = (
      do pure (.uset x i y (← expandResetReuseM k))) := rfl
theorem expandResetReuseM_eq_7 {x n off y : Nat} {ty : LcTy} {k : LcCode} :
    expandResetReuseM (.sset x n off y ty k) = (
      do
      pure (.sset x n off y ty (← expandResetReuseM k))) := rfl
theorem expandResetReuseM_eq_8 {x cidx : Nat} {k : LcCode} :
    expandResetReuseM (.setTag x cidx k) = (
      do pure (.setTag x cidx (← expandResetReuseM k))) := rfl
theorem expandResetReuseM_eq_9 {x n : Nat} {chk : Bool} {k : LcCode} :
    expandResetReuseM (.inc x n chk k) = (
      do pure (.inc x n chk (← expandResetReuseM k))) := rfl
theorem expandResetReuseM_eq_10 {x n : Nat} {chk : Bool} {k : LcCode} :
    expandResetReuseM (.dec x n chk k) = (
      do pure (.dec x n chk (← expandResetReuseM k))) := rfl
theorem expandResetReuseM_eq_11 {x : Nat} {k : LcCode} :
    expandResetReuseM (.del x k) = (
      do pure (.del x (← expandResetReuseM k))) := rfl
theorem expandAltsM_eq_1 : expandAltsM [] = pure [] := rfl
theorem expandAltsM_eq_2 {pat : LcPat} {b : LcCode} {rest : List (LcPat × LcCode)} :
    expandAltsM ((pat, b) :: rest) = (
      do
      let b' ← expandResetReuseM b
      let rest' ← expandAltsM rest
      pure ((pat, b') :: rest')) := rfl
end ExpandStepEqs

/-- Pure `expandResetReuseAt` parameterized by an explicit fresh-ID starting counter. -/
@[expose] def expandResetReuseAt (c : LcCode) (nextId : Nat) : LcCode × Nat :=
  (expandResetReuseM c).run nextId

/-- Pure `expandResetReuse : LcCode → LcCode` pass matching Lean 4's `ExpandResetReuse`,
expanding all `reset`/`reuse` pairs into `isShared`-guarded fast-path in-place mutations vs
slow-path fresh `.ctor` allocations. -/
@[expose] def expandResetReuse (c : LcCode) : LcCode :=
  (expandResetReuseAt c (codeMaxId c + 1)).1

/-- Declaration-level `expandResetReuse`, seeding fresh IDs above all parameter and body IDs. -/
@[expose] def expandResetReuseDecl (d : LcDecl) : LcDecl :=
  { d with body := (expandResetReuseAt d.body (declMaxId d + 1)).1 }

/-- Module-level `expandResetReuse`. -/
@[expose] def expandResetReuseMod (m : LcModule) : LcModule :=
  { m with decls := m.decls.map expandResetReuseDecl }

/-- Composed two-stage FBIP (`insertResetReuse` + `expandResetReuse`) transformation on `LcCode`. -/
@[expose] def fbipCode (c : LcCode) : LcCode :=
  expandResetReuse (insertResetReuse c)

/-- Composed two-stage FBIP transformation on an `LcDecl`. -/
@[expose] def fbipDecl (ctors : List LcCtor) (d : LcDecl) : LcDecl :=
  expandResetReuseDecl (insertResetReuseDecl ctors d)

/-- Composed two-stage FBIP transformation on an `LcModule`. -/
@[expose] def fbipMod (m : LcModule) : LcModule :=
  expandResetReuseMod (insertResetReuseMod m)

/-! ## 4. Well-Scopedness, Identity on `.reset`-Free Code, and `codeMaxId` Bounds -/

/-- Whether `LcVal` is a `.reset` instruction. -/
@[expose] def valIsReset : LcVal → Bool
  | .reset _ _ => true
  | _ => false

mutual
/-- Whether `LcCode` contains any `.reset` instruction. -/
@[expose] def codeHasReset : LcCode → Bool
  | .let_ _ _ v k => valIsReset v || codeHasReset k
  | .jp _ _ body k => codeHasReset body || codeHasReset k
  | .cases _ alts => altsHasReset alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeHasReset k
  | .jmp _ _ | .ret _ | .unreach => false

@[expose] def altsHasReset : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeHasReset b || altsHasReset rest
end

mutual
/-- Every `.reset` binder has `!ty.isScalar && ty.width == 64 && tok != orig` with
`NoTokenDec1 tok k`, and every `.reuse` binder has `!ty.isScalar && ty.width == 64`. -/
@[expose] def ResetContWf : LcCode → Bool
  | .let_ tok ty (.reset _ orig) k =>
    !ty.isScalar && ty.width == 64 && tok != orig && NoTokenDec1 tok k && ResetContWf k
  | .let_ _ ty (.reuse _ _ _ _) k =>
    !ty.isScalar && ty.width == 64 && ResetContWf k
  | .let_ _ _ _ k => ResetContWf k
  | .jp _ _ body k => ResetContWf body && ResetContWf k
  | .cases _ alts => altsResetContWf alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => ResetContWf k
  | .jmp _ _ | .ret _ | .unreach => true

@[expose] def altsResetContWf : List (LcPat × LcCode) → Bool
  | [] => true
  | (_, b) :: rest => ResetContWf b && altsResetContWf rest

/-- Active reset token `tok` is never decremented via `.dec tok 1` nor shadowed by a `.reuse`
binder before being shadowed or consumed. -/
@[expose] def NoTokenDec1 (tok : Nat) : LcCode → Bool
  | .dec y m _ k => !(y == tok && m == 1) && NoTokenDec1 tok k
  | .let_ z _ (.reuse _ _ _ _) k => (z != tok) && NoTokenDec1 tok k
  | .let_ z _ _ k => (z == tok) || NoTokenDec1 tok k
  | .jp _ ps body k => (ps.any (·.id == tok) || NoTokenDec1 tok body) && NoTokenDec1 tok k
  | .cases _ alts => altsNoTokenDec1 tok alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .del _ k => NoTokenDec1 tok k
  | .jmp _ _ | .ret _ | .unreach => true

@[expose] def altsNoTokenDec1 (tok : Nat) : List (LcPat × LcCode) → Bool
  | [] => true
  | (_, b) :: rest => NoTokenDec1 tok b && altsNoTokenDec1 tok rest
end

mutual
/-- `expandResetReuseM` is the exact identity on any `LcCode` containing no `.reset`. -/
theorem expandResetReuseM_id_of_noReset :
    ∀ (c : LcCode) (seed : Nat), codeHasReset c = false →
      (expandResetReuseM c).run seed = (c, seed)
  | .let_ z ty v k, seed, h => by
    simp only [codeHasReset, Bool.or_eq_false_iff] at h
    by_cases hres : ∃ m o, v = .reset m o
    · rcases hres with ⟨m, o, rfl⟩
      simp [valIsReset] at h
    · have hnr : ∀ m o, v ≠ .reset m o := fun m o hm => hres ⟨m, o, hm⟩
      rw [expandResetReuseM_eq_2 _ _ _ _ hnr, passM_bind_run,
        expandResetReuseM_id_of_noReset k seed h.2, passM_pure_run]
  | .jp j ps body k, seed, h => by
    simp only [codeHasReset, Bool.or_eq_false_iff] at h
    rw [expandResetReuseM_eq_3, passM_bind_run, expandResetReuseM_id_of_noReset body seed h.1,
      passM_bind_run, expandResetReuseM_id_of_noReset k seed h.2, passM_pure_run]
  | .cases x alts, seed, h => by
    simp only [codeHasReset] at h
    rw [expandResetReuseM_eq_4, passM_bind_run, expandAltsM_id_of_noReset alts seed h,
      passM_pure_run]
  | .oset x i y k, seed, h => by
    rw [expandResetReuseM_eq_5, passM_bind_run, expandResetReuseM_id_of_noReset k seed h,
      passM_pure_run]
  | .uset x i y k, seed, h => by
    rw [expandResetReuseM_eq_6, passM_bind_run, expandResetReuseM_id_of_noReset k seed h,
      passM_pure_run]
  | .sset x m off y ty k, seed, h => by
    rw [expandResetReuseM_eq_7, passM_bind_run, expandResetReuseM_id_of_noReset k seed h,
      passM_pure_run]
  | .setTag x cidx k, seed, h => by
    rw [expandResetReuseM_eq_8, passM_bind_run, expandResetReuseM_id_of_noReset k seed h,
      passM_pure_run]
  | .inc x m chk k, seed, h => by
    rw [expandResetReuseM_eq_9, passM_bind_run, expandResetReuseM_id_of_noReset k seed h,
      passM_pure_run]
  | .dec x m chk k, seed, h => by
    rw [expandResetReuseM_eq_10, passM_bind_run, expandResetReuseM_id_of_noReset k seed h,
      passM_pure_run]
  | .del x k, seed, h => by
    rw [expandResetReuseM_eq_11, passM_bind_run, expandResetReuseM_id_of_noReset k seed h,
      passM_pure_run]
  | .jmp _ _, _, _ | .ret _, _, _ | .unreach, _, _ => by
    dsimp only [expandResetReuseM]; rw [passM_pure_run]

theorem expandAltsM_id_of_noReset :
    ∀ (alts : List (LcPat × LcCode)) (seed : Nat), altsHasReset alts = false →
      (expandAltsM alts).run seed = (alts, seed)
  | [], _, _ => by rw [expandAltsM_eq_1, passM_pure_run]
  | (_, b) :: rest, seed, h => by
    simp only [altsHasReset, Bool.or_eq_false_iff] at h
    rw [expandAltsM_eq_2, passM_bind_run, expandResetReuseM_id_of_noReset b seed h.1,
      passM_bind_run, expandAltsM_id_of_noReset rest seed h.2, passM_pure_run]
end

theorem osetChain_maxId (tok : Nat) :
    ∀ (idx : Nat) (as : List LcArg) (k : LcCode) {m : Nat},
      tok < m → maxArgIds as < m → codeMaxId k < m →
      codeMaxId (osetChain tok idx as k) < m
  | _, [], _, _, _, _, hk => hk
  | idx, a :: as, k, _, htok, ha, hk => by
    simp only [maxArgIds, Nat.max_lt] at ha
    simp only [osetChain, codeMaxId, Nat.max_lt]
    exact ⟨htok, ha.1, osetChain_maxId tok (idx + 1) as k htok ha.2 hk⟩

theorem releaseFieldsM_maxId (orig : Nat) :
    ∀ (fi rem n : Nat) (k : LcCode),
      orig < n → codeMaxId k < n →
      n ≤ ((releaseFieldsM orig fi rem k).run n).2 ∧
        codeMaxId ((releaseFieldsM orig fi rem k).run n).1 <
          ((releaseFieldsM orig fi rem k).run n).2
  | _, 0, n, _, _, hk => ⟨Nat.le_refl n, hk⟩
  | fi, r + 1, n, k, ho, hk => by
    unfold releaseFieldsM
    rw [passM_bind_run, freshId_run, passM_bind_run, passM_pure_run]
    dsimp only
    have ih := releaseFieldsM_maxId orig (fi + 1) r (n + 1) k
      (Nat.lt_succ_of_lt ho) (Nat.lt_succ_of_lt hk)
    rcases hrr : (releaseFieldsM orig (fi + 1) r k).run (n + 1) with ⟨rr1, rr2⟩
    rw [hrr] at ih
    dsimp only at ih ⊢
    refine ⟨by omega, ?_⟩
    simp only [codeMaxId, valMaxId, argMaxId, Nat.max_lt]
    exact ⟨by omega, by omega, by omega, ⟨by omega, by omega, ih.2⟩⟩

mutual
theorem processResetContM_maxId (tok orig shParam : Nat) :
    ∀ (c : LcCode) (n : Nat),
      tok < n → orig < n → shParam < n → codeMaxId c < n →
      n ≤ ((processResetContM tok orig shParam c).run n).2 ∧
        codeMaxId ((processResetContM tok orig shParam c).run n).1 <
          ((processResetContM tok orig shParam c).run n).2
  | .dec y m chk k, n, ht, ho, hs, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [processResetContM_eq_1, passM_bind_run]
    have ih := processResetContM_maxId tok orig shParam k n ht ho hs hc.2
    by_cases hcond : (y == tok && m == 1) = true
    · simp only [hcond, ↓reduceIte, passM_pure_run, codeMaxId, Nat.max_lt]
      exact ⟨ih.1, by omega, ih.2⟩
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, passM_pure_run, codeMaxId, Nat.max_lt]
      exact ⟨ih.1, by omega, ih.2⟩
  | .let_ z ty v k, n, ht, ho, hs, hc => by
    by_cases hru : ∃ y ci upd args, v = .reuse y ci upd args
    · rcases hru with ⟨y, ci, upd, args, rfl⟩
      simp only [codeMaxId, valMaxId, Nat.max_lt] at hc
      rw [processResetContM_eq_2, passM_bind_run]
      let rk := (processResetContM tok orig shParam k).run n
      have ih : n ≤ rk.2 ∧ codeMaxId rk.1 < rk.2 :=
        processResetContM_maxId tok orig shParam k n ht ho hs hc.2.2
      by_cases hyt : (y == tok) = true
      · simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
          hyt, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
        refine ⟨by omega, ?_⟩
        have hargs : maxArgIds args < rk.2 + 1 + 1 := by have := hc.2.1.2; omega
        have htok2 : tok < rk.2 + 1 + 1 := by omega
        have hjmp : codeMaxId (.jmp rk.2 [.var tok]) < rk.2 + 1 + 1 := by
          simp only [codeMaxId, maxArgIds, argMaxId, Nat.max_lt]; omega
        have hsets := osetChain_maxId tok 0 args (.jmp rk.2 [.var tok]) htok2 hargs hjmp
        have hfast : codeMaxId
            (if upd then .setTag tok ci.cidx (osetChain tok 0 args (.jmp rk.2 [.var tok]))
             else osetChain tok 0 args (.jmp rk.2 [.var tok])) < rk.2 + 1 + 1 := by
          cases upd <;> simp only [↓reduceIte, Bool.false_eq_true, codeMaxId, Nat.max_lt]
          · exact hsets
          · exact ⟨htok2, hsets⟩
        simp only [codeMaxId, altsMaxId, maxParamIds, valMaxId, maxArgIds, argMaxId, Nat.max_lt]
        exact ⟨by omega, ⟨by omega, by omega⟩, by omega, by omega, hfast,
          ⟨⟨by omega, by have := hc.2.1.2; omega, by omega, by omega, by omega⟩, by omega⟩⟩
      · have hytF := Bool.eq_false_iff.mpr hyt
        simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
          hytF, Bool.false_eq_true, ↓reduceIte, passM_pure_run, codeMaxId, valMaxId, Nat.max_lt]
        exact ⟨ih.1, by omega, ⟨by omega, by have := hc.2.1.2; omega⟩, ih.2⟩
    · have hnr : ∀ y ci u as, v ≠ .reuse y ci u as := fun y ci u as h => hru ⟨y, ci, u, as, h⟩
      simp only [codeMaxId, Nat.max_lt] at hc
      rw [processResetContM_eq_3 _ _ _ _ _ _ _ hnr]
      by_cases hzt : (z == tok) = true
      · simp only [hzt, ↓reduceIte, passM_pure_run, codeMaxId, Nat.max_lt]
        exact ⟨Nat.le_refl n, hc⟩
      · have hztF := Bool.eq_false_iff.mpr hzt
        simp only [hztF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run,
          codeMaxId, Nat.max_lt]
        have ih := processResetContM_maxId tok orig shParam k n ht ho hs hc.2.2
        exact ⟨ih.1, by omega, by have := hc.2.1; omega, ih.2⟩
  | .jp j ps body k, n, ht, ho, hs, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [processResetContM_eq_4, passM_bind_run]
    let rk := (processResetContM tok orig shParam k).run n
    have ihK : n ≤ rk.2 ∧ codeMaxId rk.1 < rk.2 :=
      processResetContM_maxId tok orig shParam k n ht ho hs hc.2.2.2
    by_cases hsh : ps.any (·.id == tok) = true
    · simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
        hsh, ↓reduceIte, passM_pure_run, codeMaxId, Nat.max_lt]
      exact ⟨ihK.1, by omega, by have := hc.2.1; omega, by have := hc.2.2.1; omega, ihK.2⟩
    · have hshF := Bool.eq_false_iff.mpr hsh
      simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
        hshF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run, codeMaxId,
        Nat.max_lt]
      have ihB := processResetContM_maxId tok orig shParam body rk.2
        (by omega) (by omega) (by omega) (by have := hc.2.2.1; omega)
      exact ⟨by omega, by omega, by have := hc.2.1; omega, ihB.2, by omega⟩
  | .cases x alts, n, ht, ho, hs, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [processResetContM_eq_5, passM_bind_run, passM_pure_run]
    have ih := processResetContAltsM_maxId tok orig shParam alts n ht ho hs hc.2
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨ih.1, by omega, ih.2⟩
  | .oset x i a k, n, ht, ho, hs, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [processResetContM_eq_6, passM_bind_run, passM_pure_run]
    have ih := processResetContM_maxId tok orig shParam k n ht ho hs hc.2.2
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨ih.1, by omega, by have := hc.2.1; omega, ih.2⟩
  | .uset x i y k, n, ht, ho, hs, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [processResetContM_eq_7, passM_bind_run, passM_pure_run]
    have ih := processResetContM_maxId tok orig shParam k n ht ho hs hc.2.2
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨ih.1, by omega, by omega, ih.2⟩
  | .sset x m off y ty k, n, ht, ho, hs, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [processResetContM_eq_8, passM_bind_run, passM_pure_run]
    have ih := processResetContM_maxId tok orig shParam k n ht ho hs hc.2.2
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨ih.1, by omega, by omega, ih.2⟩
  | .setTag x cidx k, n, ht, ho, hs, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [processResetContM_eq_9, passM_bind_run, passM_pure_run]
    have ih := processResetContM_maxId tok orig shParam k n ht ho hs hc.2
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨ih.1, by omega, ih.2⟩
  | .inc x m chk k, n, ht, ho, hs, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [processResetContM_eq_10, passM_bind_run, passM_pure_run]
    have ih := processResetContM_maxId tok orig shParam k n ht ho hs hc.2
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨ih.1, by omega, ih.2⟩
  | .del x k, n, ht, ho, hs, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [processResetContM_eq_11, passM_bind_run, passM_pure_run]
    have ih := processResetContM_maxId tok orig shParam k n ht ho hs hc.2
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨ih.1, by omega, ih.2⟩
  | .jmp _ _, n, _, _, _, hc | .ret _, n, _, _, _, hc | .unreach, n, _, _, _, hc => by
    dsimp only [processResetContM]; rw [passM_pure_run]; exact ⟨Nat.le_refl n, hc⟩

theorem processResetContAltsM_maxId (tok orig shParam : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat),
      tok < n → orig < n → shParam < n → altsMaxId alts < n →
      n ≤ ((processResetContAltsM tok orig shParam alts).run n).2 ∧
        altsMaxId ((processResetContAltsM tok orig shParam alts).run n).1 <
          ((processResetContAltsM tok orig shParam alts).run n).2
  | [], n, _, _, _, _ => by
    rw [processResetContAltsM_eq_1, passM_pure_run]
    simp only [altsMaxId]; exact ⟨Nat.le_refl n, by omega⟩
  | (_, b) :: rest, n, ht, ho, hs, hc => by
    simp only [altsMaxId, Nat.max_lt] at hc
    rw [processResetContAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    dsimp only
    have ihB := processResetContM_maxId tok orig shParam b n ht ho hs hc.1
    rcases hrb : (processResetContM tok orig shParam b).run n with ⟨rb1, rb2⟩
    rw [hrb] at ihB; dsimp only at ihB ⊢
    have ihR := processResetContAltsM_maxId tok orig shParam rest rb2
      (by omega) (by omega) (by omega) (by have := hc.2; omega)
    rcases hrr : (processResetContAltsM tok orig shParam rest).run rb2 with ⟨rr1, rr2⟩
    rw [hrr] at ihR; dsimp only at ihR ⊢
    simp only [altsMaxId, Nat.max_lt]
    exact ⟨by omega, by omega, ihR.2⟩
end

mutual
theorem expandResetReuseM_maxId :
    ∀ (c : LcCode) (seed : Nat), codeMaxId c < seed →
      seed ≤ ((expandResetReuseM c).run seed).2 ∧
        codeMaxId ((expandResetReuseM c).run seed).1 <
          ((expandResetReuseM c).run seed).2
  | .let_ z ty v k, seed, hc => by
    by_cases hres : ∃ n orig, v = .reset n orig
    · rcases hres with ⟨n, orig, rfl⟩
      simp only [codeMaxId, valMaxId, Nat.max_lt] at hc
      rw [expandResetReuseM_eq_1, passM_bind_run]
      have ihK := expandResetReuseM_maxId k seed hc.2.2
      rcases hrE : (expandResetReuseM k).run seed with ⟨kExp, nExp⟩
      rw [hrE] at ihK; dsimp only at ihK ⊢
      by_cases hcond : (!ty.isScalar && ty.width == 64 && z != orig) = true
      · simp only [hcond, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
        have hproc := processResetContM_maxId z orig (nExp + 1) kExp (nExp + 1 + 1 + 1 + 1)
          (by omega) (by omega) (by omega) (by omega)
        rcases hrP :
          (processResetContM z orig (nExp + 1) kExp).run (nExp + 1 + 1 + 1 + 1) with
          ⟨kProc, nProc⟩
        rw [hrP] at hproc; dsimp only at hproc ⊢
        have hjmp : codeMaxId (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) < nProc := by
          simp only [codeMaxId, maxArgIds, argMaxId, Nat.max_lt]; omega
        have hrel := releaseFieldsM_maxId orig 0 n nProc
          (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) (by omega) hjmp
        rcases hrR :
          (releaseFieldsM orig 0 n (.jmp nExp [.var orig, .var (nExp + 1 + 1)])).run nProc with
          ⟨kRel, nRel⟩
        rw [hrR] at hrel; dsimp only at hrel ⊢
        refine ⟨by omega, ?_⟩
        simp only [codeMaxId, altsMaxId, maxParamIds, valMaxId, maxArgIds, argMaxId, Nat.max_lt]
        exact ⟨by omega, ⟨by omega, by omega, by omega⟩, by omega,
          ⟨by omega, by omega, by omega, hrel.2,
            ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega⟩⟩⟩
      · have hcondF := Bool.eq_false_iff.mpr hcond
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte, passM_pure_run, codeMaxId, valMaxId,
          Nat.max_lt]
        exact ⟨ihK.1, by omega, by omega, ihK.2⟩
    · have hnr : ∀ m o, v ≠ .reset m o := fun m o hm => hres ⟨m, o, hm⟩
      simp only [codeMaxId, Nat.max_lt] at hc
      rw [expandResetReuseM_eq_2 _ _ _ _ hnr, passM_bind_run, passM_pure_run]
      dsimp only
      have ih := expandResetReuseM_maxId k seed hc.2.2
      rcases hrk : (expandResetReuseM k).run seed with ⟨rk1, rk2⟩
      rw [hrk] at ih; dsimp only at ih ⊢
      simp only [codeMaxId, Nat.max_lt]
      exact ⟨ih.1, by omega, by have := hc.2.1; omega, ih.2⟩
  | .jp j ps body k, seed, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [expandResetReuseM_eq_3, passM_bind_run, passM_bind_run, passM_pure_run]
    dsimp only
    have ihB := expandResetReuseM_maxId body seed hc.2.2.1
    rcases hrb : (expandResetReuseM body).run seed with ⟨rb1, rb2⟩
    rw [hrb] at ihB; dsimp only at ihB ⊢
    have ihK := expandResetReuseM_maxId k rb2 (by have := hc.2.2.2; omega)
    rcases hrk : (expandResetReuseM k).run rb2 with ⟨rk1, rk2⟩
    rw [hrk] at ihK; dsimp only at ihK ⊢
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨by omega, by omega, by have := hc.2.1; omega, by omega, ihK.2⟩
  | .cases x alts, seed, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [expandResetReuseM_eq_4, passM_bind_run, passM_pure_run]
    dsimp only
    have ih := expandAltsM_maxId alts seed hc.2
    rcases hra : (expandAltsM alts).run seed with ⟨ra1, ra2⟩
    rw [hra] at ih; dsimp only at ih ⊢
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨ih.1, by omega, ih.2⟩
  | .oset x i a k, seed, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [expandResetReuseM_eq_5, passM_bind_run, passM_pure_run]
    dsimp only
    have ih := expandResetReuseM_maxId k seed hc.2.2
    rcases hrk : (expandResetReuseM k).run seed with ⟨rk1, rk2⟩
    rw [hrk] at ih; dsimp only at ih ⊢
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨ih.1, by omega, by have := hc.2.1; omega, ih.2⟩
  | .uset x i y k, seed, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [expandResetReuseM_eq_6, passM_bind_run, passM_pure_run]
    dsimp only
    have ih := expandResetReuseM_maxId k seed hc.2.2
    rcases hrk : (expandResetReuseM k).run seed with ⟨rk1, rk2⟩
    rw [hrk] at ih; dsimp only at ih ⊢
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨ih.1, by omega, by omega, ih.2⟩
  | .sset x m off y ty k, seed, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [expandResetReuseM_eq_7, passM_bind_run, passM_pure_run]
    dsimp only
    have ih := expandResetReuseM_maxId k seed hc.2.2
    rcases hrk : (expandResetReuseM k).run seed with ⟨rk1, rk2⟩
    rw [hrk] at ih; dsimp only at ih ⊢
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨ih.1, by omega, by omega, ih.2⟩
  | .setTag x cidx k, seed, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [expandResetReuseM_eq_8, passM_bind_run, passM_pure_run]
    dsimp only
    have ih := expandResetReuseM_maxId k seed hc.2
    rcases hrk : (expandResetReuseM k).run seed with ⟨rk1, rk2⟩
    rw [hrk] at ih; dsimp only at ih ⊢
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨ih.1, by omega, ih.2⟩
  | .inc x m chk k, seed, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [expandResetReuseM_eq_9, passM_bind_run, passM_pure_run]
    dsimp only
    have ih := expandResetReuseM_maxId k seed hc.2
    rcases hrk : (expandResetReuseM k).run seed with ⟨rk1, rk2⟩
    rw [hrk] at ih; dsimp only at ih ⊢
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨ih.1, by omega, ih.2⟩
  | .dec x m chk k, seed, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [expandResetReuseM_eq_10, passM_bind_run, passM_pure_run]
    dsimp only
    have ih := expandResetReuseM_maxId k seed hc.2
    rcases hrk : (expandResetReuseM k).run seed with ⟨rk1, rk2⟩
    rw [hrk] at ih; dsimp only at ih ⊢
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨ih.1, by omega, ih.2⟩
  | .del x k, seed, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    rw [expandResetReuseM_eq_11, passM_bind_run, passM_pure_run]
    dsimp only
    have ih := expandResetReuseM_maxId k seed hc.2
    rcases hrk : (expandResetReuseM k).run seed with ⟨rk1, rk2⟩
    rw [hrk] at ih; dsimp only at ih ⊢
    simp only [codeMaxId, Nat.max_lt]
    exact ⟨ih.1, by omega, ih.2⟩
  | .jmp _ _, seed, hc | .ret _, seed, hc | .unreach, seed, hc => by
    dsimp only [expandResetReuseM]; rw [passM_pure_run]; exact ⟨Nat.le_refl seed, hc⟩

theorem expandAltsM_maxId :
    ∀ (alts : List (LcPat × LcCode)) (seed : Nat), altsMaxId alts < seed →
      seed ≤ ((expandAltsM alts).run seed).2 ∧
        altsMaxId ((expandAltsM alts).run seed).1 < ((expandAltsM alts).run seed).2
  | [], seed, _ => by
    rw [expandAltsM_eq_1, passM_pure_run]
    simp only [altsMaxId]; exact ⟨Nat.le_refl seed, by omega⟩
  | (_, b) :: rest, seed, hc => by
    simp only [altsMaxId, Nat.max_lt] at hc
    rw [expandAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    dsimp only
    have ihB := expandResetReuseM_maxId b seed hc.1
    rcases hrb : (expandResetReuseM b).run seed with ⟨rb1, rb2⟩
    rw [hrb] at ihB; dsimp only at ihB ⊢
    have ihR := expandAltsM_maxId rest rb2 (by have := hc.2; omega)
    rcases hrr : (expandAltsM rest).run rb2 with ⟨rr1, rr2⟩
    rw [hrr] at ihR; dsimp only at ihR ⊢
    simp only [altsMaxId, Nat.max_lt]
    exact ⟨by omega, by omega, ihR.2⟩
end

/-! ## 5. Complete `.reset` / `.reuse` Elimination (`expandResetReuse_noResetReuse`) -/

mutual
/-- Every `.reuse y ...` in `c` references an enclosing `.let_ tok ty (.reset _ orig)` binder
with `!ty.isScalar && ty.width == 64 && tok != orig` that is not shadowed along the path. -/
@[expose] def NoOrphanReuse (toks : List Nat) : LcCode → Bool
  | .let_ tok ty (.reset _ orig) k =>
    !ty.isScalar && ty.width == 64 && tok != orig &&
      NoOrphanReuse (tok :: toks.filter (· != tok)) k
  | .let_ z _ (.reuse y _ _ _) k =>
    toks.contains y && NoOrphanReuse (toks.filter (· != z)) k
  | .let_ z _ _ k => NoOrphanReuse (toks.filter (· != z)) k
  | .jp _ ps body k =>
    NoOrphanReuse (toks.filter fun t => !ps.any (·.id == t)) body && NoOrphanReuse toks k
  | .cases _ alts => altsNoOrphanReuse toks alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => NoOrphanReuse toks k
  | .jmp _ _ | .ret _ | .unreach => true

@[expose] def altsNoOrphanReuse (toks : List Nat) : List (LcPat × LcCode) → Bool
  | [] => true
  | (_, b) :: rest => NoOrphanReuse toks b && altsNoOrphanReuse toks rest
end

mutual
/-- `c` contains zero `.reset` instructions and every `.reuse y ...` has `y ∈ toks` unshadowed. -/
@[expose] def ReuseTokensIn (toks : List Nat) : LcCode → Bool
  | .let_ _ _ (.reset _ _) _ => false
  | .let_ z _ (.reuse y _ _ _) k =>
    toks.contains y && ReuseTokensIn (toks.filter (· != z)) k
  | .let_ z _ _ k => ReuseTokensIn (toks.filter (· != z)) k
  | .jp _ ps body k =>
    ReuseTokensIn (toks.filter fun t => !ps.any (·.id == t)) body && ReuseTokensIn toks k
  | .cases _ alts => altsReuseTokensIn toks alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => ReuseTokensIn toks k
  | .jmp _ _ | .ret _ | .unreach => true

@[expose] def altsReuseTokensIn (toks : List Nat) : List (LcPat × LcCode) → Bool
  | [] => true
  | (_, b) :: rest => ReuseTokensIn toks b && altsReuseTokensIn toks rest
end

private theorem filter_nil_eq (p : Nat → Bool) : ([] : List Nat).filter p = [] := rfl

mutual
private theorem hasResetReuse_false_of_reuseTokensIn_nil :
    ∀ (c : LcCode), ReuseTokensIn [] c = true → codeHasResetReuse c = false
  | .let_ _ _ v k, h => by
    cases v with
    | reset _ _ => simp [ReuseTokensIn] at h
    | reuse _ _ _ _ => simp [ReuseTokensIn] at h
    | _ =>
      simp only [ReuseTokensIn, filter_nil_eq] at h
      simp [codeHasResetReuse, valHasResetReuse, hasResetReuse_false_of_reuseTokensIn_nil k h]
  | .jp _ _ body k, h => by
    simp only [ReuseTokensIn, filter_nil_eq, Bool.and_eq_true] at h
    simp [codeHasResetReuse, hasResetReuse_false_of_reuseTokensIn_nil body h.1,
      hasResetReuse_false_of_reuseTokensIn_nil k h.2]
  | .cases _ alts, h => altsHasResetReuse_false_of_nil alts h
  | .oset _ _ _ k, h | .uset _ _ _ k, h | .sset _ _ _ _ _ k, h | .setTag _ _ k, h
  | .inc _ _ _ k, h | .dec _ _ _ k, h | .del _ k, h => by
    simp only [ReuseTokensIn] at h
    simp [codeHasResetReuse, hasResetReuse_false_of_reuseTokensIn_nil k h]
  | .jmp _ _, _ | .ret _, _ | .unreach, _ => rfl

private theorem altsHasResetReuse_false_of_nil :
    ∀ (alts : List (LcPat × LcCode)), altsReuseTokensIn [] alts = true →
      altsHasResetReuse alts = false
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [altsReuseTokensIn, Bool.and_eq_true] at h
    simp [altsHasResetReuse, hasResetReuse_false_of_reuseTokensIn_nil b h.1,
      altsHasResetReuse_false_of_nil rest h.2]
end

mutual
private theorem reuseTokensIn_mono :
    ∀ (c : LcCode) {t₁ t₂ : List Nat}, (∀ x, t₁.contains x = true → t₂.contains x = true) →
      ReuseTokensIn t₁ c = true → ReuseTokensIn t₂ c = true
  | .let_ _ _ v k, _, _, hsub, h => by
    cases v with
    | reset _ _ => simp [ReuseTokensIn] at h
    | reuse y _ _ _ =>
      simp only [ReuseTokensIn, Bool.and_eq_true] at h ⊢
      refine ⟨hsub y h.1, reuseTokensIn_mono k (fun x hx => ?_) h.2⟩
      simp only [List.contains_iff_mem, List.mem_filter] at hx ⊢
      exact ⟨List.contains_iff_mem.mp (hsub x (List.contains_iff_mem.mpr hx.1)), hx.2⟩
    | _ =>
      simp only [ReuseTokensIn] at h ⊢
      refine reuseTokensIn_mono k (fun x hx => ?_) h
      simp only [List.contains_iff_mem, List.mem_filter] at hx ⊢
      exact ⟨List.contains_iff_mem.mp (hsub x (List.contains_iff_mem.mpr hx.1)), hx.2⟩
  | .jp _ _ body k, _, _, hsub, h => by
    simp only [ReuseTokensIn, Bool.and_eq_true] at h ⊢
    refine ⟨reuseTokensIn_mono body (fun x hx => ?_) h.1, reuseTokensIn_mono k hsub h.2⟩
    simp only [List.contains_iff_mem, List.mem_filter] at hx ⊢
    exact ⟨List.contains_iff_mem.mp (hsub x (List.contains_iff_mem.mpr hx.1)), hx.2⟩
  | .cases _ alts, _, _, hsub, h => altsReuseTokensIn_mono alts hsub h
  | .oset _ _ _ k, _, _, hsub, h | .uset _ _ _ k, _, _, hsub, h
  | .sset _ _ _ _ _ k, _, _, hsub, h | .setTag _ _ k, _, _, hsub, h
  | .inc _ _ _ k, _, _, hsub, h | .dec _ _ _ k, _, _, hsub, h | .del _ k, _, _, hsub, h =>
    reuseTokensIn_mono k hsub h
  | .jmp _ _, _, _, _, _ | .ret _, _, _, _, _ | .unreach, _, _, _, _ => rfl

private theorem altsReuseTokensIn_mono :
    ∀ (alts : List (LcPat × LcCode)) {t₁ t₂ : List Nat},
      (∀ x, t₁.contains x = true → t₂.contains x = true) →
      altsReuseTokensIn t₁ alts = true → altsReuseTokensIn t₂ alts = true
  | [], _, _, _, _ => rfl
  | (_, b) :: rest, _, _, hsub, h => by
    simp only [altsReuseTokensIn, Bool.and_eq_true] at h ⊢
    exact ⟨reuseTokensIn_mono b hsub h.1, altsReuseTokensIn_mono rest hsub h.2⟩
end

private theorem osetChain_reuseTokensIn (tok idx : Nat) :
    ∀ (as : List LcArg) (k : LcCode) (toks : List Nat),
      ReuseTokensIn toks k = true → ReuseTokensIn toks (osetChain tok idx as k) = true
  | [], _, _, hk => hk
  | _ :: as, k, toks, hk => osetChain_reuseTokensIn tok (idx + 1) as k toks hk

private theorem releaseFieldsM_noResetReuse (orig : Nat) :
    ∀ (fi rem n : Nat) (k : LcCode),
      codeHasResetReuse k = false →
      codeHasResetReuse ((releaseFieldsM orig fi rem k).run n).1 = false
  | _, 0, _, _, hk => hk
  | fi, r + 1, n, k, hk => by
    unfold releaseFieldsM
    rw [passM_bind_run, freshId_run, passM_bind_run, passM_pure_run]
    simp [codeHasResetReuse, valHasResetReuse,
      releaseFieldsM_noResetReuse orig (fi + 1) r (n + 1) k hk]

mutual
private theorem reuseTokensIn_of_noResetReuse :
    ∀ (c : LcCode) (toks : List Nat),
      codeHasResetReuse c = false → ReuseTokensIn toks c = true
  | .let_ _ _ v k, _, h => by
    simp only [codeHasResetReuse, Bool.or_eq_false_iff] at h
    cases v with
    | reset _ _ => simp [valHasResetReuse] at h
    | reuse _ _ _ _ => simp [valHasResetReuse] at h
    | _ => exact reuseTokensIn_of_noResetReuse k _ h.2
  | .jp _ _ body k, _, h => by
    simp only [codeHasResetReuse, Bool.or_eq_false_iff] at h
    simp [ReuseTokensIn, reuseTokensIn_of_noResetReuse body _ h.1,
      reuseTokensIn_of_noResetReuse k _ h.2]
  | .cases _ alts, toks, h => altsReuseTokensIn_of_noResetReuse alts toks h
  | .oset _ _ _ k, toks, h | .uset _ _ _ k, toks, h | .sset _ _ _ _ _ k, toks, h
  | .setTag _ _ k, toks, h | .inc _ _ _ k, toks, h | .dec _ _ _ k, toks, h
  | .del _ k, toks, h => reuseTokensIn_of_noResetReuse k toks h
  | .jmp _ _, _, _ | .ret _, _, _ | .unreach, _, _ => rfl

private theorem altsReuseTokensIn_of_noResetReuse :
    ∀ (alts : List (LcPat × LcCode)) (toks : List Nat),
      altsHasResetReuse alts = false → altsReuseTokensIn toks alts = true
  | [], _, _ => rfl
  | (_, b) :: rest, toks, h => by
    simp only [altsHasResetReuse, Bool.or_eq_false_iff] at h
    simp [altsReuseTokensIn, reuseTokensIn_of_noResetReuse b toks h.1,
      altsReuseTokensIn_of_noResetReuse rest toks h.2]
end

mutual
private theorem processResetContM_reuseTokensIn (tok orig shParam : Nat) :
    ∀ (c : LcCode) (toks : List Nat) (n : Nat),
      ReuseTokensIn (tok :: toks) c = true →
      ReuseTokensIn toks ((processResetContM tok orig shParam c).run n).1 = true
  | .dec y m chk k, toks, n, h => by
    simp only [ReuseTokensIn] at h
    rw [processResetContM_eq_1, passM_bind_run]
    have ih := processResetContM_reuseTokensIn tok orig shParam k toks n h
    by_cases hc : (y == tok && m == 1) = true
    · simp only [hc, ↓reduceIte, passM_pure_run]; exact ih
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, passM_pure_run]; exact ih
  | .let_ z ty v k, toks, n, h => by
    by_cases hru : ∃ y ci upd args, v = .reuse y ci upd args
    · rcases hru with ⟨y, ci, upd, args, rfl⟩
      simp only [ReuseTokensIn, Bool.and_eq_true] at h
      rw [processResetContM_eq_2, passM_bind_run]
      have hsub : ∀ x, ((tok :: toks).filter (· != z)).contains x = true →
          (tok :: (toks.filter (· != z))).contains x = true := by
        intro x hx
        simp only [List.contains_iff_mem, List.mem_filter, List.mem_cons] at hx ⊢
        rcases hx with ⟨rfl | hxt, hxz⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxt, hxz⟩
      let rk := (processResetContM tok orig shParam k).run n
      have ih : ReuseTokensIn (toks.filter (· != z)) rk.1 = true :=
        processResetContM_reuseTokensIn tok orig shParam k (toks.filter (· != z)) n
          (reuseTokensIn_mono k hsub h.2)
      by_cases hyt : (y == tok) = true
      · simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
          hyt, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
        have hf : ReuseTokensIn toks
            (if upd then .setTag tok ci.cidx (osetChain tok 0 args (.jmp rk.2 [.var tok]))
             else osetChain tok 0 args (.jmp rk.2 [.var tok])) = true := by
          have ho := osetChain_reuseTokensIn tok 0 args (.jmp rk.2 [.var tok]) toks rfl
          cases upd <;> exact ho
        have hflt : (toks.filter fun t =>
            !([{ id := z, ty := ty }] : List LcParam).any (·.id == t)) = toks.filter (· != z) := by
          refine List.filter_congr fun t _ => ?_
          simp only [List.any_cons, List.any_nil, Bool.or_false, bne]
          by_cases hzt : z = t
          · subst hzt; simp
          · simp [beq_false_of_ne hzt, beq_false_of_ne (Ne.symm hzt)]
        change (ReuseTokensIn (toks.filter fun t =>
          !([{ id := z, ty := ty }] : List LcParam).any (·.id == t)) rk.1 &&
          altsReuseTokensIn toks _) = true
        rw [hflt]
        simp only [altsReuseTokensIn, ReuseTokensIn, ih, hf, Bool.and_self]
      · have hytF := Bool.eq_false_iff.mpr hyt
        simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
          hytF, Bool.false_eq_true, ↓reduceIte, passM_pure_run, ReuseTokensIn, Bool.and_eq_true]
        have hyIn : toks.contains y = true :=
          List.contains_iff_mem.mpr <|
            (List.mem_cons.mp (List.contains_iff_mem.mp h.1)).resolve_left
              (beq_eq_false_iff_ne.mp hytF)
        exact ⟨hyIn, ih⟩
    · have hnr : ∀ y ci u as, v ≠ .reuse y ci u as := fun y ci u as hm => hru ⟨y, ci, u, as, hm⟩
      cases hrst : valIsReset v with
      | true => cases v <;> simp [valIsReset, ReuseTokensIn] at hrst h
      | false =>
        have hv : ReuseTokensIn (tok :: toks) (.let_ z ty v k) =
            ReuseTokensIn ((tok :: toks).filter (· != z)) k := by
          cases v <;> first | rfl | (exfalso; exact hnr _ _ _ _ rfl) | simp [valIsReset] at hrst
        rw [hv] at h
        rw [processResetContM_eq_3 _ _ _ _ _ _ _ hnr]
        by_cases hzt : (z == tok) = true
        · simp only [hzt, ↓reduceIte, passM_pure_run]
          have hv2 : ReuseTokensIn toks (.let_ z ty v k) =
              ReuseTokensIn (toks.filter (· != z)) k := by
            cases v <;> first | rfl | (exfalso; exact hnr _ _ _ _ rfl) | simp [valIsReset] at hrst
          rw [hv2]
          have heq : tok = z := (beq_iff_eq.mp hzt).symm
          subst heq
          simpa [List.filter_cons_of_neg] using h
        · have hztF := Bool.eq_false_iff.mpr hzt
          simp only [hztF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
          let rk := (processResetContM tok orig shParam k).run n
          have hv2 : ReuseTokensIn toks (.let_ z ty v rk.1) =
              ReuseTokensIn (toks.filter (· != z)) rk.1 := by
            cases v <;> first | rfl | (exfalso; exact hnr _ _ _ _ rfl) | simp [valIsReset] at hrst
          rw [show ((processResetContM tok orig shParam k).run n) = rk from rfl, hv2]
          have hne : (tok != z) = true :=
            bne_iff_ne.mpr (Ne.symm (beq_eq_false_iff_ne.mp hztF))
          simp only [List.filter_cons, hne, ↓reduceIte] at h
          exact processResetContM_reuseTokensIn tok orig shParam k (toks.filter (· != z)) n h
  | .jp j ps body k, toks, n, h => by
    simp only [ReuseTokensIn, Bool.and_eq_true] at h
    rw [processResetContM_eq_4, passM_bind_run]
    have ihK := processResetContM_reuseTokensIn tok orig shParam k toks n h.2
    by_cases hsh : ps.any (·.id == tok) = true
    · simp only [hsh, ↓reduceIte, passM_pure_run, ReuseTokensIn, Bool.and_eq_true]
      rw [List.filter_cons_of_neg (by simp [hsh])] at h
      exact ⟨h.1, ihK⟩
    · have hshF := Bool.eq_false_iff.mpr hsh
      simp only [hshF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run,
        ReuseTokensIn, Bool.and_eq_true]
      rw [List.filter_cons_of_pos (by simp [hshF])] at h
      exact ⟨processResetContM_reuseTokensIn tok orig shParam body _ _ h.1, ihK⟩
  | .cases _ alts, toks, n, h => by
    rw [processResetContM_eq_5, passM_bind_run, passM_pure_run]
    exact processResetContAltsM_reuseTokensIn tok orig shParam alts toks n h
  | .oset _ _ _ k, toks, n, h => by
    rw [processResetContM_eq_6, passM_bind_run, passM_pure_run]
    exact processResetContM_reuseTokensIn tok orig shParam k toks n h
  | .uset _ _ _ k, toks, n, h => by
    rw [processResetContM_eq_7, passM_bind_run, passM_pure_run]
    exact processResetContM_reuseTokensIn tok orig shParam k toks n h
  | .sset _ _ _ _ _ k, toks, n, h => by
    rw [processResetContM_eq_8, passM_bind_run, passM_pure_run]
    exact processResetContM_reuseTokensIn tok orig shParam k toks n h
  | .setTag _ _ k, toks, n, h => by
    rw [processResetContM_eq_9, passM_bind_run, passM_pure_run]
    exact processResetContM_reuseTokensIn tok orig shParam k toks n h
  | .inc _ _ _ k, toks, n, h => by
    rw [processResetContM_eq_10, passM_bind_run, passM_pure_run]
    exact processResetContM_reuseTokensIn tok orig shParam k toks n h
  | .del _ k, toks, n, h => by
    rw [processResetContM_eq_11, passM_bind_run, passM_pure_run]
    exact processResetContM_reuseTokensIn tok orig shParam k toks n h
  | .jmp _ _, _, _, _ | .ret _, _, _, _ | .unreach, _, _, _ => by
    dsimp only [processResetContM]; rw [passM_pure_run]; rfl

private theorem processResetContAltsM_reuseTokensIn (tok orig shParam : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (toks : List Nat) (n : Nat),
      altsReuseTokensIn (tok :: toks) alts = true →
      altsReuseTokensIn toks ((processResetContAltsM tok orig shParam alts).run n).1 = true
  | [], _, _, _ => by rw [processResetContAltsM_eq_1, passM_pure_run]; rfl
  | (_, b) :: rest, toks, n, h => by
    simp only [altsReuseTokensIn, Bool.and_eq_true] at h
    rw [processResetContAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    simp only [altsReuseTokensIn, Bool.and_eq_true]
    exact ⟨processResetContM_reuseTokensIn tok orig shParam b toks n h.1,
      processResetContAltsM_reuseTokensIn tok orig shParam rest toks _ h.2⟩
end

private theorem filter_jp_reset_eq {toks : List Nat} (tok : Nat) (ty : LcTy) (shParam : Nat)
    (hlt : ∀ t ∈ toks, t < shParam) :
    (toks.filter fun t =>
      !([{ id := tok, ty := ty }, { id := shParam, ty := .uint8 }] :
        List LcParam).any (·.id == t)) =
    toks.filter (· != tok) := by
  refine List.filter_congr fun t ht => ?_
  have hsh : (shParam == t) = false := beq_false_of_ne (Nat.ne_of_gt (hlt t ht))
  simp only [List.any_cons, List.any_nil, Bool.or_false, hsh, bne]
  by_cases hkt : tok = t
  · subst hkt; simp
  · simp [beq_false_of_ne hkt, beq_false_of_ne (Ne.symm hkt)]

mutual
private theorem expandResetReuseM_reuseTokensIn :
    ∀ (c : LcCode) (toks : List Nat) (seed : Nat),
      codeMaxId c < seed →
      (∀ t ∈ toks, t < seed) →
      NoOrphanReuse toks c = true →
      ReuseTokensIn toks ((expandResetReuseM c).run seed).1 = true
  | .let_ z ty v k, toks, seed, hmax, htoks, hno => by
    by_cases hres : ∃ n orig, v = .reset n orig
    · rcases hres with ⟨n, orig, rfl⟩
      simp only [codeMaxId, valMaxId, Nat.max_lt] at hmax
      simp only [NoOrphanReuse, Bool.and_eq_true] at hno
      rw [expandResetReuseM_eq_1, passM_bind_run]
      have hcond : (!ty.isScalar && ty.width == 64 && z != orig) = true := by
        simp [hno.1.1.1, hno.1.1.2, hno.1.2]
      have htoksK : ∀ t ∈ z :: toks.filter (· != z), t < seed := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | hrest
        · exact hmax.1
        · exact htoks t (List.mem_filter.mp hrest).1
      have ihK := expandResetReuseM_reuseTokensIn k
        (z :: toks.filter (· != z)) seed hmax.2.2 htoksK hno.2
      rcases hrE : (expandResetReuseM k).run seed with ⟨kExp, nExp⟩
      rw [hrE] at ihK; dsimp only at ihK ⊢
      have hseedLe : seed ≤ nExp := by
        have hm := (expandResetReuseM_maxId k seed hmax.2.2).1
        rw [hrE] at hm; exact hm
      simp only [hcond, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
      have hproc := processResetContM_reuseTokensIn z orig (nExp + 1) kExp
        (toks.filter (· != z)) (nExp + 1 + 1 + 1 + 1) ihK
      rcases hrP :
        (processResetContM z orig (nExp + 1) kExp).run (nExp + 1 + 1 + 1 + 1) with
        ⟨kProc, nProc⟩
      rw [hrP] at hproc; dsimp only at hproc ⊢
      have hflt := filter_jp_reset_eq z ty (nExp + 1) (toks := toks)
        (fun t ht => Nat.lt_of_lt_of_le (htoks t ht) (Nat.le_succ_of_le hseedLe))
      have hfast := reuseTokensIn_of_noResetReuse
        ((releaseFieldsM orig 0 n (.jmp nExp [.var orig, .var (nExp + 1 + 1)])).run nProc).1
        (toks.filter (· != (nExp + 1 + 1)))
        (releaseFieldsM_noResetReuse orig 0 n nProc _ rfl)
      simp only [ReuseTokensIn, altsReuseTokensIn, hflt, hproc, hfast, Bool.and_self]
    · have hnr : ∀ m o, v ≠ .reset m o := fun m o hm => hres ⟨m, o, hm⟩
      simp only [codeMaxId, Nat.max_lt] at hmax
      rw [expandResetReuseM_eq_2 _ _ _ _ hnr, passM_bind_run, passM_pure_run]
      let rk := (expandResetReuseM k).run seed
      rw [show ((expandResetReuseM k).run seed) = rk from rfl]
      have htoksF : ∀ t ∈ toks.filter (· != z), t < seed :=
        fun t ht => htoks t (List.mem_filter.mp ht).1
      by_cases hru : ∃ y ci upd args, v = .reuse y ci upd args
      · rcases hru with ⟨y, ci, upd, args, rfl⟩
        simp only [NoOrphanReuse, Bool.and_eq_true] at hno
        simp only [ReuseTokensIn, Bool.and_eq_true]
        exact ⟨hno.1, expandResetReuseM_reuseTokensIn k _ seed hmax.2.2 htoksF hno.2⟩
      · have hnru : ∀ y ci u as, v ≠ .reuse y ci u as :=
          fun y ci u as hm => hru ⟨y, ci, u, as, hm⟩
        have hv1 : NoOrphanReuse toks (.let_ z ty v k) =
            NoOrphanReuse (toks.filter (· != z)) k := by
          cases v <;> first | rfl | (exfalso; exact hnr _ _ rfl) | (exfalso; exact hnru _ _ _ _ rfl)
        have hv2 : ReuseTokensIn toks (.let_ z ty v rk.1) =
            ReuseTokensIn (toks.filter (· != z)) rk.1 := by
          cases v <;> first | rfl | (exfalso; exact hnr _ _ rfl) | (exfalso; exact hnru _ _ _ _ rfl)
        rw [hv1] at hno
        rw [hv2]
        exact expandResetReuseM_reuseTokensIn k _ seed hmax.2.2 htoksF hno
  | .jp _ ps body k, toks, seed, hmax, htoks, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [NoOrphanReuse, Bool.and_eq_true] at hno
    rw [expandResetReuseM_eq_3, passM_bind_run, passM_bind_run, passM_pure_run]
    let rb := (expandResetReuseM body).run seed
    have hseedB : seed ≤ rb.2 := (expandResetReuseM_maxId body seed hmax.2.2.1).1
    simp only [ReuseTokensIn, Bool.and_eq_true]
    exact ⟨expandResetReuseM_reuseTokensIn body _ seed hmax.2.2.1
        (fun t ht => htoks t (List.mem_filter.mp ht).1) hno.1,
      expandResetReuseM_reuseTokensIn k _ rb.2 (Nat.lt_of_lt_of_le hmax.2.2.2 hseedB)
        (fun t ht => Nat.lt_of_lt_of_le (htoks t ht) hseedB) hno.2⟩
  | .cases _ alts, toks, seed, hmax, htoks, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_4, passM_bind_run, passM_pure_run]
    exact expandAltsM_reuseTokensIn alts toks seed hmax.2 htoks hno
  | .oset _ _ _ k, toks, seed, hmax, htoks, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_5, passM_bind_run, passM_pure_run]
    exact expandResetReuseM_reuseTokensIn k toks seed hmax.2.2 htoks hno
  | .uset _ _ _ k, toks, seed, hmax, htoks, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_6, passM_bind_run, passM_pure_run]
    exact expandResetReuseM_reuseTokensIn k toks seed hmax.2.2 htoks hno
  | .sset _ _ _ _ _ k, toks, seed, hmax, htoks, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_7, passM_bind_run, passM_pure_run]
    exact expandResetReuseM_reuseTokensIn k toks seed hmax.2.2 htoks hno
  | .setTag _ _ k, toks, seed, hmax, htoks, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_8, passM_bind_run, passM_pure_run]
    exact expandResetReuseM_reuseTokensIn k toks seed hmax.2 htoks hno
  | .inc _ _ _ k, toks, seed, hmax, htoks, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_9, passM_bind_run, passM_pure_run]
    exact expandResetReuseM_reuseTokensIn k toks seed hmax.2 htoks hno
  | .dec _ _ _ k, toks, seed, hmax, htoks, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_10, passM_bind_run, passM_pure_run]
    exact expandResetReuseM_reuseTokensIn k toks seed hmax.2 htoks hno
  | .del _ k, toks, seed, hmax, htoks, hno => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_11, passM_bind_run, passM_pure_run]
    exact expandResetReuseM_reuseTokensIn k toks seed hmax.2 htoks hno
  | .jmp _ _, _, _, _, _, _ | .ret _, _, _, _, _, _ | .unreach, _, _, _, _, _ => by
    dsimp only [expandResetReuseM]; rw [passM_pure_run]; rfl

private theorem expandAltsM_reuseTokensIn :
    ∀ (alts : List (LcPat × LcCode)) (toks : List Nat) (seed : Nat),
      altsMaxId alts < seed →
      (∀ t ∈ toks, t < seed) →
      altsNoOrphanReuse toks alts = true →
      altsReuseTokensIn toks ((expandAltsM alts).run seed).1 = true
  | [], _, _, _, _, _ => by rw [expandAltsM_eq_1, passM_pure_run]; rfl
  | (_, b) :: rest, toks, seed, hmax, htoks, hno => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [altsNoOrphanReuse, Bool.and_eq_true] at hno
    rw [expandAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    let rb := (expandResetReuseM b).run seed
    have hseedB : seed ≤ rb.2 := (expandResetReuseM_maxId b seed hmax.1).1
    simp only [altsReuseTokensIn, Bool.and_eq_true]
    exact ⟨expandResetReuseM_reuseTokensIn b toks seed hmax.1 htoks hno.1,
      expandAltsM_reuseTokensIn rest toks rb.2 (Nat.lt_of_lt_of_le hmax.2 hseedB)
        (fun t ht => Nat.lt_of_lt_of_le (htoks t ht) hseedB) hno.2⟩
end

/-- **`expandResetReuseAt` Elimination Theorem**: `expandResetReuseAt c seed` eliminates 100% of
`.reset` and `.reuse` instructions whenever `codeMaxId c < seed` and `NoOrphanReuse [] c = true`. -/
theorem expandResetReuseAt_noResetReuse {c : LcCode} {seed : Nat}
    (hseed : codeMaxId c < seed) (h : NoOrphanReuse [] c = true) :
    codeHasResetReuse (expandResetReuseAt c seed).1 = false :=
  hasResetReuse_false_of_reuseTokensIn_nil _
    (expandResetReuseM_reuseTokensIn c [] seed hseed (fun _ hm => nomatch hm) h)

/-- **`expandResetReuse` Elimination Theorem**: `expandResetReuse c` eliminates 100% of
`.reset` and `.reuse` instructions for every well-scoped `c` (`NoOrphanReuse [] c = true`). -/
theorem expandResetReuse_noResetReuse {c : LcCode} (h : NoOrphanReuse [] c = true) :
    codeHasResetReuse (expandResetReuse c) = false :=
  expandResetReuseAt_noResetReuse (Nat.lt_succ_self _) h

/-! ### Preservation of `ResetContWf` and `NoTokenDec1` Across `expandResetReuseM` -/

theorem osetChain_noTokenDec1 (t tok idx : Nat) :
    ∀ (as : List LcArg) (k : LcCode),
      NoTokenDec1 t k = true → NoTokenDec1 t (osetChain tok idx as k) = true
  | [], _, hk => hk
  | _ :: as, k, hk => osetChain_noTokenDec1 t tok (idx + 1) as k hk

theorem osetChain_resetContWf (tok idx : Nat) :
    ∀ (as : List LcArg) (k : LcCode),
      ResetContWf k = true → ResetContWf (osetChain tok idx as k) = true
  | [], _, hk => hk
  | _ :: as, k, hk => osetChain_resetContWf tok (idx + 1) as k hk

theorem releaseFieldsM_noTokenDec1 (t orig : Nat) :
    ∀ (fi rem n : Nat) (k : LcCode),
      t < n → NoTokenDec1 t k = true →
      NoTokenDec1 t ((releaseFieldsM orig fi rem k).run n).1 = true
  | _, 0, _, _, _, hk => hk
  | fi, r + 1, n, k, ht, hk => by
    unfold releaseFieldsM
    rw [passM_bind_run, freshId_run, passM_bind_run, passM_pure_run]
    dsimp only
    have ih := releaseFieldsM_noTokenDec1 t orig (fi + 1) r (n + 1) k (Nat.lt_succ_of_lt ht) hk
    have hne : (n == t) = false := beq_false_of_ne (Nat.ne_of_gt ht)
    simp [NoTokenDec1, hne, ih]

theorem releaseFieldsM_resetContWf (orig : Nat) :
    ∀ (fi rem n : Nat) (k : LcCode),
      ResetContWf k = true →
      ResetContWf ((releaseFieldsM orig fi rem k).run n).1 = true
  | _, 0, _, _, hk => hk
  | fi, r + 1, n, k, hk => by
    unfold releaseFieldsM
    rw [passM_bind_run, freshId_run, passM_bind_run, passM_pure_run]
    dsimp only
    exact releaseFieldsM_resetContWf orig (fi + 1) r (n + 1) k hk

mutual
theorem processResetContM_noTokenDec1 (t tok orig shParam : Nat) :
    ∀ (c : LcCode) (n : Nat),
      NoTokenDec1 t c = true →
      NoTokenDec1 t ((processResetContM tok orig shParam c).run n).1 = true
  | .dec y m chk k, n, h => by
    simp only [NoTokenDec1, Bool.and_eq_true] at h
    rw [processResetContM_eq_1, passM_bind_run]
    have ih := processResetContM_noTokenDec1 t tok orig shParam k n h.2
    by_cases hc : (y == tok && m == 1) = true
    · simp only [hc, ↓reduceIte, passM_pure_run, NoTokenDec1]; exact ih
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, passM_pure_run, NoTokenDec1, Bool.and_eq_true]
      exact ⟨h.1, ih⟩
  | .let_ z ty v k, n, h => by
    by_cases hru : ∃ y ci upd args, v = .reuse y ci upd args
    · rcases hru with ⟨y, ci, upd, args, rfl⟩
      simp only [NoTokenDec1, Bool.and_eq_true] at h
      rw [processResetContM_eq_2, passM_bind_run]
      let rk := (processResetContM tok orig shParam k).run n
      have ih : NoTokenDec1 t rk.1 = true :=
        processResetContM_noTokenDec1 t tok orig shParam k n h.2
      by_cases hyt : (y == tok) = true
      · simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
          hyt, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
        have hf : NoTokenDec1 t
            (if upd then .setTag tok ci.cidx (osetChain tok 0 args (.jmp rk.2 [.var tok]))
             else osetChain tok 0 args (.jmp rk.2 [.var tok])) = true := by
          have ho := osetChain_noTokenDec1 t tok 0 args (.jmp rk.2 [.var tok]) rfl
          cases upd <;> exact ho
        simp [NoTokenDec1, altsNoTokenDec1, ih, hf]
      · have hytF := Bool.eq_false_iff.mpr hyt
        simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
          hytF, Bool.false_eq_true, ↓reduceIte, passM_pure_run, NoTokenDec1, Bool.and_eq_true]
        exact ⟨h.1, ih⟩
    · have hnr : ∀ y ci u as, v ≠ .reuse y ci u as := fun y ci u as hm => hru ⟨y, ci, u, as, hm⟩
      have hv1 : NoTokenDec1 t (.let_ z ty v k) = ((z == t) || NoTokenDec1 t k) := by
        cases v <;> first | rfl | (exfalso; exact hnr _ _ _ _ rfl)
      rw [hv1] at h
      rw [processResetContM_eq_3 _ _ _ _ _ _ _ hnr]
      by_cases hzt : (z == tok) = true
      · simp only [hzt, ↓reduceIte, passM_pure_run]
        rwa [hv1]
      · have hztF := Bool.eq_false_iff.mpr hzt
        simp only [hztF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
        let rk := (processResetContM tok orig shParam k).run n
        have hv2 : NoTokenDec1 t (.let_ z ty v rk.1) = ((z == t) || NoTokenDec1 t rk.1) := by
          cases v <;> first | rfl | (exfalso; exact hnr _ _ _ _ rfl)
        rw [show ((processResetContM tok orig shParam k).run n) = rk from rfl, hv2]
        cases hzt0 : (z == t) with
        | true => rfl
        | false =>
          simp only [hzt0, Bool.false_or] at h ⊢
          exact processResetContM_noTokenDec1 t tok orig shParam k n h
  | .jp j ps body k, n, h => by
    simp only [NoTokenDec1, Bool.and_eq_true] at h
    rw [processResetContM_eq_4, passM_bind_run]
    have ihK := processResetContM_noTokenDec1 t tok orig shParam k n h.2
    by_cases hsh : ps.any (·.id == tok) = true
    · simp only [hsh, ↓reduceIte, passM_pure_run, NoTokenDec1, Bool.and_eq_true]
      exact ⟨h.1, ihK⟩
    · have hshF := Bool.eq_false_iff.mpr hsh
      simp only [hshF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run,
        NoTokenDec1, Bool.and_eq_true]
      refine ⟨?_, ihK⟩
      cases hpt : ps.any (·.id == t) with
      | true => rfl
      | false =>
        simp only [hpt, Bool.false_or] at h ⊢
        exact processResetContM_noTokenDec1 t tok orig shParam body _ h.1
  | .cases _ alts, n, h => by
    rw [processResetContM_eq_5, passM_bind_run, passM_pure_run]
    exact processResetContAltsM_noTokenDec1 t tok orig shParam alts n h
  | .oset _ _ _ k, n, h => by
    rw [processResetContM_eq_6, passM_bind_run, passM_pure_run]
    exact processResetContM_noTokenDec1 t tok orig shParam k n h
  | .uset _ _ _ k, n, h => by
    rw [processResetContM_eq_7, passM_bind_run, passM_pure_run]
    exact processResetContM_noTokenDec1 t tok orig shParam k n h
  | .sset _ _ _ _ _ k, n, h => by
    rw [processResetContM_eq_8, passM_bind_run, passM_pure_run]
    exact processResetContM_noTokenDec1 t tok orig shParam k n h
  | .setTag _ _ k, n, h => by
    rw [processResetContM_eq_9, passM_bind_run, passM_pure_run]
    exact processResetContM_noTokenDec1 t tok orig shParam k n h
  | .inc _ _ _ k, n, h => by
    rw [processResetContM_eq_10, passM_bind_run, passM_pure_run]
    exact processResetContM_noTokenDec1 t tok orig shParam k n h
  | .del _ k, n, h => by
    rw [processResetContM_eq_11, passM_bind_run, passM_pure_run]
    exact processResetContM_noTokenDec1 t tok orig shParam k n h
  | .jmp _ _, _, _ | .ret _, _, _ | .unreach, _, _ => by
    dsimp only [processResetContM]; rw [passM_pure_run]; rfl

theorem processResetContAltsM_noTokenDec1 (t tok orig shParam : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat),
      altsNoTokenDec1 t alts = true →
      altsNoTokenDec1 t ((processResetContAltsM tok orig shParam alts).run n).1 = true
  | [], _, _ => by rw [processResetContAltsM_eq_1, passM_pure_run]; rfl
  | (_, b) :: rest, n, h => by
    simp only [altsNoTokenDec1, Bool.and_eq_true] at h
    rw [processResetContAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    simp only [altsNoTokenDec1, Bool.and_eq_true]
    exact ⟨processResetContM_noTokenDec1 t tok orig shParam b n h.1,
      processResetContAltsM_noTokenDec1 t tok orig shParam rest _ h.2⟩
end

mutual
theorem processResetContM_resetContWf (tok orig shParam : Nat) :
    ∀ (c : LcCode) (n : Nat),
      ResetContWf c = true →
      ResetContWf ((processResetContM tok orig shParam c).run n).1 = true
  | .dec y m chk k, n, h => by
    simp only [ResetContWf] at h
    rw [processResetContM_eq_1, passM_bind_run]
    have ih := processResetContM_resetContWf tok orig shParam k n h
    by_cases hc : (y == tok && m == 1) = true
    · simp only [hc, ↓reduceIte, passM_pure_run, ResetContWf]; exact ih
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, passM_pure_run, ResetContWf]; exact ih
  | .let_ z ty v k, n, h => by
    by_cases hres : ∃ m o, v = .reset m o
    · rcases hres with ⟨m, o, rfl⟩
      simp only [ResetContWf, Bool.and_eq_true] at h
      have hnr : ∀ y ci u as, LcVal.reset m o ≠ .reuse y ci u as := fun _ _ _ _ hc => nomatch hc
      rw [processResetContM_eq_3 _ _ _ _ _ _ _ hnr]
      by_cases hzt : (z == tok) = true
      · simp only [hzt, ↓reduceIte, passM_pure_run, ResetContWf, Bool.and_eq_true]
        exact h
      · have hztF := Bool.eq_false_iff.mpr hzt
        simp only [hztF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run,
          ResetContWf, Bool.and_eq_true]
        exact ⟨⟨h.1.1, processResetContM_noTokenDec1 z tok orig shParam k n h.1.2⟩,
          processResetContM_resetContWf tok orig shParam k n h.2⟩
    · have hnrst : ∀ m o, v ≠ .reset m o := fun m o hm => hres ⟨m, o, hm⟩
      by_cases hru : ∃ y ci upd args, v = .reuse y ci upd args
      · rcases hru with ⟨y, ci, upd, args, rfl⟩
        simp only [ResetContWf, Bool.and_eq_true] at h
        rw [processResetContM_eq_2, passM_bind_run]
        let rk := (processResetContM tok orig shParam k).run n
        have ih : ResetContWf rk.1 = true :=
          processResetContM_resetContWf tok orig shParam k n h.2
        by_cases hyt : (y == tok) = true
        · simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
            hyt, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
          have hf : ResetContWf
              (if upd then .setTag tok ci.cidx (osetChain tok 0 args (.jmp rk.2 [.var tok]))
               else osetChain tok 0 args (.jmp rk.2 [.var tok])) = true := by
            have ho := osetChain_resetContWf tok 0 args (.jmp rk.2 [.var tok]) rfl
            cases upd <;> exact ho
          simp [ResetContWf, altsResetContWf, ih, hf]
        · have hytF := Bool.eq_false_iff.mpr hyt
          simp only [show ((processResetContM tok orig shParam k).run n) = rk from rfl,
            hytF, Bool.false_eq_true, ↓reduceIte, passM_pure_run, ResetContWf, Bool.and_eq_true]
          exact ⟨h.1, ih⟩
      · have hnr : ∀ y ci u as, v ≠ .reuse y ci u as := fun y ci u as hm => hru ⟨y, ci, u, as, hm⟩
        have hv1 : ResetContWf (.let_ z ty v k) = ResetContWf k := by
          cases v <;>
            first | rfl | (exfalso; exact hnrst _ _ rfl) | (exfalso; exact hnr _ _ _ _ rfl)
        rw [hv1] at h
        rw [processResetContM_eq_3 _ _ _ _ _ _ _ hnr]
        by_cases hzt : (z == tok) = true
        · simp only [hzt, ↓reduceIte, passM_pure_run]; rwa [hv1]
        · have hztF := Bool.eq_false_iff.mpr hzt
          simp only [hztF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run]
          let rk := (processResetContM tok orig shParam k).run n
          have hv2 : ResetContWf (.let_ z ty v rk.1) = ResetContWf rk.1 := by
            cases v <;>
              first | rfl | (exfalso; exact hnrst _ _ rfl) | (exfalso; exact hnr _ _ _ _ rfl)
          rw [show ((processResetContM tok orig shParam k).run n) = rk from rfl, hv2]
          exact processResetContM_resetContWf tok orig shParam k n h
  | .jp j ps body k, n, h => by
    simp only [ResetContWf, Bool.and_eq_true] at h
    rw [processResetContM_eq_4, passM_bind_run]
    have ihK := processResetContM_resetContWf tok orig shParam k n h.2
    by_cases hsh : ps.any (·.id == tok) = true
    · simp only [hsh, ↓reduceIte, passM_pure_run, ResetContWf, Bool.and_eq_true]
      exact ⟨h.1, ihK⟩
    · have hshF := Bool.eq_false_iff.mpr hsh
      simp only [hshF, Bool.false_eq_true, ↓reduceIte, passM_bind_run, passM_pure_run,
        ResetContWf, Bool.and_eq_true]
      exact ⟨processResetContM_resetContWf tok orig shParam body _ h.1, ihK⟩
  | .cases _ alts, n, h => by
    rw [processResetContM_eq_5, passM_bind_run, passM_pure_run]
    exact processResetContAltsM_resetContWf tok orig shParam alts n h
  | .oset _ _ _ k, n, h => by
    rw [processResetContM_eq_6, passM_bind_run, passM_pure_run]
    exact processResetContM_resetContWf tok orig shParam k n h
  | .uset _ _ _ k, n, h => by
    rw [processResetContM_eq_7, passM_bind_run, passM_pure_run]
    exact processResetContM_resetContWf tok orig shParam k n h
  | .sset _ _ _ _ _ k, n, h => by
    rw [processResetContM_eq_8, passM_bind_run, passM_pure_run]
    exact processResetContM_resetContWf tok orig shParam k n h
  | .setTag _ _ k, n, h => by
    rw [processResetContM_eq_9, passM_bind_run, passM_pure_run]
    exact processResetContM_resetContWf tok orig shParam k n h
  | .inc _ _ _ k, n, h => by
    rw [processResetContM_eq_10, passM_bind_run, passM_pure_run]
    exact processResetContM_resetContWf tok orig shParam k n h
  | .del _ k, n, h => by
    rw [processResetContM_eq_11, passM_bind_run, passM_pure_run]
    exact processResetContM_resetContWf tok orig shParam k n h
  | .jmp _ _, _, _ | .ret _, _, _ | .unreach, _, _ => by
    dsimp only [processResetContM]; rw [passM_pure_run]; rfl

theorem processResetContAltsM_resetContWf (tok orig shParam : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (n : Nat),
      altsResetContWf alts = true →
      altsResetContWf ((processResetContAltsM tok orig shParam alts).run n).1 = true
  | [], _, _ => by rw [processResetContAltsM_eq_1, passM_pure_run]; rfl
  | (_, b) :: rest, n, h => by
    simp only [altsResetContWf, Bool.and_eq_true] at h
    rw [processResetContAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    simp only [altsResetContWf, Bool.and_eq_true]
    exact ⟨processResetContM_resetContWf tok orig shParam b n h.1,
      processResetContAltsM_resetContWf tok orig shParam rest _ h.2⟩
end

mutual
theorem expandResetReuseM_preserves_wf :
    ∀ (c : LcCode) (seed : Nat),
      codeMaxId c < seed →
      ResetContWf c = true →
      ResetContWf ((expandResetReuseM c).run seed).1 = true ∧
        ∀ t < seed, NoTokenDec1 t c = true →
          NoTokenDec1 t ((expandResetReuseM c).run seed).1 = true
  | .let_ z ty v k, seed, hmax, hwf => by
    by_cases hres : ∃ n orig, v = .reset n orig
    · rcases hres with ⟨n, orig, rfl⟩
      simp only [codeMaxId, valMaxId, Nat.max_lt] at hmax
      simp only [ResetContWf, Bool.and_eq_true] at hwf
      rw [expandResetReuseM_eq_1, passM_bind_run]
      have hcond : (!ty.isScalar && ty.width == 64 && z != orig) = true := by
        simp [hwf.1.1.1.1, hwf.1.1.1.2, hwf.1.1.2]
      have ihK := expandResetReuseM_preserves_wf k seed hmax.2.2 hwf.2
      rcases hrE : (expandResetReuseM k).run seed with ⟨kExp, nExp⟩
      rw [hrE] at ihK; dsimp only at ihK ⊢
      have hseedLe : seed ≤ nExp := by
        have hm := (expandResetReuseM_maxId k seed hmax.2.2).1
        rw [hrE] at hm; exact hm
      have hkExpMax : codeMaxId kExp < nExp := by
        have hm := (expandResetReuseM_maxId k seed hmax.2.2).2
        rw [hrE] at hm; exact hm
      have hprocMax := processResetContM_maxId z orig (nExp + 1) kExp
        (nExp + 1 + 1 + 1 + 1) (by omega) (by omega) (by omega) (by omega)
      simp only [hcond, ↓reduceIte, passM_bind_run, freshId_run, passM_pure_run]
      have hprocWf := processResetContM_resetContWf z orig (nExp + 1) kExp
        (nExp + 1 + 1 + 1 + 1) ihK.1
      rcases hrP :
        (processResetContM z orig (nExp + 1) kExp).run (nExp + 1 + 1 + 1 + 1) with
        ⟨kProc, nProc⟩
      rw [hrP] at hprocWf hprocMax; dsimp only at hprocWf hprocMax ⊢
      have hrelWf := releaseFieldsM_resetContWf orig 0 n nProc
        (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) rfl
      refine ⟨by simp [ResetContWf, altsResetContWf, hprocWf, hrelWf], fun t ht hdec => ?_⟩
      simp only [NoTokenDec1] at hdec
      have hrelDec := releaseFieldsM_noTokenDec1 t orig 0 n nProc
        (.jmp nExp [.var orig, .var (nExp + 1 + 1)]) (by omega) rfl
      have hne3 : (nExp + 1 + 1 + 1 == t) = false := beq_false_of_ne (by omega)
      have hne2 : (nExp + 1 + 1 == t) = false := beq_false_of_ne (by omega)
      by_cases hzt : (z == t) = true
      · have hne1 : (nExp + 1 == t) = false := beq_false_of_ne (by omega)
        simp [NoTokenDec1, altsNoTokenDec1, hzt, hne1, hne2, hne3, hrelDec]
      · have hztF := Bool.eq_false_iff.mpr hzt
        simp only [hztF, Bool.false_or] at hdec
        have hkDec := ihK.2 t ht hdec
        have hprocDec := processResetContM_noTokenDec1 t z orig (nExp + 1) kExp
          (nExp + 1 + 1 + 1 + 1) hkDec
        rw [hrP] at hprocDec; dsimp only at hprocDec
        simp [NoTokenDec1, altsNoTokenDec1, hprocDec, hne2, hne3, hrelDec]
    · have hnr : ∀ m o, v ≠ .reset m o := fun m o hm => hres ⟨m, o, hm⟩
      simp only [codeMaxId, Nat.max_lt] at hmax
      rw [expandResetReuseM_eq_2 _ _ _ _ hnr, passM_bind_run, passM_pure_run]
      dsimp only
      by_cases hru : ∃ y ci upd args, v = .reuse y ci upd args
      · rcases hru with ⟨y, ci, upd, args, rfl⟩
        simp only [ResetContWf, Bool.and_eq_true] at hwf
        have ihK := expandResetReuseM_preserves_wf k seed hmax.2.2 hwf.2
        refine ⟨by simp [ResetContWf, hwf.1, ihK.1], fun t ht hdec => ?_⟩
        simp only [NoTokenDec1, Bool.and_eq_true] at hdec ⊢
        exact ⟨hdec.1, ihK.2 t ht hdec.2⟩
      · have hnru : ∀ y ci u as, v ≠ .reuse y ci u as :=
          fun y ci u as hm => hru ⟨y, ci, u, as, hm⟩
        have hv1 : ResetContWf (.let_ z ty v k) = ResetContWf k := by
          cases v <;> first | rfl | (exfalso; exact hnr _ _ rfl) | (exfalso; exact hnru _ _ _ _ rfl)
        rw [hv1] at hwf
        have ihK := expandResetReuseM_preserves_wf k seed hmax.2.2 hwf
        let rk := (expandResetReuseM k).run seed
        have hv2 : ResetContWf (.let_ z ty v rk.1) = ResetContWf rk.1 := by
          cases v <;> first | rfl | (exfalso; exact hnr _ _ rfl) | (exfalso; exact hnru _ _ _ _ rfl)
        refine ⟨by rw [show ((expandResetReuseM k).run seed) = rk from rfl, hv2]; exact ihK.1,
          fun t ht hdec => ?_⟩
        have hd1 : NoTokenDec1 t (.let_ z ty v k) = ((z == t) || NoTokenDec1 t k) := by
          cases v <;> first | rfl | (exfalso; exact hnru _ _ _ _ rfl)
        have hd2 : NoTokenDec1 t (.let_ z ty v rk.1) = ((z == t) || NoTokenDec1 t rk.1) := by
          cases v <;> first | rfl | (exfalso; exact hnru _ _ _ _ rfl)
        rw [hd1] at hdec
        rw [show ((expandResetReuseM k).run seed) = rk from rfl, hd2]
        cases hzt : (z == t) with
        | true => rfl
        | false =>
          simp only [hzt, Bool.false_or] at hdec ⊢
          exact ihK.2 t ht hdec
  | .jp j ps body k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    simp only [ResetContWf, Bool.and_eq_true] at hwf
    rw [expandResetReuseM_eq_3, passM_bind_run, passM_bind_run, passM_pure_run]
    dsimp only
    have ihB := expandResetReuseM_preserves_wf body seed hmax.2.2.1 hwf.1
    rcases hrb : (expandResetReuseM body).run seed with ⟨rb1, rb2⟩
    rw [hrb] at ihB; dsimp only at ihB ⊢
    have hseedB : seed ≤ rb2 := by
      have hm := (expandResetReuseM_maxId body seed hmax.2.2.1).1
      rw [hrb] at hm; exact hm
    have ihK := expandResetReuseM_preserves_wf k rb2
      (Nat.lt_of_lt_of_le hmax.2.2.2 hseedB) hwf.2
    refine ⟨by simp [ResetContWf, ihB.1, ihK.1], fun t ht hdec => ?_⟩
    simp only [NoTokenDec1, Bool.and_eq_true] at hdec ⊢
    refine ⟨?_, ihK.2 t (Nat.lt_of_lt_of_le ht hseedB) hdec.2⟩
    cases hpt : ps.any (·.id == t) with
    | true => rfl
    | false =>
      simp only [hpt, Bool.false_or] at hdec ⊢
      exact ihB.2 t ht hdec.1
  | .cases _ alts, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_4, passM_bind_run, passM_pure_run]
    dsimp only
    exact expandAltsM_preserves_wf alts seed hmax.2 hwf
  | .oset _ _ _ k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_5, passM_bind_run, passM_pure_run]
    exact expandResetReuseM_preserves_wf k seed hmax.2.2 hwf
  | .uset _ _ _ k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_6, passM_bind_run, passM_pure_run]
    exact expandResetReuseM_preserves_wf k seed hmax.2.2 hwf
  | .sset _ _ _ _ _ k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_7, passM_bind_run, passM_pure_run]
    exact expandResetReuseM_preserves_wf k seed hmax.2.2 hwf
  | .setTag _ _ k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_8, passM_bind_run, passM_pure_run]
    exact expandResetReuseM_preserves_wf k seed hmax.2 hwf
  | .inc _ _ _ k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_9, passM_bind_run, passM_pure_run]
    exact expandResetReuseM_preserves_wf k seed hmax.2 hwf
  | .dec y m _ k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_10, passM_bind_run, passM_pure_run]
    dsimp only
    have ihK := expandResetReuseM_preserves_wf k seed hmax.2 hwf
    refine ⟨ihK.1, fun t ht hdec => ?_⟩
    simp only [NoTokenDec1, Bool.and_eq_true] at hdec ⊢
    exact ⟨hdec.1, ihK.2 t ht hdec.2⟩
  | .del _ k, seed, hmax, hwf => by
    simp only [codeMaxId, Nat.max_lt] at hmax
    rw [expandResetReuseM_eq_11, passM_bind_run, passM_pure_run]
    exact expandResetReuseM_preserves_wf k seed hmax.2 hwf
  | .jmp _ _, _, _, _ | .ret _, _, _, _ | .unreach, _, _, _ => by
    dsimp only [expandResetReuseM]; rw [passM_pure_run]
    exact ⟨rfl, fun _ _ _ => rfl⟩

theorem expandAltsM_preserves_wf :
    ∀ (alts : List (LcPat × LcCode)) (seed : Nat),
      altsMaxId alts < seed →
      altsResetContWf alts = true →
      altsResetContWf ((expandAltsM alts).run seed).1 = true ∧
        ∀ t < seed, altsNoTokenDec1 t alts = true →
          altsNoTokenDec1 t ((expandAltsM alts).run seed).1 = true
  | [], _, _, _ => by
    rw [expandAltsM_eq_1, passM_pure_run]
    exact ⟨rfl, fun _ _ _ => rfl⟩
  | (_, b) :: rest, seed, hmax, hwf => by
    simp only [altsMaxId, Nat.max_lt] at hmax
    simp only [altsResetContWf, Bool.and_eq_true] at hwf
    rw [expandAltsM_eq_2, passM_bind_run, passM_bind_run, passM_pure_run]
    dsimp only
    have ihB := expandResetReuseM_preserves_wf b seed hmax.1 hwf.1
    rcases hrb : (expandResetReuseM b).run seed with ⟨rb1, rb2⟩
    rw [hrb] at ihB; dsimp only at ihB ⊢
    have hseedB : seed ≤ rb2 := by
      have hm := (expandResetReuseM_maxId b seed hmax.1).1
      rw [hrb] at hm; exact hm
    have ihR := expandAltsM_preserves_wf rest rb2
      (Nat.lt_of_lt_of_le hmax.2 hseedB) hwf.2
    refine ⟨by simp [altsResetContWf, ihB.1, ihR.1], fun t ht hdec => ?_⟩
    simp only [altsNoTokenDec1, Bool.and_eq_true] at hdec ⊢
    exact ⟨ihB.2 t ht hdec.1, ihR.2 t (Nat.lt_of_lt_of_le ht hseedB) hdec.2⟩
end

end LeanQbe.T.LeanLCNF.Passes.ResetReuse

end
