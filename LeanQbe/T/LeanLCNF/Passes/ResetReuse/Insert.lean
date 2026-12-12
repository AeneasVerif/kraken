module

public import LeanQbe.T.LeanLCNF.Passes.GrindAttr

/-!
# Pure `insertResetReuse` Compiler Pass for Impure `LeanLCNF` (`Passes.ResetReuse.Insert`)

Total, kernel-reducible implementation of Lean 4's `ResetReuse` pass
("Counting Immutable Beans", Ullrich & de Moura, IFL 2019, `R` / `D` / `S`, matching
`Lean.Compiler.LCNF.ResetReuse` and `Lean.Compiler.IR.ResetReuse`):

1. **`R` (`insertResetReuse`)**: traverses `LcCode` looking for `cases x` constructor
   alternatives on non-scalar constructors `ci`, running two passes (`relaxed = false`
   same-inductive reuse, then `relaxed = true` cross-inductive same-layout reuse) while
   preventing double-reset on nested `cases` or already-reset variables.
2. **`D` (`insertAtDeathRc` / `insertAtDeathPreRc`)**: locates the liveness boundary where
   `x` dies after its read-only field projections (`dec x 1` in explicit-RC `LcCode`, or
   immediately after the last projection in pre-RC `LcCode`).
3. **`S` (`substReuseRc` / `substReusePreRc`)**: searches the continuation for same-layout
   heap `.ctor ci' ys` allocations (`mayReuse`) and replaces them with
   `.let_ tok .tobject (.reset ci.size x)` + `.reuse tok ci' (ci.cidx != ci'.cidx) ys`
   (inserting `.dec tok 1 true` on non-reusing sibling branches in explicit-RC mode so linear
   token ownership is preserved across all paths).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.ResetReuse

open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Passes

/-! ## 1. Auxiliary Usage Predicates and Constructor Harvesting -/

/-- Whether `LcVal` stores `x` inside a newly allocated `.ctor`. -/
@[expose] def valIsCtorUsing (x : Nat) : LcVal → Bool
  | .ctor _ as => argsUseVar x as
  | _ => false

/-- Conservative check for whether `LcVal` may consume `x` as an owned argument. -/
@[expose] def valIsOwnedUse (x : Nat) : LcVal → Bool
  | .fap _ as | .pap _ as => argsUseVar x as
  | .ap f as => f == x || argsUseVar x as
  | .reset _ y => y == x
  | .reuse y _ _ as => y == x || argsUseVar x as
  | _ => false

/-- Whether `LcVal` is a `.reset` or `.reuse` instruction. -/
@[expose] def valHasResetReuse : LcVal → Bool
  | .reset _ _ | .reuse _ _ _ _ => true
  | _ => false

mutual
/-- Whether `LcCode` contains any `.reset` or `.reuse` instruction. -/
@[expose] def codeHasResetReuse : LcCode → Bool
  | .let_ _ _ v k => valHasResetReuse v || codeHasResetReuse k
  | .jp _ _ body k => codeHasResetReuse body || codeHasResetReuse k
  | .cases _ alts => altsHasResetReuse alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeHasResetReuse k
  | .jmp _ _ | .ret _ | .unreach => false

/-- `codeHasResetReuse` across `cases` alternatives. -/
@[expose] def altsHasResetReuse : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeHasResetReuse b || altsHasResetReuse rest
end

mutual
/-- Whether `LcCode` already carries explicit low-level RC / mutation instructions. -/
@[expose] def codeHasRcOps : LcCode → Bool
  | .let_ _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k => codeHasRcOps k
  | .jp _ _ body k => codeHasRcOps body || codeHasRcOps k
  | .cases _ alts => altsHasRcOps alts
  | .inc _ _ _ _ | .dec _ _ _ _ | .del _ _ | .oset _ _ _ _ | .setTag _ _ _ => true
  | .jmp _ _ | .ret _ | .unreach => false

/-- `codeHasRcOps` across `cases` alternatives. -/
@[expose] def altsHasRcOps : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeHasRcOps b || altsHasRcOps rest
end

mutual
/-- Collect all variables currently targeted by `LcVal.reset` in `LcCode`. -/
@[expose] def codeCollectResets : LcCode → List Nat
  | .let_ _ _ (.reset _ y) k => y :: codeCollectResets k
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeCollectResets k
  | .jp _ _ body k => codeCollectResets body ++ codeCollectResets k
  | .cases _ alts => altsCollectResets alts
  | .jmp _ _ | .ret _ | .unreach => []

/-- `codeCollectResets` across `cases` alternatives. -/
@[expose] def altsCollectResets : List (LcPat × LcCode) → List Nat
  | [] => []
  | (_, b) :: rest => codeCollectResets b ++ altsCollectResets rest
end

/-- Standard prelude heap constructors used as fallback layout descriptors. -/
@[expose] def preludeHeapCtors : List LcCtor :=
  [ { name := "List.cons", cidx := 1, size := 2, usize := 0, ssize := 0 }
  , { name := "Prod.mk", cidx := 0, size := 2, usize := 0, ssize := 0 }
  , { name := "PProd.mk", cidx := 0, size := 2, usize := 0, ssize := 0 }
  , { name := "Sigma.mk", cidx := 0, size := 2, usize := 0, ssize := 0 }
  , { name := "PSigma.mk", cidx := 0, size := 2, usize := 0, ssize := 0 }
  , { name := "Option.some", cidx := 1, size := 1, usize := 0, ssize := 0 }
  , { name := "Except.error", cidx := 0, size := 1, usize := 0, ssize := 0 }
  , { name := "Except.ok", cidx := 1, size := 1, usize := 0, ssize := 0 } ]

/-- Deduplicate `LcCtor` descriptors preserving first occurrences by `(name, cidx)`. -/
@[expose] def dedupCtors (cs : List LcCtor) : List LcCtor :=
  cs.foldl (fun acc c =>
    if acc.any (fun d => d.name == c.name && d.cidx == c.cidx) then acc
    else acc ++ [c]) []

mutual
/-- Harvest all `LcCtor` layout descriptors appearing in `.ctor` or `.reuse` nodes. -/
@[expose] def codeRawCtors : LcCode → List LcCtor
  | .let_ _ _ (.ctor ci _) k | .let_ _ _ (.reuse _ ci _ _) k => ci :: codeRawCtors k
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeRawCtors k
  | .jp _ _ body k => codeRawCtors body ++ codeRawCtors k
  | .cases _ alts => altsRawCtors alts
  | .jmp _ _ | .ret _ | .unreach => []

/-- `codeRawCtors` across `cases` alternatives. -/
@[expose] def altsRawCtors : List (LcPat × LcCode) → List LcCtor
  | [] => []
  | (_, b) :: rest => codeRawCtors b ++ altsRawCtors rest
end

/-- Constructor layout table harvested from `c`, extended with non-conflicting prelude ctors. -/
@[expose] def codeCollectCtors (c : LcCode) : List LcCtor :=
  dedupCtors (codeRawCtors c ++ preludeHeapCtors)

/-- Constructor layout table harvested across an entire `LcModule`. -/
@[expose] def modCollectCtors (m : LcModule) : List LcCtor :=
  dedupCtors ((m.decls.flatMap fun d => codeRawCtors d.body) ++ preludeHeapCtors)

/-- Look up a constructor layout descriptor matching `(cidx, cname)`. -/
@[expose] def lookupCtor (ctors : List LcCtor) (cidx : Nat) (cname : String) : Option LcCtor :=
  ctors.find? fun ci => ci.name == cname && ci.cidx == cidx

/-! ## 2. Layout Compatibility (`mayReuse`) -/

/-- Inductive-type prefix of a qualified constructor name (everything before the last `'.'`). -/
@[expose] def ctorTypePrefix (s : String) : String :=
  let parts := s.splitOn "."
  match parts.reverse with
  | [] | [_] => ""
  | _ :: revInit => String.intercalate "." revInit.reverse

/-- Lean 4 cell-reuse compatibility check (`Lean.Compiler.LCNF.mayReuse`):
both constructors must be non-scalar heap cells with identical `(size, usize, ssize)` layout,
and either `relaxed = true` or both belong to the same inductive type family. -/
@[expose] def mayReuse (relaxed : Bool) (c₁ c₂ : LcCtor) : Bool :=
  !c₁.isScalar && !c₂.isScalar &&
  c₁.size == c₂.size && c₁.usize == c₂.usize && c₁.ssize == c₂.ssize &&
  (relaxed || ctorTypePrefix c₁.name == ctorTypePrefix c₂.name)

/-! ## 3. Function `S`: Allocation Search and `reuse` Substitution -/

/-- Wrap non-reusing sibling `cases` branches with `.dec tok 1 true` in explicit-RC mode so
`tok` is linearly consumed on every control-flow path when at least one branch reused `tok`. -/
@[expose] def finalizeReuseAlts (rcMode : Bool) (tok : Nat) :
    List (LcPat × LcCode × Bool) → List (LcPat × LcCode)
  | [] => []
  | (pat, b, ch) :: rest =>
    let b' := if ch || !rcMode then b else .dec tok 1 true b
    (pat, b') :: finalizeReuseAlts rcMode tok rest

mutual
/-- Unified `S` (`substReuse`): search `c` for compatible `.ctor` allocations to replace with
`.reuse tok`, maintaining linear token consumption in explicit-RC mode (`rcMode = true`) and
matching `Lean.Compiler.LCNF.S.go` in pre-RC mode (`rcMode = false`). -/
@[expose] def substReuse (rcMode : Bool) (tok : Nat) (ci : LcCtor) (relaxed : Bool) :
    LcCode → LcCode × Bool
  | .let_ z ty (.ctor ci' ys) k =>
    if !ty.isScalar && ty.width == 64 && mayReuse relaxed ci ci' && ys.length == ci'.size then
      (.let_ z ty (.reuse tok ci' (ci.cidx != ci'.cidx) ys) k, true)
    else
      let (k', ch) := substReuse rcMode tok ci relaxed k
      (.let_ z ty (.ctor ci' ys) k', ch)
  | .let_ z ty v k =>
    if rcMode && (match v with
        | .ap _ _ | .pap _ _ | .reset _ _ | .reuse _ _ _ _ => true | _ => false) then
      (.let_ z ty v k, false)
    else
      let (k', ch) := substReuse rcMode tok ci relaxed k
      (.let_ z ty v k', ch)
  | .inc y n chk k =>
    let (k', ch) := substReuse rcMode tok ci relaxed k
    (.inc y n chk k', ch)
  | .dec y n chk k =>
    let (k', ch) := substReuse rcMode tok ci relaxed k
    (.dec y n chk k', ch)
  | .uset z i y k =>
    if rcMode then (.uset z i y k, false)
    else
      let (k', ch) := substReuse rcMode tok ci relaxed k
      (.uset z i y k', ch)
  | .sset z n off y ty k =>
    if rcMode then (.sset z n off y ty k, false)
    else
      let (k', ch) := substReuse rcMode tok ci relaxed k
      (.sset z n off y ty k', ch)
  | .cases discr alts =>
    let (altsRaw, anyCh) := substReuseAlts rcMode tok ci relaxed alts
    if anyCh then
      (.cases discr (finalizeReuseAlts rcMode tok altsRaw), true)
    else
      (.cases discr alts, false)
  | c => (c, false)

/-- Map `substReuse` across `cases` alternatives, tracking whether any branch succeeded. -/
@[expose] def substReuseAlts (rcMode : Bool) (tok : Nat) (ci : LcCtor) (relaxed : Bool) :
    List (LcPat × LcCode) → List (LcPat × LcCode × Bool) × Bool
  | [] => ([], false)
  | (pat, b) :: rest =>
    let (b', ch1) := substReuse rcMode tok ci relaxed b
    let (rest', ch2) := substReuseAlts rcMode tok ci relaxed rest
    ((pat, b', ch1) :: rest', ch1 || ch2)
end

/-- Pre-RC `S`: allocate fresh `tok` and wrap `c` in `let tok := reset ci.size x` if `substReuse`
replaced at least one compatible `.ctor` allocation. -/
@[expose] def tryInsertPreRc (x : Nat) (ci : LcCtor) (relaxed : Bool) (c : LcCode) :
    PassM LcCode := do
  let tok ← freshId
  let (c', ch) := substReuse false tok ci relaxed c
  if ch then
    pure (.let_ tok .tobject (.reset ci.size x) c')
  else
    pure c

/-! ## 4. Function `D`: Liveness Boundary Search and `reset` Insertion -/

mutual
/-- Explicit-RC `D`: advance past read-only projections of `x` to `.dec x 1 chk k` where `x`
is dead in `k`, then invoke `substReuse true` to replace `.dec x 1` with `.reset ci.size x`. -/
@[expose] def insertAtDeathRc (x : Nat) (ci : LcCtor) (relaxed : Bool) :
    LcCode → PassM LcCode
  | .dec y n chk k =>
    if y == x then
      if n == 1 && !codeUsesVar x k then do
        let tok ← freshId
        let (k', ch) := substReuse true tok ci relaxed k
        if ch then
          pure (.let_ tok .tobject (.reset ci.size x) k')
        else
          pure (.dec y n chk k)
      else
        pure (.dec y n chk k)
    else do
      pure (.dec y n chk (← insertAtDeathRc x ci relaxed k))
  | .let_ z ty v k =>
    if z == x || valIsCtorUsing x v || valIsOwnedUse x v then
      pure (.let_ z ty v k)
    else do
      pure (.let_ z ty v (← insertAtDeathRc x ci relaxed k))
  | .inc y n chk k =>
    if y == x then
      pure (.inc y n chk k)
    else do
      pure (.inc y n chk (← insertAtDeathRc x ci relaxed k))
  | .cases discr alts =>
    if codeUsesVar x (.cases discr alts) then
      if discr == x then
        pure (.cases discr alts)
      else do
        pure (.cases discr (← insertAtDeathRcAlts x ci relaxed alts))
    else
      pure (.cases discr alts)
  | c => pure c

/-- Map `insertAtDeathRc` across `cases` alternatives. -/
@[expose] def insertAtDeathRcAlts (x : Nat) (ci : LcCtor) (relaxed : Bool) :
    List (LcPat × LcCode) → PassM (List (LcPat × LcCode))
  | [] => pure []
  | (pat, b) :: rest => do
    let b' ← insertAtDeathRc x ci relaxed b
    let rest' ← insertAtDeathRcAlts x ci relaxed rest
    pure ((pat, b') :: rest')
end

mutual
/-- Pre-RC `D.go` (matching `Lean.Compiler.LCNF.D.go` bottom-up liveness boundary search). -/
@[expose] def insertAtDeathPreRcGo (x : Nat) (ci : LcCtor) (relaxed : Bool) :
    LcCode → PassM (LcCode × Bool)
  | .cases discr alts =>
    if codeUsesVar x (.cases discr alts) then
      if discr == x then
        pure (.cases discr alts, true)
      else do
        let alts' ← insertAtDeathPreRcAlts x ci relaxed alts
        pure (.cases discr alts', true)
    else
      pure (.cases discr alts, false)
  | .jp j ps body k =>
    if ps.any (·.id == x) then do
      let (k', fk) ← insertAtDeathPreRcGo x ci relaxed k
      pure (.jp j ps body k', fk)
    else do
      let (k', fk) ← insertAtDeathPreRcGo x ci relaxed k
      let (body', fb) ← insertAtDeathPreRcGo x ci relaxed body
      pure (.jp j ps body' k', fk || fb)
  | .let_ z ty v k =>
    if valIsCtorUsing x v then
      pure (.let_ z ty v k, true)
    else if z == x then
      pure (.let_ z ty v k, valUsesVar x v)
    else do
      let (k', found) ← insertAtDeathPreRcGo x ci relaxed k
      if found then
        pure (.let_ z ty v k', true)
      else if valIsOwnedUse x v then
        pure (.let_ z ty v k', true)
      else if valUsesVar x v then do
        let k'' ← tryInsertPreRc x ci relaxed k'
        pure (.let_ z ty v k'', true)
      else
        pure (.let_ z ty v k', false)
  | .uset z i y k =>
    if z == x then
      pure (.uset z i y k, true)
    else do
      let (k', found) ← insertAtDeathPreRcGo x ci relaxed k
      if found then
        pure (.uset z i y k', true)
      else if y == x then do
        let k'' ← tryInsertPreRc x ci relaxed k'
        pure (.uset z i y k'', true)
      else
        pure (.uset z i y k', false)
  | .sset z n off y ty k =>
    if z == x then
      pure (.sset z n off y ty k, true)
    else do
      let (k', found) ← insertAtDeathPreRcGo x ci relaxed k
      if found then
        pure (.sset z n off y ty k', true)
      else if y == x then do
        let k'' ← tryInsertPreRc x ci relaxed k'
        pure (.sset z n off y ty k'', true)
      else
        pure (.sset z n off y ty k', false)
  | c => pure (c, codeUsesVar x c)

/-- Pre-RC `D` across `cases` alternatives when `x` is still live inside `cases`. -/
@[expose] def insertAtDeathPreRcAlts (x : Nat) (ci : LcCtor) (relaxed : Bool) :
    List (LcPat × LcCode) → PassM (List (LcPat × LcCode))
  | [] => pure []
  | (pat, b) :: rest => do
    let (b', alive) ← insertAtDeathPreRcGo x ci relaxed b
    let b'' ← if alive then pure b' else tryInsertPreRc x ci relaxed b'
    let rest' ← insertAtDeathPreRcAlts x ci relaxed rest
    pure ((pat, b'') :: rest')
end

/-- Pre-RC `D` top-level entry on a `cases x` branch body. -/
@[expose] def insertAtDeathPreRc (x : Nat) (ci : LcCtor) (relaxed : Bool) (c : LcCode) :
    PassM LcCode := do
  let (c', alive) ← insertAtDeathPreRcGo x ci relaxed c
  if alive then pure c' else tryInsertPreRc x ci relaxed c'

/-! ## 5. Function `R`: Top-Level `insertResetReuse` Pass -/

mutual
/-- Single-pass `R` traversal (`relaxed = false` or `relaxed = true`) over `LcCode`. -/
@[expose] def insertResetReusePassM (ctors : List LcCtor) (rcMode relaxed : Bool)
    (already : List Nat) : LcCode → PassM LcCode
  | .cases x alts => do
    let skip := already.contains x
    let already' := if skip then already else x :: already
    let alts' ← insertResetReuseAltsM ctors rcMode relaxed already' skip x alts
    pure (.cases x alts')
  | .jp j ps body k => do
    let alreadyB := ps.foldl (fun acc p => if p.borrow then p.id :: acc else acc) already
    let body' ← insertResetReusePassM ctors rcMode relaxed alreadyB body
    let k' ← insertResetReusePassM ctors rcMode relaxed already k
    pure (.jp j ps body' k')
  | .let_ x ty v k => do
    pure (.let_ x ty v (← insertResetReusePassM ctors rcMode relaxed already k))
  | .oset x i y k => do
    pure (.oset x i y (← insertResetReusePassM ctors rcMode relaxed already k))
  | .uset x i y k => do
    pure (.uset x i y (← insertResetReusePassM ctors rcMode relaxed already k))
  | .sset x n off y ty k => do
    pure (.sset x n off y ty (← insertResetReusePassM ctors rcMode relaxed already k))
  | .setTag x cidx k => do
    pure (.setTag x cidx (← insertResetReusePassM ctors rcMode relaxed already k))
  | .inc x n chk k => do
    pure (.inc x n chk (← insertResetReusePassM ctors rcMode relaxed already k))
  | .dec x n chk k => do
    pure (.dec x n chk (← insertResetReusePassM ctors rcMode relaxed already k))
  | .del x k => do
    pure (.del x (← insertResetReusePassM ctors rcMode relaxed already k))
  | c => pure c

/-- Traverse `cases x` alternatives bottom-up, then attempt `D` on eligible `.ctor` branches. -/
@[expose] def insertResetReuseAltsM (ctors : List LcCtor) (rcMode relaxed : Bool)
    (already : List Nat) (skip : Bool) (x : Nat) :
    List (LcPat × LcCode) → PassM (List (LcPat × LcCode))
  | [] => pure []
  | (pat, b) :: rest => do
    let b1 ← insertResetReusePassM ctors rcMode relaxed already b
    let b2 ←
      if skip then
        pure b1
      else
        match pat with
        | .dflt => pure b1
        | .ctor cidx cname =>
          match lookupCtor ctors cidx cname with
          | none => pure b1
          | some ci =>
            if ci.isScalar then pure b1
            else if rcMode then insertAtDeathRc x ci relaxed b1
            else insertAtDeathPreRc x ci relaxed b1
    let rest' ← insertResetReuseAltsM ctors rcMode relaxed already skip x rest
    pure ((pat, b2) :: rest')
end

/-- Two-pass `insertResetReuse` parameterized by constructor table, borrowed variables, and
initial fresh-ID seed (`relaxed = false` same-inductive first, then `relaxed = true`). -/
@[expose] def insertResetReuseWithAt (ctors : List LcCtor) (borrowed : List Nat)
    (c : LcCode) (nextId : Nat) : LcCode × Nat :=
  let rcMode := codeHasRcOps c
  let already0 := borrowed ++ codeCollectResets c
  let (c1, n1) := (insertResetReusePassM ctors rcMode false already0 c).run nextId
  let already1 := borrowed ++ codeCollectResets c1
  (insertResetReusePassM ctors rcMode true already1 c1).run n1

/-- Two-pass `insertResetReuse` with explicit constructor table and borrowed-parameter IDs. -/
@[expose] def insertResetReuseWith (ctors : List LcCtor) (borrowed : List Nat := [])
    (c : LcCode) : LcCode :=
  (insertResetReuseWithAt ctors borrowed c (codeMaxId c + 1)).1

/-- Pure `insertResetReuse : LcCode → LcCode` pass matching Lean 4's `ResetReuse`:
harvests constructor layouts from `c` and runs the two-pass (`relaxed = false`, then
`relaxed = true`) `R`/`D`/`S` reset-reuse insertion algorithm. -/
@[expose] def insertResetReuse (c : LcCode) : LcCode :=
  insertResetReuseWith (codeCollectCtors c) [] c

/-- Declaration-level `insertResetReuse`, skipping `@&` borrowed parameters. -/
@[expose] def insertResetReuseDecl (ctors : List LcCtor) (d : LcDecl) : LcDecl :=
  let borrowed := (d.params.filter (·.borrow)).map (·.id)
  let seed := declMaxId d + 1
  { d with body := (insertResetReuseWithAt ctors borrowed d.body seed).1 }

/-- Module-level `insertResetReuse`, sharing the module-wide constructor table across all
declarations. -/
@[expose] def insertResetReuseMod (m : LcModule) : LcModule :=
  let ctors := modCollectCtors m
  { m with decls := m.decls.map (insertResetReuseDecl ctors) }

/-! ## 6. `substReuse` `codeMaxId` Upper-Bound Lemmas -/

theorem finalizeReuseAlts_maxId (rcMode : Bool) (tok : Nat) :
    ∀ (alts : List (LcPat × LcCode × Bool)) {n : Nat},
      tok < n → (∀ p ∈ alts, codeMaxId p.2.1 < n) →
      altsMaxId (finalizeReuseAlts rcMode tok alts) < n
  | [], _, _, _ => by simp [finalizeReuseAlts, altsMaxId]; omega
  | (pat, b, ch) :: rest, n, htok, hall => by
    have hb : codeMaxId b < n := hall (pat, b, ch) List.mem_cons_self
    have hr := finalizeReuseAlts_maxId rcMode tok rest htok
      (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    simp only [finalizeReuseAlts, altsMaxId]
    cases ch || !rcMode <;> simp only [↓reduceIte, codeMaxId, Bool.false_eq_true, Nat.max_lt] <;>
      exact ⟨by omega, hr⟩

mutual
theorem substReuse_maxId (rcMode : Bool) (tok : Nat) (ci : LcCtor) (relaxed : Bool) :
    ∀ (c : LcCode) {n : Nat}, tok < n → codeMaxId c < n →
      codeMaxId (substReuse rcMode tok ci relaxed c).1 < n
  | .let_ _ _ v k, _, htok, hc => by
    cases v with
    | ctor _ _ =>
      simp only [codeMaxId, valMaxId, Nat.max_lt] at hc
      simp only [substReuse]
      split
      · simp only [codeMaxId, valMaxId, Nat.max_lt]; exact ⟨hc.1, ⟨htok, hc.2.1⟩, hc.2.2⟩
      · simp only [codeMaxId, valMaxId, Nat.max_lt]
        exact ⟨hc.1, hc.2.1, substReuse_maxId rcMode tok ci relaxed k htok hc.2.2⟩
    | lit _ | erased | ap _ _ | oproj _ _ | uproj _ _ | sproj _ _ _
    | fap _ _ | pap _ _ | reset _ _ | reuse _ _ _ _ | box _ _ | unbox _ | isShared _ =>
      simp only [codeMaxId, Nat.max_lt] at hc
      simp only [substReuse]
      split
      · simp only [codeMaxId, Nat.max_lt]; exact hc
      · simp only [codeMaxId, Nat.max_lt]
        exact ⟨hc.1, hc.2.1, substReuse_maxId rcMode tok ci relaxed k htok hc.2.2⟩
  | .inc _ _ _ k, _, htok, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    simp only [substReuse, codeMaxId, Nat.max_lt]
    exact ⟨hc.1, substReuse_maxId rcMode tok ci relaxed k htok hc.2⟩
  | .dec _ _ _ k, _, htok, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    simp only [substReuse, codeMaxId, Nat.max_lt]
    exact ⟨hc.1, substReuse_maxId rcMode tok ci relaxed k htok hc.2⟩
  | .uset _ _ _ k, _, htok, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    simp only [substReuse]
    split
    · simp only [codeMaxId, Nat.max_lt]; exact hc
    · simp only [codeMaxId, Nat.max_lt]
      exact ⟨hc.1, hc.2.1, substReuse_maxId rcMode tok ci relaxed k htok hc.2.2⟩
  | .sset _ _ _ _ _ k, _, htok, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    simp only [substReuse]
    split
    · simp only [codeMaxId, Nat.max_lt]; exact hc
    · simp only [codeMaxId, Nat.max_lt]
      exact ⟨hc.1, hc.2.1, substReuse_maxId rcMode tok ci relaxed k htok hc.2.2⟩
  | .cases _ alts, _, htok, hc => by
    simp only [codeMaxId, Nat.max_lt] at hc
    simp only [substReuse]
    split
    · simp only [codeMaxId, Nat.max_lt]
      exact ⟨hc.1, finalizeReuseAlts_maxId rcMode tok _ htok
        (substReuseAlts_maxId rcMode tok ci relaxed alts htok hc.2)⟩
    · simp only [codeMaxId, Nat.max_lt]; exact hc
  | .jp _ _ _ _, _, _, hc | .jmp _ _, _, _, hc | .ret _, _, _, hc | .unreach, _, _, hc
  | .oset _ _ _ _, _, _, hc | .setTag _ _ _, _, _, hc | .del _ _, _, _, hc => by
    simp only [substReuse]; exact hc

theorem substReuseAlts_maxId (rcMode : Bool) (tok : Nat) (ci : LcCtor) (relaxed : Bool) :
    ∀ (alts : List (LcPat × LcCode)) {n : Nat}, tok < n → altsMaxId alts < n →
      ∀ p ∈ (substReuseAlts rcMode tok ci relaxed alts).1, codeMaxId p.2.1 < n
  | [], _, _, _, _, hp => by simp only [substReuseAlts] at hp; nomatch hp
  | (_, b) :: rest, _, htok, hc, p, hp => by
    simp only [altsMaxId, Nat.max_lt] at hc
    simp only [substReuseAlts] at hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact substReuse_maxId rcMode tok ci relaxed b htok hc.1
    · exact substReuseAlts_maxId rcMode tok ci relaxed rest htok hc.2 p hmem
end

section InsertStepEqs
variable {x : Nat} {ci : LcCtor} {relaxed : Bool}

theorem insertAtDeathRc_eq_1 {y n : Nat} {chk : Bool} {k : LcCode} :
    insertAtDeathRc x ci relaxed (.dec y n chk k) = (
      if y == x then
        if n == 1 && !codeUsesVar x k then do
          let tok ← freshId
          let (k', ch) := substReuse true tok ci relaxed k
          if ch then pure (.let_ tok .tobject (.reset ci.size x) k')
          else pure (.dec y n chk k)
        else pure (.dec y n chk k)
      else do pure (.dec y n chk (← insertAtDeathRc x ci relaxed k))) := rfl
theorem insertAtDeathRc_eq_2 {z : Nat} {ty : LcTy} {v : LcVal} {k : LcCode} :
    insertAtDeathRc x ci relaxed (.let_ z ty v k) = (
      if z == x || valIsCtorUsing x v || valIsOwnedUse x v then pure (.let_ z ty v k)
      else do pure (.let_ z ty v (← insertAtDeathRc x ci relaxed k))) := rfl
theorem insertAtDeathRc_eq_3 {y n : Nat} {chk : Bool} {k : LcCode} :
    insertAtDeathRc x ci relaxed (.inc y n chk k) = (
      if y == x then pure (.inc y n chk k)
      else do pure (.inc y n chk (← insertAtDeathRc x ci relaxed k))) := rfl
theorem insertAtDeathRc_eq_4 {discr : Nat} {alts : List (LcPat × LcCode)} :
    insertAtDeathRc x ci relaxed (.cases discr alts) = (
      if codeUsesVar x (.cases discr alts) then
        if discr == x then pure (.cases discr alts)
        else do pure (.cases discr (← insertAtDeathRcAlts x ci relaxed alts))
      else pure (.cases discr alts)) := rfl
theorem insertAtDeathRcAlts_eq_1 :
    insertAtDeathRcAlts x ci relaxed [] = pure [] := rfl
theorem insertAtDeathRcAlts_eq_2 {pat : LcPat} {b : LcCode} {rest : List (LcPat × LcCode)} :
    insertAtDeathRcAlts x ci relaxed ((pat, b) :: rest) = (
      do
      let b' ← insertAtDeathRc x ci relaxed b
      let rest' ← insertAtDeathRcAlts x ci relaxed rest
      pure ((pat, b') :: rest')) := rfl

theorem insertAtDeathPreRcGo_eq_1 {discr : Nat} {alts : List (LcPat × LcCode)} :
    insertAtDeathPreRcGo x ci relaxed (.cases discr alts) = (
      if codeUsesVar x (.cases discr alts) then
        if discr == x then pure (.cases discr alts, true)
        else do
          let alts' ← insertAtDeathPreRcAlts x ci relaxed alts
          pure (.cases discr alts', true)
      else pure (.cases discr alts, false)) := rfl
theorem insertAtDeathPreRcGo_eq_2 {j : Nat} {ps : List LcParam} {body k : LcCode} :
    insertAtDeathPreRcGo x ci relaxed (.jp j ps body k) = (
      if ps.any (·.id == x) then do
        let (k', fk) ← insertAtDeathPreRcGo x ci relaxed k
        pure (.jp j ps body k', fk)
      else do
        let (k', fk) ← insertAtDeathPreRcGo x ci relaxed k
        let (body', fb) ← insertAtDeathPreRcGo x ci relaxed body
        pure (.jp j ps body' k', fk || fb)) := rfl
theorem insertAtDeathPreRcGo_eq_3 {z : Nat} {ty : LcTy} {v : LcVal} {k : LcCode} :
    insertAtDeathPreRcGo x ci relaxed (.let_ z ty v k) = (
      if valIsCtorUsing x v then pure (.let_ z ty v k, true)
      else if z == x then pure (.let_ z ty v k, valUsesVar x v)
      else do
        let (k', found) ← insertAtDeathPreRcGo x ci relaxed k
        if found then pure (.let_ z ty v k', true)
        else if valIsOwnedUse x v then pure (.let_ z ty v k', true)
        else if valUsesVar x v then do
          let k'' ← tryInsertPreRc x ci relaxed k'
          pure (.let_ z ty v k'', true)
        else pure (.let_ z ty v k', false)) := rfl
theorem insertAtDeathPreRcGo_eq_4 {z i y : Nat} {k : LcCode} :
    insertAtDeathPreRcGo x ci relaxed (.uset z i y k) = (
      if z == x then pure (.uset z i y k, true)
      else do
        let (k', found) ← insertAtDeathPreRcGo x ci relaxed k
        if found then pure (.uset z i y k', true)
        else if y == x then do
          let k'' ← tryInsertPreRc x ci relaxed k'
          pure (.uset z i y k'', true)
        else pure (.uset z i y k', false)) := rfl
theorem insertAtDeathPreRcGo_eq_5 {z n off y : Nat} {ty : LcTy} {k : LcCode} :
    insertAtDeathPreRcGo x ci relaxed (.sset z n off y ty k) = (
      if z == x then pure (.sset z n off y ty k, true)
      else do
        let (k', found) ← insertAtDeathPreRcGo x ci relaxed k
        if found then pure (.sset z n off y ty k', true)
        else if y == x then do
          let k'' ← tryInsertPreRc x ci relaxed k'
          pure (.sset z n off y ty k'', true)
        else pure (.sset z n off y ty k', false)) := rfl
theorem insertAtDeathPreRcAlts_eq_1 :
    insertAtDeathPreRcAlts x ci relaxed [] = pure [] := rfl
theorem insertAtDeathPreRcAlts_eq_2 {pat : LcPat} {b : LcCode} {rest : List (LcPat × LcCode)} :
    insertAtDeathPreRcAlts x ci relaxed ((pat, b) :: rest) = (do
      let (b', alive) ← insertAtDeathPreRcGo x ci relaxed b
      let b'' ← if alive then pure b' else tryInsertPreRc x ci relaxed b'
      let rest' ← insertAtDeathPreRcAlts x ci relaxed rest
      pure ((pat, b'') :: rest')) := rfl

variable {ctors : List LcCtor} {rcMode : Bool} {already : List Nat}

theorem insertResetReusePassM_eq_1 {alts : List (LcPat × LcCode)} :
    insertResetReusePassM ctors rcMode relaxed already (.cases x alts) = (
      do
      let skip := already.contains x
      let already' := if skip then already else x :: already
      let alts' ← insertResetReuseAltsM ctors rcMode relaxed already' skip x alts
      pure (.cases x alts')) := rfl
theorem insertResetReusePassM_eq_2 {j : Nat} {ps : List LcParam} {body k : LcCode} :
    insertResetReusePassM ctors rcMode relaxed already (.jp j ps body k) = (
      do
      let alreadyB := ps.foldl (fun acc p => if p.borrow then p.id :: acc else acc) already
      let body' ← insertResetReusePassM ctors rcMode relaxed alreadyB body
      let k' ← insertResetReusePassM ctors rcMode relaxed already k
      pure (.jp j ps body' k')) := rfl
theorem insertResetReusePassM_eq_3 {ty : LcTy} {v : LcVal} {k : LcCode} :
    insertResetReusePassM ctors rcMode relaxed already (.let_ x ty v k) = (
      do
      pure (.let_ x ty v (← insertResetReusePassM ctors rcMode relaxed already k))) := rfl
theorem insertResetReusePassM_eq_4 {i : Nat} {y : LcArg} {k : LcCode} :
    insertResetReusePassM ctors rcMode relaxed already (.oset x i y k) = (
      do
      pure (.oset x i y (← insertResetReusePassM ctors rcMode relaxed already k))) := rfl
theorem insertResetReusePassM_eq_5 {i y : Nat} {k : LcCode} :
    insertResetReusePassM ctors rcMode relaxed already (.uset x i y k) = (
      do
      pure (.uset x i y (← insertResetReusePassM ctors rcMode relaxed already k))) := rfl
theorem insertResetReusePassM_eq_6 {n off y : Nat} {ty : LcTy} {k : LcCode} :
    insertResetReusePassM ctors rcMode relaxed already (.sset x n off y ty k) = (
      do
      pure (.sset x n off y ty (← insertResetReusePassM ctors rcMode relaxed already k))) := rfl
theorem insertResetReusePassM_eq_7 {cidx : Nat} {k : LcCode} :
    insertResetReusePassM ctors rcMode relaxed already (.setTag x cidx k) = (
      do
      pure (.setTag x cidx (← insertResetReusePassM ctors rcMode relaxed already k))) := rfl
theorem insertResetReusePassM_eq_8 {n : Nat} {chk : Bool} {k : LcCode} :
    insertResetReusePassM ctors rcMode relaxed already (.inc x n chk k) = (
      do
      pure (.inc x n chk (← insertResetReusePassM ctors rcMode relaxed already k))) := rfl
theorem insertResetReusePassM_eq_9 {n : Nat} {chk : Bool} {k : LcCode} :
    insertResetReusePassM ctors rcMode relaxed already (.dec x n chk k) = (
      do
      pure (.dec x n chk (← insertResetReusePassM ctors rcMode relaxed already k))) := rfl
theorem insertResetReusePassM_eq_10 {k : LcCode} :
    insertResetReusePassM ctors rcMode relaxed already (.del x k) = (
      do
      pure (.del x (← insertResetReusePassM ctors rcMode relaxed already k))) := rfl
theorem insertResetReuseAltsM_eq_1 {skip : Bool} :
    insertResetReuseAltsM ctors rcMode relaxed already skip x [] = pure [] := rfl
theorem insertResetReuseAltsM_eq_2 {skip : Bool} {pat : LcPat} {b : LcCode}
    {rest : List (LcPat × LcCode)} :
    insertResetReuseAltsM ctors rcMode relaxed already skip x ((pat, b) :: rest) = (
      do
      let b1 ← insertResetReusePassM ctors rcMode relaxed already b
      let b2 ←
        if skip then pure b1
        else
          match pat with
          | .dflt => pure b1
          | .ctor cidx cname =>
            match lookupCtor ctors cidx cname with
            | none => pure b1
            | some ci =>
              if ci.isScalar then pure b1
              else if rcMode then insertAtDeathRc x ci relaxed b1
              else insertAtDeathPreRc x ci relaxed b1
      let rest' ← insertResetReuseAltsM ctors rcMode relaxed already skip x rest
      pure ((pat, b2) :: rest')) := rfl
end InsertStepEqs

end LeanQbe.T.LeanLCNF.Passes.ResetReuse

end
