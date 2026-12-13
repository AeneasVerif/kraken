module

public import LeanQbe.T.IL
public import LeanQbe.T.Ops
public import LeanQbe.T.Fold
public import LeanQbe.T.Flat
public import LeanQbe.T.WP
public import LeanQbe.T.Module
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.FoldLemmas
public import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.MemLemmas

/-!
# Executable and Verified First-Order Interpreter for Deterministic Kissat IL

This leaf module provides an additive, purely verified Lean executable interpreter
for the deterministic Kissat IL subset (`TFlat` + `OpCode.eval?` + `fuel` + `Kraken.Mem 64`),
along with full formal soundness proofs relating axiomatic `Func.wp` / `ModuleOk` semantics
and fuel-indexed evaluation:
- Complete coverage of the Kissat IL subset: `bool`, `i8`, `i32`, `i64`, all deterministic
  arithmetic, bitwise, shifts, comparisons, extensions, truncations, `ofBool`, `udiv`, `urem`,
  `select`, `umulw`, memory `load`/`store`, direct acyclic `.call`s, `.group`/`.jump`/`.jnz`/`.ret`,
  and `hlt` trap to undefined behavior.
- Full soundness theorems:
  - `interpFlat_sound`: `FramesRel` + `wp` implies `InterpOk` for flat terms.
  - `interpFunc_sound`: `ModuleEnvSound` + `Func.Wf` + `Func.wp` implies `InterpOk` for functions.
  - `interpFn_sound`: `ModuleEnvSound` + `Fn.Wf` + `Func.wp` implies `InterpOk` for top-level `Fn`s.
  - `interpModule_sound`: `ModuleEnvSound` + `lookupFn` + `Func.Wf` + `Func.wp` implies `InterpOk`.
  - `interpModule_not_ub`: `wp` guarantees absence of undefined behavior (`interp ≠ .ub`).
  - `interpModule_ok_witness`: any terminating `.ok` execution witnesses exact postcondition `Q`.
  - `ModuleOk.env_sound`: a verified closed module (`ModuleOk Γ M`, `M.externs = []`) produces
    a sound evaluation environment (`ModuleEnvSound (Env.ofModule M Γ) M`).
- All proofs are free of `sorry` and depend strictly on standard Lean axioms (`std3`: `propext`,
  `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false

public section

namespace LeanQbe.T

/-! ## Interpreter Data Structures and Execution Semantics -/

/-- Result of interpreter execution. -/
inductive InterpResult (rs : List Ty) where
  | ok (res : Tup Val rs) (m : Mem 64)
  | outOfFuel
  | ub
  | exit (f : Sym) {as : List Ty} (args : Tup Val as) (m : Mem 64)

/-- Postcondition satisfaction for an interpreter result. -/
@[expose] def InterpOk {rs : List Ty} (Q : Post rs) (X : XPost) : InterpResult rs → Prop
  | .ok res m' => Q res m'
  | .outOfFuel => True
  | .ub => False
  | .exit f args m' => X f _ args m'

theorem InterpOk.mono {rs : List Ty} {Q Q' : Post rs} {X X' : XPost}
    (hQ : ∀ r m, Q r m → Q' r m) (hX : ∀ f as args m, X f as args m → X' f as args m)
    {r : InterpResult rs} (h : InterpOk Q X r) : InterpOk Q' X' r := by
  cases r with
  | ok res m' => exact hQ res m' h
  | outOfFuel => trivial
  | ub => exact False.elim h
  | exit f args m' => exact hX f _ args m' h

/-- Group frame capturing the mutually recursive block entries and captured value environment. -/
structure GroupFrame (rs : List Ty) where
  entries : List ((ts : List Ty) × TFlat rs)
  vs : List ((t : Ty) × Val t)

/-- Convert mutually recursive `TBlocks` into a flat list of entries prepended to `acc`. -/
@[expose] def pushTBlocks {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig →
    List ((ts : List Ty) × TFlat rs) → List ((ts : List Ty) × TFlat rs)
  | [], .nil, acc => acc
  | _ :: _, .cons (ts := ts) b bs, acc => pushTBlocks bs (⟨ts, b⟩ :: acc)

/-- Construct a `GroupFrame` from `TBlocks` and current environment `vs`. -/
@[expose] def GroupFrame.ofTBlocks {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (vs : List ((t : Ty) × Val t)) : GroupFrame rs :=
  ⟨pushTBlocks bodies [], vs⟩

/-- Dynamic label lookup traversing lexical group frames using relative de Bruijn index `j`. -/
@[expose] def lookupLabel {rs : List Ty} : List (GroupFrame rs) → Nat →
    Option ((ts : List Ty) × TFlat rs × List ((t : Ty) × Val t) × List (GroupFrame rs))
  | [], _ => none
  | frame :: rest, j =>
    if j < frame.entries.length then
      match listGet? frame.entries j with
      | some ⟨ts, b⟩ => some ⟨ts, b, frame.vs, frame :: rest⟩
      | none => none
    else
      lookupLabel rest (j - frame.entries.length)

/-- Total number of block entries across all active lexical group frames. -/
@[expose] def frameEntriesCount {rs : List Ty} : List (GroupFrame rs) → Nat
  | [] => 0
  | frame :: rest => frame.entries.length + frameEntriesCount rest

/-- Evaluate an argument in the runtime environment `vs`. -/
@[expose] def evalArg (vs : List ((t : Ty) × Val t)) {t : Ty} : Arg K t → Option (Val t)
  | .var i => lookupV vs t i
  | .imm c => some c

/-- Evaluate a tuple of arguments in the runtime environment `vs`. -/
@[expose] def evalArgs (vs : List ((t : Ty) × Val t)) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup Val ts)
  | [], () => some ()
  | _ :: _, (a, as) => do
    let v ← evalArg vs a
    let vs' ← evalArgs vs as
    some (v, vs')

/-- Evaluate an operation using the deterministic `OpCode.eval?`. -/
@[expose] def evalOp (vs : List ((t : Ty) × Val t)) {rs : List Ty} (op : Op K rs) :
    Option (Tup Val rs) := do
  let args ← evalArgs vs op.args
  op.code.eval? args

/-- Look up a function by symbol name and signature in a `Module`. -/
@[expose] def lookupFn (M : Module) (f : Sym) (as bs : List Ty) : Option (Func as bs) :=
  match M.fns.find? (fun fn => fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) with
  | some fn =>
    match listTyDecEq fn.as as, listTyDecEq fn.rs bs with
    | isTrue h1, isTrue h2 => some (h1 ▸ h2 ▸ fn.body)
    | _, _ => none
  | none => none

/-- Default initial guest stack pointer (`16`-byte aligned) for `stackalloc` execution. -/
@[expose] def defaultGuestSp : Nat := 0x7FFF00000000

/-- Check that `[p, p + n)` is completely unmapped in `m`. -/
@[expose] def memRangeFree (m : Mem 64) (p : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => !(m.contains (p + BitVec.ofNat 64 n)) && memRangeFree m p n

/-- Erase `[p, p + n)` from `m` (reclaiming a stack-allocated region on scope exit). -/
@[expose] def freeMemRange (m : Mem 64) (p : BitVec 64) : Nat → Mem 64
  | 0 => m
  | n + 1 => (freeMemRange m p n).erase (p + BitVec.ofNat 64 n)

/-- Deterministically bump guest `sp` down by `size` rounded to `16`-byte alignment. -/
@[expose] def nextGuestSp (sp size : Nat) : Option (Nat × BitVec 64) :=
  if size ≤ sp && sp ≤ 0xFFFFFFFFFFFFFFFF then
    let sp' := ((sp - size) / 16) * 16
    some (sp', BitVec.ofNat 64 sp')
  else none

/-- Internal core execution result supporting `stackalloc` `done` continuation exits. -/
inductive CoreResult (rs : List Ty) where
  | ok (res : Tup Val rs) (m : Mem 64)
  | done (ts : List Ty) (args : Tup Val ts) (m : Mem 64)
  | outOfFuel
  | ub
  | exit (f : Sym) {as : List Ty} (args : Tup Val as) (m : Mem 64)

/-- Postcondition satisfaction for `CoreResult` (with optional active `done` continuation). -/
@[expose] def CoreOk {rs : List Ty} (Q : Post rs) (X : XPost) :
    Option ((ts : List Ty) × Cont ts) → CoreResult rs → Prop
  | _, .ok res m' => Q res m'
  | some ⟨ts, d⟩, .done ts' args m' => ∃ h : ts' = ts, d (h ▸ args) m'
  | none, .done _ _ _ => False
  | _, .outOfFuel => True
  | _, .ub => False
  | _, .exit f args m' => X f _ args m'

/-- Core fuel-indexed interpreter supporting `stackalloc` with guest `sp` and `done` exits. -/
@[expose] def interpCore (M : Module) (sp : Nat) (fuel : Nat) (doneSig? : Option (List Ty))
    {rs : List Ty} (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (tf : TFlat rs) (m : Mem 64) : CoreResult rs :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match tf with
    | .let_ op k =>
      match evalOp vs op with
      | some r => interpCore M sp fuel doneSig? ls (pushTup r vs) k m
      | none => .ub
    | .roAddr _ _ => .ub
    | .fnAddr _ _ => .ub
    | .load t a k =>
      match evalArg vs a with
      | some a_val =>
        match loadVal m t a_val with
        | some v => interpCore M sp fuel doneSig? ls (⟨t, v⟩ :: vs) k m
        | none => .ub
      | none => .ub
    | .store (t := t) v a k =>
      match evalArg vs v, evalArg vs a with
      | some v_val, some a_val =>
        match m.loadInt a_val t.bytes with
        | some _ => interpCore M sp fuel doneSig? ls vs k (storeMem m t a_val v_val)
        | none => .ub
      | _, _ => .ub
    | .call f (as := as) bs args k _ =>
      match evalArgs vs args with
      | some vargs =>
        match lookupFn M f as bs with
        | some calleeBody =>
          let calleeTf := reifyFunc calleeBody
          match interpCore M sp fuel none [] (pushTup vargs []) calleeTf m with
          | .ok rets m' => interpCore M sp fuel doneSig? ls (pushTup rets vs) k m'
          | .done _ _ _ => .ub
          | .outOfFuel => .outOfFuel
          | .ub => .ub
          | .exit sym eargs m' => .exit sym eargs m'
        | none => .ub
      | none => .ub
    | .callTable tbl (as := as) bs idx args k =>
      match evalArg vs idx, evalArgs vs args with
      | some vidx, some vargs =>
        match tbl.targets[vidx.toNat]? with
        | some f =>
          match lookupFn M f as bs with
          | some calleeBody =>
            let calleeTf := reifyFunc calleeBody
            match interpCore M sp fuel none [] (pushTup vargs []) calleeTf m with
            | .ok rets m' => interpCore M sp fuel doneSig? ls (pushTup rets vs) k m'
            | .done _ _ _ => .ub
            | .outOfFuel => .outOfFuel
            | .ub => .ub
            | .exit sym eargs m' => .exit sym eargs m'
          | none => .ub
        | none => .ub
      | _, _ => .ub
    | .callInd _ _ _ _ => .ub
    | .stackalloc size align ts body k =>
      if checkStackAllocOk size align then
        match nextGuestSp sp size with
        | some (sp', p) =>
          if memRangeFree m p size then
            let m_all := m.union ((List.replicate size (0 : UInt8)).At p)
            match interpCore M sp' fuel (some ts) [] (⟨i64, p⟩ :: vs) body m_all with
            | .done ts' vargs m_out =>
              match listTyDecEq ts' ts with
              | isTrue hts =>
                let vargs' : Tup Val ts := hts ▸ vargs
                interpCore M sp fuel doneSig? ls (pushTup vargs' vs) k
                  (freeMemRange m_out p size)
              | isFalse _ => .ub
            | .ok rets m_out => .ok rets (freeMemRange m_out p size)
            | .outOfFuel => .outOfFuel
            | .ub => .ub
            | .exit sym eargs m_out => .exit sym eargs (freeMemRange m_out p size)
          else .outOfFuel
        | none => .outOfFuel
      else .ub
    | .jnz c t e =>
      match evalArg vs c with
      | some true => interpCore M sp fuel doneSig? ls vs t m
      | some false => interpCore M sp fuel doneSig? ls vs e m
      | none => .ub
    | .jump (ts := ts) j args =>
      match evalArgs vs args with
      | some vargs =>
        match lookupLabel ls j with
        | some ⟨ts', b, vs_tgt, ls_tgt⟩ =>
          match listTyDecEq ts' ts with
          | isTrue hts =>
            let vargs' : Tup Val ts' := hts ▸ vargs
            interpCore M sp fuel doneSig? ls_tgt (pushTup vargs' vs_tgt) b m
          | isFalse _ => .ub
        | none =>
          match doneSig? with
          | some ts_done =>
            if j == frameEntriesCount ls then
              match listTyDecEq ts_done ts with
              | isTrue hts => .done ts_done (hts ▸ vargs) m
              | isFalse _ => .ub
            else .ub
          | none => .ub
      | none => .ub
    | .ret vs' =>
      match evalArgs vs vs' with
      | some rets => .ok rets m
      | none => .ub
    | .exit f args =>
      match evalArgs vs args with
      | some eargs => .exit f eargs m
      | none => .ub
    | .hlt => .ub
    | .group bodies k =>
      let frame := GroupFrame.ofTBlocks bodies vs
      interpCore M sp fuel doneSig? (frame :: ls) vs k m

/-- Core fuel-indexed interpreter for flat first-order IL terms (`TFlat`). -/
@[expose] def interpFlat (M : Module) (fuel : Nat) {rs : List Ty}
    (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (tf : TFlat rs) (m : Mem 64) : InterpResult rs :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match tf with
    | .let_ op k =>
      match evalOp vs op with
      | some r => interpFlat M fuel ls (pushTup r vs) k m
      | none => .ub
    | .roAddr _ _ => .ub
    | .fnAddr _ _ => .ub
    | .load t a k =>
      match evalArg vs a with
      | some a_val =>
        match loadVal m t a_val with
        | some v => interpFlat M fuel ls (⟨t, v⟩ :: vs) k m
        | none => .ub
      | none => .ub
    | .callTable tbl (as := as) bs idx args k =>
      match evalArg vs idx, evalArgs vs args with
      | some vidx, some vargs =>
        match tbl.targets[vidx.toNat]? with
        | some f =>
          match lookupFn M f as bs with
          | some calleeBody =>
            let calleeTf := reifyFunc calleeBody
            match interpFlat M fuel [] (pushTup vargs []) calleeTf m with
            | .ok rets m' => interpFlat M fuel ls (pushTup rets vs) k m'
            | .outOfFuel => .outOfFuel
            | .ub => .ub
            | .exit sym eargs m' => .exit sym eargs m'
          | none => .ub
        | none => .ub
      | _, _ => .ub
    | .callInd _ _ _ _ => .ub
    | .store (t := t) v a k =>
      match evalArg vs v, evalArg vs a with
      | some v_val, some a_val =>
        match m.loadInt a_val t.bytes with
        | some _ => interpFlat M fuel ls vs k (storeMem m t a_val v_val)
        | none => .ub
      | _, _ => .ub
    | .call f (as := as) bs args k _ =>
      match evalArgs vs args with
      | some vargs =>
        match lookupFn M f as bs with
        | some calleeBody =>
          let calleeTf := reifyFunc calleeBody
          match interpFlat M fuel [] (pushTup vargs []) calleeTf m with
          | .ok rets m' => interpFlat M fuel ls (pushTup rets vs) k m'
          | .outOfFuel => .outOfFuel
          | .ub => .ub
          | .exit sym eargs m' => .exit sym eargs m'
        | none => .ub
      | none => .ub
    | .stackalloc _ _ _ _ _ => .outOfFuel
    | .jnz c t e =>
      match evalArg vs c with
      | some true => interpFlat M fuel ls vs t m
      | some false => interpFlat M fuel ls vs e m
      | none => .ub
    | .jump (ts := ts) j args =>
      match evalArgs vs args with
      | some vargs =>
        match lookupLabel ls j with
        | some ⟨ts', b, vs_tgt, ls_tgt⟩ =>
          match listTyDecEq ts' ts with
          | isTrue hts =>
            let vargs' : Tup Val ts' := hts ▸ vargs
            interpFlat M fuel ls_tgt (pushTup vargs' vs_tgt) b m
          | isFalse _ => .ub
        | none => .ub
      | none => .ub
    | .ret vs' =>
      match evalArgs vs vs' with
      | some rets => .ok rets m
      | none => .ub
    | .exit f args =>
      match evalArgs vs args with
      | some eargs => .exit f eargs m
      | none => .ub
    | .hlt => .ub
    | .group bodies k =>
      let frame := GroupFrame.ofTBlocks bodies vs
      interpFlat M fuel (frame :: ls) vs k m

/-- Interpret a `Func` by reifying to `TFlat` and initializing arguments. -/
@[expose] def interpFunc (M : Module) (fuel : Nat) {as rs : List Ty}
    (f : Func as rs) (args : Tup Val as) (m : Mem 64) : InterpResult rs :=
  interpFlat M fuel [] (pushTup args []) (reifyFunc f) m

/-- Interpret a top-level `Fn`. -/
@[expose] def interpFn (M : Module) (fuel : Nat) (fn : Fn)
    (args : Tup Val fn.as) (m : Mem 64) : InterpResult fn.rs :=
  interpFunc M fuel fn.body args m

/-- Interpret a whole module from a designated entry symbol. -/
@[expose] def interpModule (M : Module) (fuel : Nat) (entry : Sym)
    (as rs : List Ty) (args : Tup Val as) (m : Mem 64) : InterpResult rs :=
  match lookupFn M entry as rs with
  | some f => interpFunc M fuel f args m
  | none => .ub

/-- Convert a top-level `CoreResult` (with no active `done` scope) into `InterpResult`. -/
@[expose] def CoreResult.toInterpResult {rs : List Ty} : CoreResult rs → InterpResult rs
  | .ok res m => .ok res m
  | .done _ _ _ => .ub
  | .outOfFuel => .outOfFuel
  | .ub => .ub
  | .exit f args m => .exit f args m

/-- Interpret a `TFlat` term with `stackalloc` guest stack support starting at `sp`. -/
@[expose] def interpFlatStack (M : Module) (sp : Nat := defaultGuestSp) (fuel : Nat)
    {rs : List Ty} (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (tf : TFlat rs) (m : Mem 64) : InterpResult rs :=
  (interpCore M sp fuel none ls vs tf m).toInterpResult

/-- Interpret a `Func` with `stackalloc` guest stack support. -/
@[expose] def interpFuncStack (M : Module) (fuel : Nat) {as rs : List Ty}
    (f : Func as rs) (args : Tup Val as) (m : Mem 64) (sp : Nat := defaultGuestSp) :
    InterpResult rs :=
  interpFlatStack M sp fuel [] (pushTup args []) (reifyFunc f) m

/-- Interpret a top-level `Fn` with `stackalloc` guest stack support. -/
@[expose] def interpFnStack (M : Module) (fuel : Nat) (fn : Fn)
    (args : Tup Val fn.as) (m : Mem 64) (sp : Nat := defaultGuestSp) : InterpResult fn.rs :=
  interpFuncStack M fuel fn.body args m sp

/-- Interpret a whole module from `entry` with `stackalloc` guest stack support. -/
@[expose] def interpModuleStack (M : Module) (fuel : Nat) (entry : Sym)
    (as rs : List Ty) (args : Tup Val as) (m : Mem 64) (sp : Nat := defaultGuestSp) :
    InterpResult rs :=
  match lookupFn M entry as rs with
  | some f => interpFuncStack M fuel f args m sp
  | none => .ub

mutual
/-- `true` iff `TFlat rs` contains no `.stackalloc` node. -/
@[expose] def TFlat.noStackAlloc {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k => k.noStackAlloc
  | .roAddr _ k => k.noStackAlloc
  | .fnAddr _ k => k.noStackAlloc
  | .load _ _ k => k.noStackAlloc
  | .store _ _ k => k.noStackAlloc
  | .call _ _ _ k _ => k.noStackAlloc
  | .callTable _ _ _ _ k => k.noStackAlloc
  | .callInd _ _ _ k => k.noStackAlloc
  | .stackalloc _ _ _ _ _ => false
  | .jnz _ t e => t.noStackAlloc && e.noStackAlloc
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group bodies k => bodies.noStackAlloc && k.noStackAlloc

/-- `true` iff `TBlocks rs sig` contains no `.stackalloc` node. -/
@[expose] def TBlocks.noStackAlloc {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => b.noStackAlloc && bs.noStackAlloc
end

/-- `true` iff `fn.body` contains no `.stackalloc` node. -/
@[expose] def Fn.noStackAlloc (fn : Fn) : Bool := (reifyFunc fn.body).noStackAlloc

/-- `true` iff every function in `M` contains no `.stackalloc` node. -/
@[expose] def Module.noStackAlloc (M : Module) : Bool := M.fns.all Fn.noStackAlloc

/-- Typeclass witnessing that a module uses no `Expr.stackalloc` nodes (required for
unconditional termination / `detOutcome_spec` since `stackalloc` WP is universal over
arbitrary fresh addresses). -/
class ModuleNoStackAlloc (M : Module) : Prop where
  noStackAlloc : M.noStackAlloc = true

theorem ModuleNoStackAlloc.fn_noStackAlloc {M : Module} [h : ModuleNoStackAlloc M]
    {fn : Fn} (hfn : fn ∈ M.fns) : (reifyFunc fn.body).noStackAlloc = true :=
  List.all_eq_true.mp h.noStackAlloc fn hfn

/-! ## Helper Lemmas Relating Evaluation and Denotation -/

theorem evalArg_eq_denoteArg (vs : List ((t : Ty) × Val t)) {t : Ty} (a : Arg K t) :
    evalArg vs a = (denoteArg vs a).map Arg.val := by
  cases a with
  | var i =>
    dsimp only [evalArg, denoteArg]
    cases lookupV vs t i with
    | none => rfl
    | some v => rfl
  | imm c => rfl

theorem evalArg_of_denoteArg {vs : List ((t : Ty) × Val t)} {t : Ty} {a : Arg K t} {a' : Arg Val t}
    (h : denoteArg vs a = some a') : evalArg vs a = some a'.val := by
  have := evalArg_eq_denoteArg vs a
  rw [h] at this
  exact this

theorem evalArgs_eq_denoteArgs (vs : List ((t : Ty) × Val t)) :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    evalArgs vs args = (denoteArgs vs args).map vals
  | [], () => rfl
  | _ :: _, (a, as) => by
    dsimp only [evalArgs, denoteArgs, Option.bind_eq_bind]
    rw [evalArg_eq_denoteArg vs a, evalArgs_eq_denoteArgs vs as]
    cases denoteArg vs a <;> cases denoteArgs vs as <;> rfl

theorem evalArgs_of_denoteArgs {vs : List ((t : Ty) × Val t)} :
    {ts : List Ty} → {args : Tup (Arg K) ts} → {args' : Tup (Arg Val) ts} →
    denoteArgs vs args = some args' → evalArgs vs args = some (vals args')
  | [], (), (), _ => rfl
  | _ :: _, (a, as), (a', as'), h => by
    dsimp only [denoteArgs] at h
    revert h
    cases h1 : denoteArg vs a <;> cases h2 : denoteArgs vs as <;> intro h
    · contradiction
    · contradiction
    · contradiction
    · cases h
      dsimp only [evalArgs]
      rw [evalArg_of_denoteArg h1, evalArgs_of_denoteArgs h2]
      rfl

theorem pushTup_append {α : Type} {f : α → Type} :
    {as : List α} → (xs : Tup f as) → (acc : List ((a : α) × f a)) →
    pushTup xs acc = pushTup xs [] ++ acc
  | [], () , acc => rfl
  | a :: as, (x, xs), acc => by
    change pushTup xs (⟨a, x⟩ :: acc) = pushTup xs [⟨a, x⟩] ++ acc
    rw [pushTup_append xs (⟨a, x⟩ :: acc), pushTup_append xs [⟨a, x⟩]]
    simp only [List.append_assoc, List.singleton_append]

theorem pushTBlocks_append {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((ts : List Ty) × TFlat rs)) →
    pushTBlocks bodies acc = pushTBlocks bodies [] ++ acc
  | [], .nil, acc => rfl
  | _ :: _, .cons (ts := ts) b bs, acc => by
    change pushTBlocks bs (⟨ts, b⟩ :: acc) = pushTBlocks bs [⟨ts, b⟩] ++ acc
    rw [pushTBlocks_append bs (⟨ts, b⟩ :: acc), pushTBlocks_append bs [⟨ts, b⟩]]
    simp only [List.append_assoc, List.singleton_append]

theorem pushTBlocks_length {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (pushTBlocks bodies []).length = sig.length
  | [], .nil => rfl
  | ts :: sig, .cons b bs => by
    change (pushTBlocks bs [⟨ts, b⟩]).length = (ts :: sig).length
    rw [pushTBlocks_append bs [⟨ts, b⟩]]
    simp [pushTBlocks_length bs]

/-! ## Opcode Soundness Theorem across all 67 OpCodes -/

theorem evalFloat1_isSome
    (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (t : Ty) (a : Val t) :
    (evalFloat1 op t a).isSome = true := by
  induction t with
  | float _ | bool | bits _ => rfl
  | pair s u ihs ihu =>
    dsimp only [evalFloat1]
    rcases Option.isSome_iff_exists.1 (ihs a.1) with ⟨r1, hr1⟩
    rcases Option.isSome_iff_exists.1 (ihu a.2) with ⟨r2, hr2⟩
    simp [hr1, hr2]

theorem evalFloat2_isSome (op : Float.Model.Format → Float.Model.UnpackedFloat →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (t : Ty) (a b : Val t) :
    (evalFloat2 op t a b).isSome = true := by
  induction t with
  | float _ | bool | bits _ => rfl
  | pair s u ihs ihu =>
    dsimp only [evalFloat2]
    rcases Option.isSome_iff_exists.1 (ihs a.1 b.1) with ⟨r1, hr1⟩
    rcases Option.isSome_iff_exists.1 (ihu a.2 b.2) with ⟨r2, hr2⟩
    simp [hr1, hr2]

theorem evalFloat3_isSome (op : Float.Model.Format → Float.Model.UnpackedFloat →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat)
    (t : Ty) (a b c : Val t) :
    (evalFloat3 op t a b c).isSome = true := by
  induction t with
  | float _ | bool | bits _ => rfl
  | pair s u ihs ihu =>
    dsimp only [evalFloat3]
    rcases Option.isSome_iff_exists.1 (ihs a.1 b.1 c.1) with ⟨r1, hr1⟩
    rcases Option.isSome_iff_exists.1 (ihu a.2 b.2 c.2) with ⟨r2, hr2⟩
    simp [hr1, hr2]

/-- Exact operational soundness for all 67 OpCodes: `wp` guarantees `eval?` produces a result
    satisfying `post`. -/
theorem OpCode.eval?_of_wp : {sig rs : List Ty} → (c : OpCode sig rs) → (args : Tup Val sig) →
    {post : Tup Val rs → Prop} → c.wp args post → ∃ res, c.eval? args = some res ∧ post res
  | _, _, .copy _, (_, ()), _, hw | _, _, .declassify _, (_, ()), _, hw
  | _, _, .neg _, (_, ()), _, hw
  | _, _, .not _, (_, ()), _, hw | _, _, .bswap _, (_, ()), _, hw
  | _, _, .clz _, (_, ()), _, hw | _, _, .cls _, (_, ()), _, hw
  | _, _, .rbit _, (_, ()), _, hw | _, _, .ctz _, (_, ()), _, hw
  | _, _, .popcnt _, (_, ()), _, hw | _, _, .zext _ _, (_, ()), _, hw
  | _, _, .sext _ _, (_, ()), _, hw | _, _, .trunc _ _, (_, ()), _, hw
  | _, _, .ofBool _, (_, ()), _, hw | _, _, .unpair _ _, (_, ()), _, hw
  | _, _, .bitcast _ _ _, (_, ()), _, hw | _, _, .shufd _ _, (_, ()), _, hw
  | _, _, .fneg _, (_, ()), _, hw | _, _, .fabs _, (_, ()), _, hw
  | _, _, .vmovemask _, (_, ()), _, hw | _, _, .splat _ _, (_, ()), _, hw
  | _, _, .extractLane _ _ _, (_, ()), _, hw
  | _, _, .uitofp _ _, (_, ()), _, hw | _, _, .sitofp _ _, (_, ()), _, hw => by
    dsimp only [OpCode.eval?]; exact ⟨_, rfl, hw⟩
  | _, _, .fcvt f g, (a, ()), _, hw => by
    dsimp only [OpCode.eval?]; exact ⟨_, rfl, evalConvertFloat_sound f g a hw⟩
  | _, _, .vfcvt s d, (a, ()), _, hw => by
    dsimp only [OpCode.eval?]; exact ⟨_, rfl, evalConvertFloatTree_core s d a hw⟩
  | _, _, .add _, (_, _, ()), _, hw | _, _, .sub _, (_, _, ()), _, hw
  | _, _, .mul _, (_, _, ()), _, hw | _, _, .and _, (_, _, ()), _, hw
  | _, _, .or _, (_, _, ()), _, hw | _, _, .xor _, (_, _, ()), _, hw
  | _, _, .shl _, (_, _, ()), _, hw | _, _, .lshr _, (_, _, ()), _, hw
  | _, _, .ashr _, (_, _, ()), _, hw | _, _, .rotl _, (_, _, ()), _, hw
  | _, _, .rotr _, (_, _, ()), _, hw | _, _, .umulw _, (_, _, ()), _, hw
  | _, _, .smulw _, (_, _, ()), _, hw | _, _, .udiv0 _, (_, _, ()), _, hw
  | _, _, .sdiv0 _, (_, _, ()), _, hw | _, _, .urem0 _, (_, _, ()), _, hw
  | _, _, .srem0 _, (_, _, ()), _, hw | _, _, .mkpair _ _, (_, _, ()), _, hw
  | _, _, .shufb _, (_, _, ()), _, hw | _, _, .alignr _ _, (_, _, ()), _, hw
  | _, _, .blendw _ _, (_, _, ()), _, hw
  | _, _, .pcmpMask _ _, (_, _, ()), _, hw | _, _, .insertLane _ _ _, (_, _, ()), _, hw
  | _, _, .perm128 _ _, (_, _, ()), _, hw | _, _, .permd _ _, (_, _, ()), _, hw
  | _, _, .sha256msg1, (_, _, ()), _, hw | _, _, .sha256msg2, (_, _, ()), _, hw => by
    dsimp only [OpCode.eval?]; exact ⟨_, rfl, hw⟩
  | _, _, .ternlog _ _, (_, _, _, ()), _, hw | _, _, .fshl _, (_, _, _, ()), _, hw
  | _, _, .fshr _, (_, _, _, ()), _, hw | _, _, .select _, (_, _, _, ()), _, hw
  | _, _, .addc _, (_, _, _, ()), _, hw | _, _, .subb _, (_, _, _, ()), _, hw
  | _, _, .sha256rnds2, (_, _, _, ()), _, hw
  | _, _, .prefetch _, (_, ()), _, hw => by
    dsimp only [OpCode.eval?]; exact ⟨_, rfl, hw⟩
  | _, _, .udiv _, (_, _, ()), _, hw | _, _, .urem _, (_, _, ()), _, hw => by
    dsimp only [OpCode.wp] at hw; dsimp only [OpCode.eval?]
    obtain ⟨h1, hp⟩ := hw; simp only [ne_eq, h1, not_false_eq_true, ↓reduceIte]; exact ⟨_, rfl, hp⟩
  | _, _, .sdiv _, (_, _, ()), _, hw | _, _, .srem _, (_, _, ()), _, hw => by
    dsimp only [OpCode.wp] at hw; dsimp only [OpCode.eval?]
    obtain ⟨h1, hp⟩ := hw; simp only [h1, ↓reduceIte]; exact ⟨_, rfl, hp⟩
  | _, _, .cmp _ _ _ h', (_, _, ()), _, hw => by
    subst h'; dsimp only [OpCode.eval?]; simp only [cast_eq]; exact ⟨_, rfl, hw⟩
  | _, _, .blend _ _ h', (_, _, _, ()), _, hw => by
    subst h'; dsimp only [OpCode.eval?]; exact ⟨_, rfl, hw⟩
  | _, _, .fcmp _ _ _ h', (_, _, ()), _, hw => by
    subst h'; dsimp only [OpCode.eval?]; simp only [cast_eq]; exact ⟨_, rfl, hw⟩
  | _, _, .fadd t, (a, b, ()), post, hw => by
    rcases Option.isSome_iff_exists.1 (evalFloat2_isSome Float.Model.UnpackedFloat.add t a b) with
      ⟨r, hr⟩
    have heq : OpCode.eval? (.fadd t) (a, b, ()) = some (r, ()) := by
      dsimp only [OpCode.eval?]; simp [hr]
    exact ⟨(r, ()), heq, OpCode.eval?_sound (.fadd t) (a, b, ()) post heq hw⟩
  | _, _, .fsub t, (a, b, ()), post, hw => by
    rcases Option.isSome_iff_exists.1 (evalFloat2_isSome Float.Model.UnpackedFloat.sub t a b) with
      ⟨r, hr⟩
    have heq : OpCode.eval? (.fsub t) (a, b, ()) = some (r, ()) := by
      dsimp only [OpCode.eval?]; simp [hr]
    exact ⟨(r, ()), heq, OpCode.eval?_sound (.fsub t) (a, b, ()) post heq hw⟩
  | _, _, .fmul t, (a, b, ()), post, hw => by
    rcases Option.isSome_iff_exists.1 (evalFloat2_isSome Float.Model.UnpackedFloat.mul t a b) with
      ⟨r, hr⟩
    have heq : OpCode.eval? (.fmul t) (a, b, ()) = some (r, ()) := by
      dsimp only [OpCode.eval?]; simp [hr]
    exact ⟨(r, ()), heq, OpCode.eval?_sound (.fmul t) (a, b, ()) post heq hw⟩
  | _, _, .fdiv t, (a, b, ()), post, hw => by
    rcases Option.isSome_iff_exists.1 (evalFloat2_isSome Float.Model.UnpackedFloat.div t a b) with
      ⟨r, hr⟩
    have heq : OpCode.eval? (.fdiv t) (a, b, ()) = some (r, ()) := by
      dsimp only [OpCode.eval?]; simp [hr]
    exact ⟨(r, ()), heq, OpCode.eval?_sound (.fdiv t) (a, b, ()) post heq hw⟩
  | _, _, .ffma t, (a, b, d, ()), post, hw => by
    rcases Option.isSome_iff_exists.1
      (evalFloat3_isSome Float.Model.UnpackedFloat.fma t a b d) with ⟨r, hr⟩
    have heq : OpCode.eval? (.ffma t) (a, b, d, ()) = some (r, ()) := by
      dsimp only [OpCode.eval?]; simp [hr]
    exact ⟨(r, ()), heq, OpCode.eval?_sound (.ffma t) (a, b, d, ()) post heq hw⟩
  | _, _, .fsqrt t, (a, ()), post, hw => by
    rcases Option.isSome_iff_exists.1 (evalFloat1_isSome Float.Model.UnpackedFloat.sqrt t a) with
      ⟨r, hr⟩
    have heq : OpCode.eval? (.fsqrt t) (a, ()) = some (r, ()) := by
      dsimp only [OpCode.eval?]; simp [hr]
    exact ⟨(r, ()), heq, OpCode.eval?_sound (.fsqrt t) (a, ()) post heq hw⟩
  | _, _, .fptoui f n, (a, ()), post, hw =>
    ⟨_, rfl, OpCode.eval?_sound (.fptoui f n) (a, ()) post rfl hw⟩
  | _, _, .fptosi f n, (a, ()), post, hw =>
    ⟨_, rfl, OpCode.eval?_sound (.fptosi f n) (a, ()) post rfl hw⟩

/-! ## Label Environment Relations and Group Invariant -/

/-- Build fuel-indexed semantic continuations for a mutual group frame. -/
def mkJs (M : Module) (fuel : Nat) {rs : List Ty} (Q : Post rs) (X : XPost)
    {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t)) :
    Tup Cont sig :=
  match sig, bodies with
  | [], .nil => ()
  | _ :: _, .cons b bs =>
      (fun xs m' => ∀ f ≤ fuel, InterpOk Q X (interpFlat M f frame_ls (pushTup xs vs) b m'),
       mkJs M fuel Q X bs frame_ls vs)

/-- Relation between group frame entries and semantic continuations. -/
inductive FrameEntriesRel (M : Module) (fuel : Nat) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ls_tgt : List (GroupFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    List ((ts : List Ty) × TFlat rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : FrameEntriesRel M fuel Q X ls_tgt vs_saved [] []
  | cons {ts : List Ty} (b : TFlat rs) (J : Cont ts)
      {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)} :
      (∀ f ≤ fuel, ∀ xs m', J xs m' →
        InterpOk Q X (interpFlat M f ls_tgt (pushTup xs vs_saved) b m')) →
      FrameEntriesRel M fuel Q X ls_tgt vs_saved entries seg →
      FrameEntriesRel M fuel Q X ls_tgt vs_saved (⟨ts, b⟩ :: entries) (⟨ts, J⟩ :: seg)

theorem frameEntriesRel_mono {M : Module} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : FrameEntriesRel M fuel' Q X ls_tgt vs_saved entries seg) :
    FrameEntriesRel M fuel Q X ls_tgt vs_saved entries seg := by
  induction h with
  | nil => exact .nil
  | cons b J hJ hrest ih =>
    exact .cons b J (fun f hf => hJ f (Nat.le_trans hf hle)) ih

theorem frameEntriesRel_append {M : Module} {fuel : Nat} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {e1 e2 : List ((ts : List Ty) × TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : FrameEntriesRel M fuel Q X ls_tgt vs_saved e1 s1)
    (h2 : FrameEntriesRel M fuel Q X ls_tgt vs_saved e2 s2) :
    FrameEntriesRel M fuel Q X ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 generalizing e2 s2 with
  | nil => exact h2
  | cons b J hJ hrest ih =>
    simp only [List.cons_append]
    exact .cons b J hJ (ih h2)

theorem frameEntriesRel_ofTBlocks (M : Module) (fuel : Nat) {rs : List Ty} (Q : Post rs) (X : XPost)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    FrameEntriesRel M fuel Q X frame_ls vs
      (pushTBlocks bodies []) (pushTup (mkJs M fuel Q X bodies frame_ls vs) [])
  | [], .nil => .nil
  | ts :: sig, .cons b bs => by
    change FrameEntriesRel M fuel Q X frame_ls vs
      (pushTBlocks bs [⟨ts, b⟩]) (pushTup (mkJs M fuel Q X bs frame_ls vs) [⟨ts, _⟩])
    rw [pushTBlocks_append bs [⟨ts, b⟩], pushTup_append (mkJs M fuel Q X bs frame_ls vs) [⟨ts, _⟩]]
    exact frameEntriesRel_append
      (frameEntriesRel_ofTBlocks M fuel Q X frame_ls vs bs)
      (.cons b _ (fun f hf xs m' hj => hj f hf) .nil)

theorem frameEntriesRel_length {M : Module} {fuel : Nat} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : FrameEntriesRel M fuel Q X ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

theorem listGet?_append_left {α : Type} : ∀ (l1 l2 : List α) (idx : Nat),
    idx < l1.length → listGet? (l1 ++ l2) idx = listGet? l1 idx
  | [], _, idx, h => (Nat.not_lt_zero idx h).elim
  | a :: as, l2, 0, _ => rfl
  | a :: as, l2, idx + 1, h => by
    dsimp only [listGet?, List.cons_append]
    exact listGet?_append_left as l2 idx (Nat.lt_of_succ_lt_succ h)

theorem listGet?_append_right {α : Type} : ∀ (l1 l2 : List α) (idx : Nat),
    l1.length ≤ idx → listGet? (l1 ++ l2) idx = listGet? l2 (idx - l1.length)
  | [], l2, idx, _ => rfl
  | a :: as, l2, 0, h => (Nat.not_succ_le_zero as.length h).elim
  | a :: as, l2, idx + 1, h => by
    dsimp only [listGet?, List.cons_append]
    have hle : as.length ≤ idx := Nat.le_of_succ_le_succ h
    rw [listGet?_append_right as l2 idx hle]
    congr 1
    exact (Nat.succ_sub_succ idx as.length).symm

theorem frameEntriesRel_listGet? {M : Module} {fuel : Nat} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (hrel : FrameEntriesRel M fuel Q X ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ =>
          ∃ h : ts = ts', ∀ f ≤ fuel, ∀ xs m', (h ▸ J) xs m' →
            InterpOk Q X (interpFlat M f ls_tgt (pushTup xs vs_saved) b m')
      | none, none => True
      | _, _ => False
  | 0 => by
    cases hrel with
    | nil => trivial
    | cons b J hJ _ => exact ⟨rfl, hJ⟩
  | idx + 1 => by
    cases hrel with
    | nil => trivial
    | cons _ _ _ hrest => exact frameEntriesRel_listGet? hrest idx

/-- Relation between list of dynamic group frames and static semantic continuation environment. -/
inductive FramesRel (M : Module) (fuel : Nat) {rs : List Ty} (Q : Post rs) (X : XPost) :
    List (GroupFrame rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : FramesRel M fuel Q X [] []
  | cons (frame : GroupFrame rs) (rest : List (GroupFrame rs))
      (seg : List ((ts : List Ty) × Cont ts)) (ls_d' : List ((ts : List Ty) × Cont ts)) :
      FrameEntriesRel M fuel Q X (frame :: rest) frame.vs frame.entries seg →
      FramesRel M fuel Q X rest ls_d' →
      FramesRel M fuel Q X (frame :: rest) (seg ++ ls_d')

theorem framesRel_mono {M : Module} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : FramesRel M fuel' Q X ls_i ls_d) :
    FramesRel M fuel Q X ls_i ls_d := by
  induction h with
  | nil => exact .nil
  | cons frame rest seg ls_d' hEntries hRest ih =>
    exact .cons frame rest seg ls_d' (frameEntriesRel_mono hle hEntries) ih

theorem framesRel_lookup {M : Module} {fuel : Nat} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (hrel : FramesRel M fuel Q X ls_i ls_d) :
    ∀ (ts : List Ty) (j : Nat) (j' : Cont ts),
    lookupL ls_d ts j = some j' →
    ∃ b vs_tgt ls_tgt,
      lookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ ∧
      (∀ f ≤ fuel, ∀ xs m', j' xs m' →
        InterpOk Q X (interpFlat M f ls_tgt (pushTup xs vs_tgt) b m')) := by
  induction hrel with
  | nil =>
    intro ts j j' hj
    dsimp only [lookupL, listGet?] at hj
    contradiction
  | cons frame rest seg ls_d' hEntries hRest ih =>
    intro ts j j' hj
    have hlen : frame.entries.length = seg.length := frameEntriesRel_length hEntries
    dsimp only [lookupLabel]
    by_cases hj_lt : j < frame.entries.length
    · simp only [hj_lt, ↓reduceIte]
      have hj_lt_seg : j < seg.length := hlen ▸ hj_lt
      dsimp only [lookupL] at hj
      rw [listGet?_append_left seg ls_d' j hj_lt_seg] at hj
      have hget := frameEntriesRel_listGet? hEntries j
      cases hg1 : listGet? frame.entries j with
      | none =>
        cases hg2 : listGet? seg j with
        | none => rw [hg2] at hj; contradiction
        | some entry => rw [hg1, hg2] at hget; contradiction
      | some entry =>
        cases hg2 : listGet? seg j with
        | none => rw [hg1, hg2] at hget; contradiction
        | some entry' =>
          rcases entry with ⟨ts_e, b⟩
          rcases entry' with ⟨ts_s, J⟩
          rw [hg1, hg2] at hget
          rcases hget with ⟨rfl, hJ⟩
          rw [hg2] at hj
          dsimp only [lookupL, castListTy] at hj
          revert hj
          cases h_dec : listTyDecEq ts_e ts with
          | isTrue heq =>
            intro hj
            cases hj
            cases heq
            exact ⟨b, frame.vs, frame :: rest, rfl, hJ⟩
          | isFalse _ =>
            intro hj
            contradiction
    · simp only [hj_lt, ↓reduceIte]
      have hle_seg : seg.length ≤ j := by
        rw [← hlen]
        exact Nat.le_of_not_lt hj_lt
      dsimp only [lookupL] at hj
      rw [listGet?_append_right seg ls_d' j hle_seg] at hj
      rw [hlen]
      exact ih ts (j - seg.length) j' hj

theorem closed_of_mkJs (M : Module) (fuel : Nat) {rs : List Ty} (Γ : Env) (Q : Post rs) (X : XPost)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (ls_d' : List ((ts : List Ty) × Cont ts)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (hIH : ∀ {ts : List Ty} (b : TFlat rs) (xs : Tup Val ts) (m' : Mem 64),
      wp Γ Q X (denote Val Cont b (pushTup xs vs) ls_d') m' →
      ∀ f ≤ fuel, InterpOk Q X (interpFlat M f frame_ls (pushTup xs vs) b m')) →
    Closed Γ Q X
      (denoteB Val Cont bodies vs ls_d')
      (mkJs M fuel Q X bodies frame_ls vs)
  | [], .nil, _ => trivial
  | _ :: _, .cons b bs, hIH => by
    dsimp only [denoteB, Closed, mkJs]
    constructor
    · intro xs m' hwp f hf
      exact hIH b xs m' hwp f hf
    · exact closed_of_mkJs M fuel Γ Q X frame_ls vs ls_d' bs
        (fun b' xs m' hwp f hf => hIH b' xs m' hwp f hf)

/-- An environment `Γ` is sound with respect to module `M` if every function contract in `Γ` is
implemented by a function in `M` whose reified body satisfies `wp`. -/
@[expose] def ModuleEnvSound (Γ : Env) (M : Module) : Prop :=
  ∀ (f : Sym) (as bs : List Ty) (xs : Tup Val as) (m : Mem 64) (P : Post bs) (E : XPost),
    Γ f as bs xs m P E →
    ∃ fnBody, lookupFn M f as bs = some fnBody ∧
      wp Γ P E (denote Val Cont (reifyFunc fnBody) (pushTup xs []) []) m

/-! ## Strong Induction and Main Soundness Theorems -/

theorem nat_strong_induction {P : Nat → Prop} (h : ∀ n, (∀ m < n, P m) → P n) (n : Nat) : P n := by
  have : ∀ m ≤ n, P m := by
    induction n with
    | zero =>
      intro m hm
      have hm0 : m = 0 := Nat.le_zero.mp hm
      subst hm0
      exact h 0 (fun k hk => (Nat.not_lt_zero k hk).elim)
    | succ n ih =>
      intro m hm
      cases Nat.lt_or_eq_of_le hm with
      | inl hlt => exact ih m (Nat.le_of_lt_succ hlt)
      | inr heq =>
        subst heq
        exact h (n + 1) (fun k hk => ih k (Nat.le_of_lt_succ hk))
  exact this n (Nat.le_refl n)

private def doneSigOf : Option ((ts : List Ty) × Cont ts) → Option (List Ty)
  | none => none
  | some ⟨ts, _⟩ => some ts

private def doneBaseOf : Option ((ts : List Ty) × Cont ts) → List ((ts : List Ty) × Cont ts)
  | none => []
  | some ⟨ts, d⟩ => [⟨ts, d⟩]

private def mkJsAt (M : Module) (sp : Nat) (fuel : Nat) {rs : List Ty} (Q : Post rs) (X : XPost)
    (doneOpt : Option ((ts : List Ty) × Cont ts))
    {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t)) :
    Tup Cont sig :=
  match sig, bodies with
  | [], .nil => ()
  | _ :: _, .cons b bs =>
      (fun xs m' => ∀ f ≤ fuel,
        CoreOk Q X doneOpt (interpCore M sp f (doneSigOf doneOpt) frame_ls (pushTup xs vs) b m'),
       mkJsAt M sp fuel Q X doneOpt bs frame_ls vs)

private inductive FrameEntriesRelAt (M : Module) (sp : Nat) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (X : XPost) (doneOpt : Option ((ts : List Ty) × Cont ts))
    (ls_tgt : List (GroupFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    List ((ts : List Ty) × TFlat rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : FrameEntriesRelAt M sp fuel Q X doneOpt ls_tgt vs_saved [] []
  | cons {ts : List Ty} (b : TFlat rs) (J : Cont ts)
      {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)} :
      (∀ f ≤ fuel, ∀ xs m', J xs m' →
        CoreOk Q X doneOpt
          (interpCore M sp f (doneSigOf doneOpt) ls_tgt (pushTup xs vs_saved) b m')) →
      FrameEntriesRelAt M sp fuel Q X doneOpt ls_tgt vs_saved entries seg →
      FrameEntriesRelAt M sp fuel Q X doneOpt ls_tgt vs_saved (⟨ts, b⟩ :: entries) (⟨ts, J⟩ :: seg)

private theorem frameEntriesRelAt_mono {M : Module} {sp : Nat} {fuel fuel' : Nat}
    (hle : fuel ≤ fuel') {rs : List Ty} {Q : Post rs} {X : XPost}
    {doneOpt : Option ((ts : List Ty) × Cont ts)}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : FrameEntriesRelAt M sp fuel' Q X doneOpt ls_tgt vs_saved entries seg) :
    FrameEntriesRelAt M sp fuel Q X doneOpt ls_tgt vs_saved entries seg := by
  induction h with
  | nil => exact .nil
  | cons b J hJ _ ih => exact .cons b J (fun f hf => hJ f (Nat.le_trans hf hle)) ih

private theorem frameEntriesRelAt_append {M : Module} {sp : Nat} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {doneOpt : Option ((ts : List Ty) × Cont ts)}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {e1 e2 : List ((ts : List Ty) × TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : FrameEntriesRelAt M sp fuel Q X doneOpt ls_tgt vs_saved e1 s1)
    (h2 : FrameEntriesRelAt M sp fuel Q X doneOpt ls_tgt vs_saved e2 s2) :
    FrameEntriesRelAt M sp fuel Q X doneOpt ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 generalizing e2 s2 with
  | nil => exact h2
  | cons b J hJ _ ih => simp only [List.cons_append]; exact .cons b J hJ (ih h2)

private theorem frameEntriesRelAt_ofTBlocks (M : Module) (sp : Nat) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (X : XPost) (doneOpt : Option ((ts : List Ty) × Cont ts))
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    FrameEntriesRelAt M sp fuel Q X doneOpt frame_ls vs
      (pushTBlocks bodies []) (pushTup (mkJsAt M sp fuel Q X doneOpt bodies frame_ls vs) [])
  | [], .nil => .nil
  | ts :: _, .cons b bs => by
    change FrameEntriesRelAt M sp fuel Q X doneOpt frame_ls vs
      (pushTBlocks bs [⟨ts, b⟩]) (pushTup (mkJsAt M sp fuel Q X doneOpt bs frame_ls vs) [⟨ts, _⟩])
    rw [pushTBlocks_append bs [⟨ts, b⟩],
      pushTup_append (mkJsAt M sp fuel Q X doneOpt bs frame_ls vs) [⟨ts, _⟩]]
    exact frameEntriesRelAt_append
      (frameEntriesRelAt_ofTBlocks M sp fuel Q X doneOpt frame_ls vs bs)
      (.cons b _ (fun f hf xs m' hj => hj f hf) .nil)

private theorem frameEntriesRelAt_length {M : Module} {sp : Nat} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {doneOpt : Option ((ts : List Ty) × Cont ts)}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : FrameEntriesRelAt M sp fuel Q X doneOpt ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

private theorem frameEntriesRelAt_listGet? {M : Module} {sp : Nat} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {doneOpt : Option ((ts : List Ty) × Cont ts)}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (hrel : FrameEntriesRelAt M sp fuel Q X doneOpt ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ =>
          ∃ h : ts = ts', ∀ f ≤ fuel, ∀ xs m', (h ▸ J) xs m' →
            CoreOk Q X doneOpt
              (interpCore M sp f (doneSigOf doneOpt) ls_tgt (pushTup xs vs_saved) b m')
      | none, none => True
      | _, _ => False
  | 0 => by
    cases hrel with
    | nil => trivial
    | cons b J hJ _ => exact ⟨rfl, hJ⟩
  | idx + 1 => by
    cases hrel with
    | nil => trivial
    | cons _ _ _ hrest => exact frameEntriesRelAt_listGet? hrest idx

private inductive FramesRelAt (M : Module) (sp : Nat) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (X : XPost) (doneOpt : Option ((ts : List Ty) × Cont ts)) :
    List (GroupFrame rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : FramesRelAt M sp fuel Q X doneOpt [] (doneBaseOf doneOpt)
  | cons (frame : GroupFrame rs) (rest : List (GroupFrame rs))
      (seg : List ((ts : List Ty) × Cont ts)) (ls_d' : List ((ts : List Ty) × Cont ts)) :
      FrameEntriesRelAt M sp fuel Q X doneOpt (frame :: rest) frame.vs frame.entries seg →
      FramesRelAt M sp fuel Q X doneOpt rest ls_d' →
      FramesRelAt M sp fuel Q X doneOpt (frame :: rest) (seg ++ ls_d')

private theorem framesRelAt_mono {M : Module} {sp : Nat} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {X : XPost} {doneOpt : Option ((ts : List Ty) × Cont ts)}
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : FramesRelAt M sp fuel' Q X doneOpt ls_i ls_d) :
    FramesRelAt M sp fuel Q X doneOpt ls_i ls_d := by
  induction h with
  | nil => exact .nil
  | cons frame rest seg ls_d' hEntries _ ih =>
    exact .cons frame rest seg ls_d' (frameEntriesRelAt_mono hle hEntries) ih

private theorem framesRelAt_lookup {M : Module} {sp : Nat} {fuel : Nat} {rs : List Ty}
    {Q : Post rs} {X : XPost} {doneOpt : Option ((ts : List Ty) × Cont ts)}
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (hrel : FramesRelAt M sp fuel Q X doneOpt ls_i ls_d) :
    ∀ (ts : List Ty) (j : Nat) (j' : Cont ts),
    lookupL ls_d ts j = some j' →
    (∃ b vs_tgt ls_tgt,
      lookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ ∧
      (∀ f ≤ fuel, ∀ xs m', j' xs m' →
        CoreOk Q X doneOpt
          (interpCore M sp f (doneSigOf doneOpt) ls_tgt (pushTup xs vs_tgt) b m'))) ∨
    (∃ d : Cont ts, doneOpt = some ⟨ts, d⟩ ∧ lookupLabel ls_i j = none ∧
      j = frameEntriesCount ls_i ∧ ∀ xs m', j' xs m' → d xs m') := by
  induction hrel with
  | nil =>
    intro ts j j' hj
    cases doneOpt with
    | none => dsimp only [doneBaseOf, lookupL, listGet?] at hj; contradiction
    | some p =>
      rcases p with ⟨ts_d, d⟩
      cases j with
      | zero =>
        dsimp only [doneBaseOf, lookupL, listGet?, castListTy] at hj
        revert hj
        cases h_dec : listTyDecEq ts_d ts with
        | isFalse _ => intro hj; contradiction
        | isTrue heq =>
          subst heq; intro hj; cases hj
          exact Or.inr ⟨d, rfl, rfl, rfl, fun _ _ h => h⟩
      | succ _ => dsimp only [doneBaseOf, lookupL, listGet?] at hj; contradiction
  | cons frame rest seg ls_d' hEntries _ ih =>
    intro ts j j' hj
    have hlen : frame.entries.length = seg.length := frameEntriesRelAt_length hEntries
    dsimp only [lookupLabel, frameEntriesCount]
    by_cases hj_lt : j < frame.entries.length
    · simp only [hj_lt, ↓reduceIte]
      have hj_lt_seg : j < seg.length := hlen ▸ hj_lt
      dsimp only [lookupL] at hj
      rw [listGet?_append_left seg ls_d' j hj_lt_seg] at hj
      have hget := frameEntriesRelAt_listGet? hEntries j
      cases hg1 : listGet? frame.entries j with
      | none =>
        cases hg2 : listGet? seg j with
        | none => rw [hg2] at hj; contradiction
        | some _ => rw [hg1, hg2] at hget; contradiction
      | some entry =>
        cases hg2 : listGet? seg j with
        | none => rw [hg1, hg2] at hget; contradiction
        | some entry' =>
          rcases entry with ⟨ts_e, b⟩; rcases entry' with ⟨ts_s, J⟩
          rw [hg1, hg2] at hget; rcases hget with ⟨rfl, hJ⟩
          rw [hg2] at hj; dsimp only [lookupL, castListTy] at hj; revert hj
          cases h_dec : listTyDecEq ts_e ts with
          | isTrue heq =>
            intro hj; cases hj; cases heq
            exact Or.inl ⟨b, frame.vs, frame :: rest, rfl, hJ⟩
          | isFalse _ => intro hj; contradiction
    · simp only [hj_lt, ↓reduceIte]
      have hle_seg : seg.length ≤ j := by rw [← hlen]; exact Nat.le_of_not_lt hj_lt
      dsimp only [lookupL] at hj
      rw [listGet?_append_right seg ls_d' j hle_seg] at hj
      rw [hlen]
      rcases ih ts (j - seg.length) j' hj with hL | hR
      · exact Or.inl hL
      · rcases hR with ⟨d, hd, hnone, hcnt, hjd⟩
        exact Or.inr ⟨d, hd, hnone, by omega, hjd⟩

private theorem closed_of_mkJsAt (M : Module) (sp : Nat) (fuel : Nat) {rs : List Ty} (Γ : Env)
    (Q : Post rs) (X : XPost) (doneOpt : Option ((ts : List Ty) × Cont ts))
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (ls_d' : List ((ts : List Ty) × Cont ts)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (hIH : ∀ {ts : List Ty} (b : TFlat rs) (xs : Tup Val ts) (m' : Mem 64),
      wp Γ Q X (denote Val Cont b (pushTup xs vs) ls_d') m' →
      ∀ f ≤ fuel,
        CoreOk Q X doneOpt (interpCore M sp f (doneSigOf doneOpt) frame_ls (pushTup xs vs) b m')) →
    Closed Γ Q X
      (denoteB Val Cont bodies vs ls_d')
      (mkJsAt M sp fuel Q X doneOpt bodies frame_ls vs)
  | [], .nil, _ => trivial
  | _ :: _, .cons b bs, hIH => by
    dsimp only [denoteB, Closed, mkJsAt]
    constructor
    · intro xs m' hwp f hf; exact hIH b xs m' hwp f hf
    · exact closed_of_mkJsAt M sp fuel Γ Q X doneOpt frame_ls vs ls_d' bs
        (fun b' xs m' hwp f hf => hIH b' xs m' hwp f hf)

private theorem memRangeFree_iff (m : Mem 64) (p : BitVec 64) :
    ∀ n : Nat, memRangeFree m p n = true ↔ ∀ i < n, p + BitVec.ofNat 64 i ∉ m
  | 0 => by simp [memRangeFree]
  | n + 1 => by
    have hnot (k : BitVec 64) : (!m.contains k) = true ↔ k ∉ m := by
      rw [Std.ExtHashMap.mem_iff_contains]
      cases m.contains k <;> decide
    simp only [memRangeFree, Bool.and_eq_true, hnot, memRangeFree_iff m p n]
    constructor
    · rintro ⟨hn, hlt⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hlt i h
      · exact hn
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

private theorem sep_of_memRangeFree {m : Mem 64} {p : BitVec 64} {size : Nat}
    (hfree : memRangeFree m p size = true) :
    (Std.ExtHashMap.sep (Eq m) (bytes p (List.replicate size (0 : UInt8))))
      (m.union ((List.replicate size (0 : UInt8)).At p)) := by
  have hnot := (memRangeFree_iff m p size).mp hfree
  refine sep_iff.mpr ⟨m, (List.replicate size (0 : UInt8)).At p, rfl, ?_, rfl, rfl⟩
  apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr
  intro a ha
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff, mem_At_iff,
    List.length_replicate] at ha
  obtain ⟨hm, i, hi, rfl⟩ := ha
  exact hnot i hi hm

private theorem getElem?_freeMemRange (m : Mem 64) (p a : BitVec 64) :
    ∀ n : Nat,
      (freeMemRange m p n)[a]? =
        if ∃ i < n, a = p + BitVec.ofNat 64 i then none else m[a]?
  | 0 => by simp [freeMemRange]
  | n + 1 => by
    dsimp only [freeMemRange]
    rw [Std.ExtHashMap.getElem?_erase]
    by_cases heq : a = p + BitVec.ofNat 64 n
    · subst heq
      have hpr : ∃ i < n + 1, p + BitVec.ofNat 64 n = p + BitVec.ofNat 64 i :=
        ⟨n, Nat.lt_succ_self n, rfl⟩
      simp only [beq_self_eq_true, ↓reduceIte, hpr]
    · have hne : (p + BitVec.ofNat 64 n == a) = false :=
        beq_eq_false_iff_ne.mpr (Ne.symm heq)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, getElem?_freeMemRange m p a n]
      have hiff : (∃ i < n + 1, a = p + BitVec.ofNat 64 i) ↔
          (∃ i < n, a = p + BitVec.ofNat 64 i) := by
        constructor
        · rintro ⟨i, hi, hia⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
          · exact ⟨i, h, hia⟩
          · exact absurd hia heq
        · rintro ⟨i, hi, hia⟩
          exact ⟨i, Nat.lt_succ_of_lt hi, hia⟩
      simp only [hiff]

private theorem freeMemRange_of_sep_region {P : Mem 64 → Prop} {p : BitVec 64}
    {size : Nat} {m_out : Mem 64}
    (h : (Std.ExtHashMap.sep P (region p size)) m_out) :
    P (freeMemRange m_out p size) := by
  obtain ⟨m₁, f, hu, hi, hp, bs, hlen, rfl⟩ := sep_iff.mp h
  suffices h_eq : freeMemRange m_out p size = m₁ by rwa [h_eq]
  apply Std.ExtHashMap.ext_getElem?
  intro a
  rw [getElem?_freeMemRange]
  have hdom : (∃ i < size, a = p + BitVec.ofNat 64 i) ↔ a ∈ bs.At p := by
    rw [mem_At_iff, hlen]
  by_cases ha : a ∈ bs.At p
  · simp only [hdom.mpr ha, ↓reduceIte]
    have hd := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hi a
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hd
    exact (Std.ExtHashMap.getElem?_eq_none (fun hm => hd ⟨hm, ha⟩)).symm
  · have hna : ¬ ∃ i < size, a = p + BitVec.ofNat 64 i := fun h' => ha (hdom.mp h')
    simp only [hna, ↓reduceIte, ← hu, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union_of_not_mem_right ha]

private theorem nextGuestSp_aligned {sp size align sp' : Nat} {p : BitVec 64}
    (hsp : nextGuestSp sp size = some (sp', p)) (hok : StackAllocOk size align) :
    aligned p align := by
  dsimp only [nextGuestSp] at hsp
  split at hsp
  · rename_i hle
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
    cases hsp
    have hlt : ((sp - size) / 16) * 16 < 2 ^ 64 := by omega
    dsimp only [aligned]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hok.2.1 (Nat.dvd_mul_left 16 _))
  · cases hsp

private theorem interpCore_sound (M : Module) (Γ : Env) (hEnv : ModuleEnvSound Γ M) :
    (fuel : Nat) → ∀ (sp : Nat) {rs : List Ty} (Q : Post rs) (X : XPost)
      (doneOpt : Option ((ts : List Ty) × Cont ts))
      (ls_i : List (GroupFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64),
      FramesRelAt M sp fuel Q X doneOpt ls_i ls_d →
      wp Γ Q X (denote Val Cont tf vs ls_d) m →
      CoreOk Q X doneOpt (interpCore M sp fuel (doneSigOf doneOpt) ls_i vs tf m) := by
  intro fuel_init
  induction fuel_init using nat_strong_induction with
  | h fuel_cur ih =>
    intro sp rs Q X doneOpt ls_i ls_d vs tf m hrel hwp
    cases fuel_cur with
    | zero => dsimp only [interpCore, CoreOk]
    | succ fuel =>
      have hlt_fuel : fuel < fuel + 1 := Nat.lt_succ_self fuel
      have hle_fuel : fuel ≤ fuel + 1 := Nat.le_succ fuel
      have hrel_fuel : FramesRelAt M sp fuel Q X doneOpt ls_i ls_d :=
        framesRelAt_mono hle_fuel hrel
      cases tf with
      | let_ op k =>
        dsimp only [denote] at hwp
        cases hargs : denoteArgs vs op.args with
        | none => rw [hargs] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hargs] at hwp; dsimp only [wp] at hwp
          have heval_args : evalArgs vs op.args = some (vals dargs) := evalArgs_of_denoteArgs hargs
          rcases OpCode.eval?_of_wp op.code (vals dargs) hwp with ⟨res, heval_op, hwp_k⟩
          have heval : evalOp vs op = some res := by
            dsimp only [evalOp]; rw [heval_args]; exact heval_op
          dsimp only [interpCore]; rw [heval]; dsimp only
          exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d (pushTup res vs) k m hrel_fuel hwp_k
      | roAddr _ _ =>
        exact False.elim hwp
      | fnAddr _ _ =>
        exact False.elim hwp
      | load t a k =>
        dsimp only [denote] at hwp
        cases ha : denoteArg vs a with
        | none => rw [ha] at hwp; exact False.elim hwp
        | some da =>
          rw [ha] at hwp; dsimp only [wp] at hwp
          rcases hwp with ⟨v, hload, hwp_k⟩
          have heval_a : evalArg vs a = some da.val := evalArg_of_denoteArg ha
          dsimp only [interpCore]; rw [heval_a]; dsimp only; rw [hload]; dsimp only
          exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d (⟨t, v⟩ :: vs) k m hrel_fuel hwp_k
      | store v a k =>
        dsimp only [denote] at hwp
        cases hv : denoteArg vs v with
        | none => rw [hv] at hwp; exact False.elim hwp
        | some dv =>
          cases ha : denoteArg vs a with
          | none => rw [hv, ha] at hwp; exact False.elim hwp
          | some da =>
            rw [hv, ha] at hwp; dsimp only [wp] at hwp
            rcases hwp with ⟨⟨i, hload_int⟩, hwp_k⟩
            have heval_v : evalArg vs v = some dv.val := evalArg_of_denoteArg hv
            have heval_a : evalArg vs a = some da.val := evalArg_of_denoteArg ha
            dsimp only [interpCore]; rw [heval_v, heval_a]; dsimp only; rw [hload_int]; dsimp only
            exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d vs k (storeMem m _ da.val dv.val)
              hrel_fuel hwp_k
      | call f bs args k =>
        dsimp only [denote] at hwp
        cases hargs : denoteArgs vs args with
        | none => rw [hargs] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hargs] at hwp; dsimp only [wp] at hwp
          rcases hwp with ⟨P, E, hΓ, hP, hE⟩
          have heval_args : evalArgs vs args = some (vals dargs) := evalArgs_of_denoteArgs hargs
          rcases hEnv f _ bs (vals dargs) m P E hΓ with ⟨calleeBody, hlook, hwp_callee⟩
          have hcall_sound := ih fuel hlt_fuel sp P E none [] [] (pushTup (vals dargs) [])
            (reifyFunc calleeBody) m .nil hwp_callee
          dsimp only [doneSigOf] at hcall_sound
          dsimp only [interpCore]; rw [heval_args, hlook]; dsimp only
          cases hres :
              interpCore M sp fuel none [] (pushTup (vals dargs) []) (reifyFunc calleeBody) m with
          | ok rets m' =>
            rw [hres] at hcall_sound; dsimp only [CoreOk] at hcall_sound
            exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d (pushTup rets vs) k m' hrel_fuel
              (hP rets m' hcall_sound)
          | done _ _ _ => rw [hres] at hcall_sound; exact False.elim hcall_sound
          | outOfFuel => simp only [CoreOk]
          | ub => rw [hres] at hcall_sound; exact False.elim hcall_sound
          | exit sym eargs m' =>
            rw [hres] at hcall_sound; dsimp only [CoreOk] at hcall_sound ⊢
            exact hE sym _ eargs m' hcall_sound
      | callTable tbl bs idx args k =>
        dsimp only [denote] at hwp
        cases hi : denoteArg vs idx with
        | none => rw [hi] at hwp; exact False.elim hwp
        | some di =>
          cases hargs : denoteArgs vs args with
          | none => rw [hi, hargs] at hwp; exact False.elim hwp
          | some dargs =>
            rw [hi, hargs] at hwp; dsimp only [wp] at hwp
            rcases hwp with ⟨f, htar, P, E, hΓ, hP, hE⟩
            have heval_i : evalArg vs idx = some di.val := evalArg_of_denoteArg hi
            have heval_args : evalArgs vs args = some (vals dargs) := evalArgs_of_denoteArgs hargs
            rcases hEnv f _ bs (vals dargs) m P E hΓ with ⟨calleeBody, hlook, hwp_callee⟩
            have hcall_sound := ih fuel hlt_fuel sp P E none [] [] (pushTup (vals dargs) [])
              (reifyFunc calleeBody) m .nil hwp_callee
            dsimp only [doneSigOf] at hcall_sound
            dsimp only [interpCore]; rw [heval_i, heval_args]; dsimp only
            rw [htar]; dsimp only; rw [hlook]; dsimp only
            cases hres : interpCore M sp fuel none [] (pushTup (vals dargs) [])
                (reifyFunc calleeBody) m with
            | ok rets m' =>
              rw [hres] at hcall_sound; dsimp only [CoreOk] at hcall_sound
              exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d (pushTup rets vs) k m' hrel_fuel
                (hP rets m' hcall_sound)
            | done _ _ _ => rw [hres] at hcall_sound; exact False.elim hcall_sound
            | outOfFuel => simp only [CoreOk]
            | ub => rw [hres] at hcall_sound; exact False.elim hcall_sound
            | exit sym eargs m' =>
              rw [hres] at hcall_sound; dsimp only [CoreOk] at hcall_sound ⊢
              exact hE sym _ eargs m' hcall_sound
      | callInd fn bs args k =>
        dsimp only [denote] at hwp
        cases hfn : denoteArg vs fn <;> cases hargs : denoteArgs vs args <;>
          simp only [hfn, hargs] at hwp <;> exact False.elim hwp
      | stackalloc size align ts body k =>
        dsimp only [denote, wp] at hwp
        rcases hwp with ⟨hok, hbody_wp⟩
        dsimp only [interpCore]
        have hchk : checkStackAllocOk size align = true := checkStackAllocOk_iff.mpr hok
        simp only [hchk, ↓reduceIte]
        cases hsp : nextGuestSp sp size with
        | none => simp only [CoreOk]
        | some pair =>
          rcases pair with ⟨sp', p⟩; dsimp only
          cases hfree : memRangeFree m p size with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, CoreOk]
          | true =>
            simp only [↓reduceIte]
            have hal := nextGuestSp_aligned hsp hok
            have hsep := sep_of_memRangeFree hfree
            let m_all := m.union ((List.replicate size (0 : UInt8)).At p)
            let done₀ : Cont ts := fun res m_out =>
              ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧
                wp Γ Q X (denote Val Cont k (pushTup res vs) ls_d) m'
            have hwp_body := hbody_wp p (List.replicate size (0 : UInt8)) hal
              (List.length_replicate ..) m_all hsep done₀ (fun _ _ hx => hx)
            have hsound_body := ih fuel hlt_fuel sp'
              (fun r m_out => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ Q r m')
              (fun g cs xs m_out => (Std.ExtHashMap.sep (X g cs xs) (region p size)) m_out)
              (some ⟨ts, done₀⟩) [] [⟨ts, done₀⟩] (⟨i64, p⟩ :: vs) body m_all .nil hwp_body
            dsimp only [doneSigOf] at hsound_body
            cases hres : interpCore M sp' fuel (some ts) [] (⟨i64, p⟩ :: vs) body m_all with
            | ok rets m_out =>
              rw [hres] at hsound_body; dsimp only [CoreOk] at hsound_body ⊢
              rcases hsound_body with ⟨m', hm', hqr⟩
              have hfree_eq : freeMemRange m_out p size = m' :=
                (freeMemRange_of_sep_region (P := Eq m') hm').symm
              rwa [hfree_eq]
            | done ts' vargs m_out =>
              rw [hres] at hsound_body; dsimp only [CoreOk] at hsound_body
              rcases hsound_body with ⟨hts', m', hm', hwk⟩
              cases hts'; dsimp only
              cases listTyDecEq ts ts with
              | isFalse hne => exact absurd rfl hne
              | isTrue heq =>
                cases heq
                have hfree_eq : freeMemRange m_out p size = m' :=
                  (freeMemRange_of_sep_region (P := Eq m') hm').symm
                rw [hfree_eq]
                exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d (pushTup vargs vs) k m'
                  hrel_fuel hwk
            | outOfFuel => simp only [CoreOk]
            | ub => rw [hres] at hsound_body; exact False.elim hsound_body
            | exit sym eargs m_out =>
              rw [hres] at hsound_body; dsimp only [CoreOk] at hsound_body ⊢
              exact freeMemRange_of_sep_region hsound_body
      | jnz c t e =>
        dsimp only [denote] at hwp
        cases hc : denoteArg vs c with
        | none => rw [hc] at hwp; exact False.elim hwp
        | some dc =>
          rw [hc] at hwp; dsimp only [wp] at hwp
          have heval_c : evalArg vs c = some dc.val := evalArg_of_denoteArg hc
          dsimp only [interpCore]; rw [heval_c]
          cases hval : dc.val with
          | true =>
            dsimp only
            exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d vs t m hrel_fuel (hwp.1 hval)
          | false =>
            dsimp only
            exact ih fuel hlt_fuel sp Q X doneOpt ls_i ls_d vs e m hrel_fuel (hwp.2 hval)
      | jump j args =>
        rename_i ts
        dsimp only [denote] at hwp
        cases hj : lookupL ls_d ts j with
        | none => rw [hj] at hwp; exact False.elim hwp
        | some j' =>
          cases hargs : denoteArgs vs args with
          | none => rw [hj, hargs] at hwp; exact False.elim hwp
          | some dargs =>
            rw [hj, hargs] at hwp; dsimp only [wp] at hwp
            have heval_args : evalArgs vs args = some (vals dargs) := evalArgs_of_denoteArgs hargs
            dsimp only [interpCore]; rw [heval_args]; dsimp only
            rcases framesRelAt_lookup hrel ts j j' hj with
              ⟨b, vs_tgt, ls_tgt, hlook, hcont⟩ | ⟨d, hd, hnone, hcnt, hjd⟩
            · rw [hlook]; dsimp only
              cases listTyDecEq ts ts with
              | isTrue heq => cases heq; dsimp only; exact hcont fuel hle_fuel (vals dargs) m hwp
              | isFalse hne => exact absurd rfl hne
            · rw [hnone, hd]; dsimp only [doneSigOf]
              simp only [hcnt, beq_self_eq_true, ↓reduceIte]
              cases listTyDecEq ts ts with
              | isFalse hne => exact absurd rfl hne
              | isTrue heq =>
                cases heq; dsimp only [CoreOk]
                exact ⟨rfl, hjd (vals dargs) m hwp⟩
      | ret vs' =>
        dsimp only [denote] at hwp
        cases hvs' : denoteArgs vs vs' with
        | none => rw [hvs'] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hvs'] at hwp; dsimp only [wp] at hwp
          have heval_vs' : evalArgs vs vs' = some (vals dargs) := evalArgs_of_denoteArgs hvs'
          dsimp only [interpCore]; rw [heval_vs']; dsimp only [CoreOk]; exact hwp
      | exit f args =>
        dsimp only [denote] at hwp
        cases hargs : denoteArgs vs args with
        | none => rw [hargs] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hargs] at hwp; dsimp only [wp] at hwp
          have heval_args : evalArgs vs args = some (vals dargs) := evalArgs_of_denoteArgs hargs
          dsimp only [interpCore]; rw [heval_args]; dsimp only [CoreOk]; exact hwp
      | hlt => exact False.elim hwp
      | group bodies k =>
        dsimp only [denote, wp] at hwp
        let frame := GroupFrame.ofTBlocks bodies vs
        let Js := mkJsAt M sp fuel Q X doneOpt bodies (frame :: ls_i) vs
        have hrel_frame : FrameEntriesRelAt M sp fuel Q X doneOpt (frame :: ls_i) vs
            (pushTBlocks bodies []) (pushTup Js []) :=
          frameEntriesRelAt_ofTBlocks M sp fuel Q X doneOpt (frame :: ls_i) vs bodies
        have hrel' : FramesRelAt M sp fuel Q X doneOpt (frame :: ls_i) (pushTup Js ls_d) := by
          rw [pushTup_append Js ls_d]
          exact .cons frame ls_i (pushTup Js []) ls_d hrel_frame hrel_fuel
        have hclosed : Closed Γ Q X (denoteB Val Cont bodies vs (pushTup Js ls_d)) Js := by
          apply closed_of_mkJsAt M sp fuel Γ Q X doneOpt (frame :: ls_i) vs (pushTup Js ls_d) bodies
          intro ts b' xs' m' hwp_b f hf
          have hrel_f : FramesRelAt M sp f Q X doneOpt (frame :: ls_i) (pushTup Js ls_d) :=
            framesRelAt_mono hf hrel'
          have hlt_f : f < fuel + 1 := Nat.lt_succ_of_le (Nat.le_trans hf (Nat.le_refl fuel))
          exact ih f hlt_f sp Q X doneOpt (frame :: ls_i) (pushTup Js ls_d) (pushTup xs' vs) b' m'
            hrel_f hwp_b
        have hwp_k := hwp Js hclosed
        dsimp only [interpCore]
        exact ih fuel hlt_fuel sp Q X doneOpt (frame :: ls_i) (pushTup Js ls_d) vs k m hrel' hwp_k

/-- Flat term soundness: evaluating a `TFlat` with sufficient fuel produces a result satisfying
`InterpOk`. -/
theorem interpFlat_sound (M : Module) (Γ : Env) (hEnv : ModuleEnvSound Γ M) :
    (fuel : Nat) → ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (ls_i : List (GroupFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64),
      FramesRel M fuel Q X ls_i ls_d →
      wp Γ Q X (denote Val Cont tf vs ls_d) m →
      InterpOk Q X (interpFlat M fuel ls_i vs tf m) := by
  intro fuel
  induction fuel using nat_strong_induction with
  | h fuel ih =>
    intro rs Q X ls_i ls_d vs tf m hrel hwp
    cases fuel with
    | zero =>
      dsimp only [interpFlat, InterpOk]
    | succ fuel =>
      have hle_fuel : fuel ≤ fuel + 1 := Nat.le_succ fuel
      have hrel_fuel : FramesRel M fuel Q X ls_i ls_d := framesRel_mono hle_fuel hrel
      have hlt_fuel : fuel < fuel + 1 := Nat.lt_succ_self fuel
      cases tf with
      | let_ op k =>
        dsimp only [denote] at hwp
        cases hargs : denoteArgs vs op.args with
        | none => rw [hargs] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hargs] at hwp
          dsimp only [wp] at hwp
          have heval_args : evalArgs vs op.args = some (vals dargs) := evalArgs_of_denoteArgs hargs
          rcases OpCode.eval?_of_wp op.code (vals dargs) hwp with ⟨r, heval_op, hwp_k⟩
          have heval : evalOp vs op = some r := by
            dsimp only [evalOp]
            rw [heval_args]
            exact heval_op
          dsimp only [interpFlat]
          rw [heval]
          dsimp only
          exact ih fuel hlt_fuel Q X ls_i ls_d (pushTup r vs) k m hrel_fuel hwp_k
      | roAddr _ _ =>
        exact False.elim hwp
      | fnAddr _ _ =>
        exact False.elim hwp
      | load t a k =>
        dsimp only [denote] at hwp
        cases ha : denoteArg vs a with
        | none => rw [ha] at hwp; exact False.elim hwp
        | some da =>
          rw [ha] at hwp
          dsimp only [wp] at hwp
          rcases hwp with ⟨v, hload, hwp_k⟩
          have heval_a : evalArg vs a = some da.val := evalArg_of_denoteArg ha
          dsimp only [interpFlat]
          rw [heval_a]
          dsimp only
          rw [hload]
          dsimp only
          exact ih fuel hlt_fuel Q X ls_i ls_d (⟨t, v⟩ :: vs) k m hrel_fuel hwp_k
      | store v a k =>
        dsimp only [denote] at hwp
        cases hv : denoteArg vs v with
        | none => rw [hv] at hwp; exact False.elim hwp
        | some dv =>
          cases ha : denoteArg vs a with
          | none => rw [hv, ha] at hwp; exact False.elim hwp
          | some da =>
            rw [hv, ha] at hwp
            dsimp only [wp] at hwp
            rcases hwp with ⟨⟨i, hload_int⟩, hwp_k⟩
            have heval_v : evalArg vs v = some dv.val := evalArg_of_denoteArg hv
            have heval_a : evalArg vs a = some da.val := evalArg_of_denoteArg ha
            dsimp only [interpFlat]
            rw [heval_v, heval_a]
            dsimp only
            rw [hload_int]
            dsimp only
            exact ih fuel hlt_fuel Q X ls_i ls_d vs k (storeMem m _ da.val dv.val) hrel_fuel hwp_k
      | call f bs args k =>
        dsimp only [denote] at hwp
        cases hargs : denoteArgs vs args with
        | none => rw [hargs] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hargs] at hwp
          dsimp only [wp] at hwp
          rcases hwp with ⟨P, E, hΓ, hP, hE⟩
          have heval_args : evalArgs vs args = some (vals dargs) := evalArgs_of_denoteArgs hargs
          rcases hEnv f _ bs (vals dargs) m P E hΓ with ⟨calleeBody, hlook, hwp_callee⟩
          have hcall_sound :=
            ih fuel hlt_fuel P E [] [] (pushTup (vals dargs) [])
              (reifyFunc calleeBody) m .nil hwp_callee
          dsimp only [interpFlat]
          rw [heval_args, hlook]
          dsimp only
          cases hres : interpFlat M fuel [] (pushTup (vals dargs) []) (reifyFunc calleeBody) m with
          | ok rets m' =>
            rw [hres] at hcall_sound
            dsimp only [InterpOk] at hcall_sound
            have hwp_k := hP rets m' hcall_sound
            dsimp only
            exact ih fuel hlt_fuel Q X ls_i ls_d (pushTup rets vs) k m' hrel_fuel hwp_k
          | outOfFuel =>
            dsimp only [InterpOk]
          | ub =>
            rw [hres] at hcall_sound
            exact False.elim hcall_sound
          | exit sym eargs m' =>
            rw [hres] at hcall_sound
            dsimp only [InterpOk] at hcall_sound
            dsimp only [InterpOk]
            exact hE sym _ eargs m' hcall_sound
      | callTable tbl bs idx args k =>
        dsimp only [denote] at hwp
        cases hidx : denoteArg vs idx with
        | none => rw [hidx] at hwp; exact False.elim hwp
        | some didx =>
          cases hargs : denoteArgs vs args with
          | none => rw [hidx, hargs] at hwp; exact False.elim hwp
          | some dargs =>
            rw [hidx, hargs] at hwp
            dsimp only [wp] at hwp
            rcases hwp with ⟨f, hf, P, E, hΓ, hP, hE⟩
            have heval_idx : evalArg vs idx = some didx.val := evalArg_of_denoteArg hidx
            have heval_args : evalArgs vs args = some (vals dargs) := evalArgs_of_denoteArgs hargs
            rcases hEnv f _ bs (vals dargs) m P E hΓ with ⟨calleeBody, hlook, hwp_callee⟩
            have hcall_sound :=
              ih fuel hlt_fuel P E [] [] (pushTup (vals dargs) [])
                (reifyFunc calleeBody) m .nil hwp_callee
            dsimp only [interpFlat]
            rw [heval_idx, heval_args]
            dsimp only
            rw [hf]
            dsimp only
            rw [hlook]
            dsimp only
            cases hres :
                interpFlat M fuel [] (pushTup (vals dargs) []) (reifyFunc calleeBody) m with
            | ok rets m' =>
              rw [hres] at hcall_sound
              dsimp only [InterpOk] at hcall_sound
              have hwp_k := hP rets m' hcall_sound
              dsimp only
              exact ih fuel hlt_fuel Q X ls_i ls_d (pushTup rets vs) k m' hrel_fuel hwp_k
            | outOfFuel =>
              dsimp only [InterpOk]
            | ub =>
              rw [hres] at hcall_sound
              exact False.elim hcall_sound
            | exit sym eargs m' =>
              rw [hres] at hcall_sound
              dsimp only [InterpOk] at hcall_sound
              dsimp only [InterpOk]
              exact hE sym _ eargs m' hcall_sound
      | callInd fn bs args k =>
        dsimp only [denote] at hwp
        cases hfn : denoteArg vs fn <;> cases hargs : denoteArgs vs args <;>
          simp only [hfn, hargs] at hwp <;> exact False.elim hwp
      | stackalloc _ _ _ _ _ =>
        dsimp only [interpFlat, InterpOk]
      | jnz c t e =>
        dsimp only [denote] at hwp
        cases hc : denoteArg vs c with
        | none => rw [hc] at hwp; exact False.elim hwp
        | some dc =>
          rw [hc] at hwp
          dsimp only [wp] at hwp
          have heval_c : evalArg vs c = some dc.val := evalArg_of_denoteArg hc
          dsimp only [interpFlat]
          rw [heval_c]
          cases hval : dc.val with
          | true =>
            dsimp only
            exact ih fuel hlt_fuel Q X ls_i ls_d vs t m hrel_fuel (hwp.1 hval)
          | false =>
            dsimp only
            exact ih fuel hlt_fuel Q X ls_i ls_d vs e m hrel_fuel (hwp.2 hval)
      | jump j args =>
        dsimp only [denote] at hwp
        cases hj : lookupL ls_d _ j with
        | none => rw [hj] at hwp; exact False.elim hwp
        | some j' =>
          cases hargs : denoteArgs vs args with
          | none => rw [hj, hargs] at hwp; exact False.elim hwp
          | some dargs =>
            rw [hj, hargs] at hwp
            dsimp only [wp] at hwp
            have heval_args : evalArgs vs args = some (vals dargs) := evalArgs_of_denoteArgs hargs
            rcases framesRel_lookup hrel _ j j' hj with ⟨b, vs_tgt, ls_tgt, hlook, hcont⟩
            dsimp only [interpFlat]
            rw [heval_args, hlook]
            dsimp only
            cases hdec : listTyDecEq _ _ with
            | isTrue heq =>
              cases heq
              dsimp only
              exact hcont fuel hle_fuel (vals dargs) m hwp
            | isFalse hne =>
              contradiction
      | ret vs' =>
        dsimp only [denote] at hwp
        cases hvs' : denoteArgs vs vs' with
        | none => rw [hvs'] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hvs'] at hwp
          dsimp only [wp] at hwp
          have heval_vs' : evalArgs vs vs' = some (vals dargs) := evalArgs_of_denoteArgs hvs'
          dsimp only [interpFlat]
          rw [heval_vs']
          dsimp only [InterpOk]
          exact hwp
      | exit f args =>
        dsimp only [denote] at hwp
        cases hargs : denoteArgs vs args with
        | none => rw [hargs] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hargs] at hwp
          dsimp only [wp] at hwp
          have heval_args : evalArgs vs args = some (vals dargs) := evalArgs_of_denoteArgs hargs
          dsimp only [interpFlat]
          rw [heval_args]
          dsimp only [InterpOk]
          exact hwp
      | hlt =>
        exact False.elim hwp
      | group bodies k =>
        dsimp only [denote, wp] at hwp
        let frame := GroupFrame.ofTBlocks bodies vs
        let Js := mkJs M fuel Q X bodies (frame :: ls_i) vs
        have hrel_frame : FrameEntriesRel M fuel Q X (frame :: ls_i) vs
            (pushTBlocks bodies []) (pushTup Js []) :=
          frameEntriesRel_ofTBlocks M fuel Q X (frame :: ls_i) vs bodies
        have hrel' : FramesRel M fuel Q X (frame :: ls_i) (pushTup Js ls_d) := by
          rw [pushTup_append Js ls_d]
          exact .cons frame ls_i (pushTup Js []) ls_d hrel_frame hrel_fuel
        have hclosed : Closed Γ Q X (denoteB Val Cont bodies vs (pushTup Js ls_d)) Js := by
          apply closed_of_mkJs M fuel Γ Q X (frame :: ls_i) vs (pushTup Js ls_d) bodies
          intro ts b' xs' m' hwp_b f hf
          have hrel_f : FramesRel M f Q X (frame :: ls_i) (pushTup Js ls_d) :=
            framesRel_mono hf hrel'
          have hlt_f : f < fuel + 1 := Nat.lt_succ_of_le (Nat.le_trans hf (Nat.le_refl fuel))
          exact ih f hlt_f Q X (frame :: ls_i) (pushTup Js ls_d) (pushTup xs' vs) b' m' hrel_f hwp_b
        have hwp_k := hwp Js hclosed
        dsimp only [interpFlat]
        exact ih fuel hlt_fuel Q X (frame :: ls_i) (pushTup Js ls_d) vs k m hrel' hwp_k

/-- Soundness for `Func` execution with `stackalloc` support (`interpFuncStack`). -/
theorem interpFuncStack_sound (M : Module) (Γ : Env) (hEnv : ModuleEnvSound Γ M)
    {as rs : List Ty} (f : Func as rs) (args : Tup Val as) (m : Mem 64)
    (Q : Post rs) (X : XPost) (hf : f.Wf)
    (hwp : Func.wp Γ f args m Q X) (fuel : Nat) (sp : Nat := defaultGuestSp) :
    InterpOk Q X (interpFuncStack M fuel f args m sp) := by
  have hrenorm := Func.renorm_spec hf hwp
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
  dsimp only [interpFuncStack, interpFlatStack]
  have hc := interpCore_sound M Γ hEnv fuel sp Q X none [] [] (pushTup args []) (reifyFunc f)
    m .nil hrenorm
  dsimp only [doneSigOf] at hc
  cases h : interpCore M sp fuel none [] (pushTup args []) (reifyFunc f) m <;>
    rw [h] at hc <;> exact hc

/-- Soundness for `Fn` execution with `stackalloc` support (`interpFnStack`). -/
theorem interpFnStack_sound (M : Module) (Γ : Env) (hEnv : ModuleEnvSound Γ M)
    (fn : Fn) (args : Tup Val fn.as) (m : Mem 64)
    (Q : Post fn.rs) (X : XPost) (hfn : fn.Wf)
    (hwp : Func.wp Γ fn.body args m Q X) (fuel : Nat) (sp : Nat := defaultGuestSp) :
    InterpOk Q X (interpFnStack M fuel fn args m sp) :=
  interpFuncStack_sound M Γ hEnv fn.body args m Q X hfn hwp fuel sp

/-- Soundness for whole-module execution with `stackalloc` support (`interpModuleStack`). -/
theorem interpModuleStack_sound (M : Module) (Γ : Env) (hEnv : ModuleEnvSound Γ M)
    (entry : Sym) (as rs : List Ty) (args : Tup Val as) (m : Mem 64)
    (Q : Post rs) (X : XPost) (fnBody : Func as rs)
    (hlook : lookupFn M entry as rs = some fnBody)
    (hWf : fnBody.Wf) (hwp : Func.wp Γ fnBody args m Q X) (fuel : Nat)
    (sp : Nat := defaultGuestSp) :
    InterpOk Q X (interpModuleStack M fuel entry as rs args m sp) := by
  dsimp only [interpModuleStack]
  rw [hlook]
  exact interpFuncStack_sound M Γ hEnv fnBody args m Q X hWf hwp fuel sp

/-- Soundness for `Func` execution: `Func.wp` implies `InterpOk`. -/
theorem interpFunc_sound (M : Module) (Γ : Env) (hEnv : ModuleEnvSound Γ M)
    {as rs : List Ty} (f : Func as rs) (args : Tup Val as) (m : Mem 64)
    (Q : Post rs) (X : XPost) (hf : f.Wf)
    (hwp : Func.wp Γ f args m Q X) (fuel : Nat) :
    InterpOk Q X (interpFunc M fuel f args m) := by
  have hrenorm := Func.renorm_spec hf hwp
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
  dsimp only [interpFunc]
  exact interpFlat_sound M Γ hEnv fuel Q X [] [] (pushTup args []) (reifyFunc f) m .nil hrenorm

/-- Soundness for `Fn` execution. -/
theorem interpFn_sound (M : Module) (Γ : Env) (hEnv : ModuleEnvSound Γ M)
    (fn : Fn) (args : Tup Val fn.as) (m : Mem 64)
    (Q : Post fn.rs) (X : XPost) (hfn : fn.Wf)
    (hwp : Func.wp Γ fn.body args m Q X) (fuel : Nat) :
    InterpOk Q X (interpFn M fuel fn args m) :=
  interpFunc_sound M Γ hEnv fn.body args m Q X hfn hwp fuel

/-- Soundness for whole-module entry point execution. -/
theorem interpModule_sound (M : Module) (Γ : Env) (hEnv : ModuleEnvSound Γ M)
    (entry : Sym) (as rs : List Ty) (args : Tup Val as) (m : Mem 64)
    (Q : Post rs) (X : XPost) (fnBody : Func as rs)
    (hlook : lookupFn M entry as rs = some fnBody)
    (hWf : fnBody.Wf) (hwp : Func.wp Γ fnBody args m Q X) (fuel : Nat) :
    InterpOk Q X (interpModule M fuel entry as rs args m) := by
  dsimp only [interpModule]
  rw [hlook]
  exact interpFunc_sound M Γ hEnv fnBody args m Q X hWf hwp fuel

/-- Soundness corollary: under `wp`, the interpreter NEVER produces undefined behavior (`.ub`). -/
theorem interpModule_not_ub (M : Module) (Γ : Env) (hEnv : ModuleEnvSound Γ M)
    (entry : Sym) (as rs : List Ty) (args : Tup Val as) (m : Mem 64)
    (Q : Post rs) (X : XPost) (fnBody : Func as rs)
    (hlook : lookupFn M entry as rs = some fnBody)
    (hWf : fnBody.Wf) (hwp : Func.wp Γ fnBody args m Q X) (fuel : Nat) :
    interpModule M fuel entry as rs args m ≠ .ub := by
  intro hub
  have hok := interpModule_sound M Γ hEnv entry as rs args m Q X fnBody hlook hWf hwp fuel
  rw [hub] at hok
  exact hok

/-- Soundness corollary: any terminating `.ok` result witnesses the concrete postcondition `Q`. -/
theorem interpModule_ok_witness (M : Module) (Γ : Env) (hEnv : ModuleEnvSound Γ M)
    (entry : Sym) (as rs : List Ty) (args : Tup Val as) (m : Mem 64)
    (Q : Post rs) (X : XPost) (fnBody : Func as rs)
    (hlook : lookupFn M entry as rs = some fnBody)
    (hWf : fnBody.Wf) (hwp : Func.wp Γ fnBody args m Q X) (fuel : Nat)
    (res : Tup Val rs) (m' : Mem 64)
    (hrun : interpModule M fuel entry as rs args m = .ok res m') :
    Q res m' := by
  have hok := interpModule_sound M Γ hEnv entry as rs args m Q X fnBody hlook hWf hwp fuel
  rw [hrun] at hok
  exact hok

/-! ## Module Environment Soundness Construction -/

theorem lookupFn_find?_eq : ∀ (fns : List Fn) (fn : Fn),
    (fns.map Fn.name).Nodup → fn ∈ fns →
    fns.find? (fun f =>
      f.name == fn.name && Ty.listBeq f.as fn.as && Ty.listBeq f.rs fn.rs) = some fn
  | [], _, _, hmem => nomatch hmem
  | f :: rest, fn, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hrest
    · dsimp only [List.find?]
      have h1 : (fn.name == fn.name) = true := beq_self_eq_true fn.name
      have h2 : Ty.listBeq fn.as fn.as = true := Ty.listBeq_iff_eq.2 rfl
      have h3 : Ty.listBeq fn.rs fn.rs = true := Ty.listBeq_iff_eq.2 rfl
      simp only [h1, h2, h3, Bool.and_self]
    · dsimp only [List.find?]
      cases hf : (f.name == fn.name && Ty.listBeq f.as fn.as && Ty.listBeq f.rs fn.rs) with
      | true =>
        simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hf
        rcases hf with ⟨⟨hf_name, _⟩, _⟩
        have hfn_name_mem : fn.name ∈ rest.map Fn.name := List.mem_map.2 ⟨fn, hrest, rfl⟩
        rw [← hf_name] at hfn_name_mem
        exact False.elim (hnd.1 hfn_name_mem)
      | false =>
        dsimp only
        exact lookupFn_find?_eq rest fn hnd.2 hrest

theorem lookupFn_of_mem {M : Module} (hnd : M.namesNodup) {fn : Fn} (hfn : fn ∈ M.fns) :
    lookupFn M fn.name fn.as fn.rs = some fn.body := by
  dsimp only [lookupFn]
  have hnd_fns : (M.fns.map Fn.name).Nodup := (List.nodup_append.mp hnd).1
  have hfind := lookupFn_find?_eq M.fns fn hnd_fns hfn
  rw [hfind]
  dsimp only
  cases listTyDecEq fn.as fn.as with
  | isTrue h1 =>
    cases listTyDecEq fn.rs fn.rs with
    | isTrue h2 => rfl
    | isFalse hne => exact False.elim (hne rfl)
  | isFalse hne => exact False.elim (hne rfl)

/-- A verified closed module (`ModuleOk Γ M`, `M.externs = []`) produces a sound environment
`ModuleEnvSound (Env.ofModule M Γ) M` for all internal calls. -/
theorem ModuleOk.env_sound {Γ : Env} {M : Module} (hM : ModuleOk Γ M) (hext : M.externs = []) :
    ModuleEnvSound (Env.ofModule M Γ) M := by
  intro f as bs xs m P E hspec
  dsimp only [Env.ofModule, Env.restrict] at hspec
  obtain ⟨hsig, hG⟩ := hspec
  simp only [Module.sigs, hext, List.map_nil, List.append_nil, List.mem_map] at hsig
  rcases hsig with ⟨fn, hfn_mem, hsig_eq⟩
  have hname : fn.name = f := congrArg (·.1) hsig_eq
  have has : fn.as = as := congrArg (·.2.1) hsig_eq
  have hrs : fn.rs = bs := congrArg (·.2.2) hsig_eq
  subst hname has hrs
  have hlook : lookupFn M fn.name fn.as fn.rs = some fn.body := lookupFn_of_mem hM.nodup hfn_mem
  have hM_mod := hM.ofModule
  rcases List.mem_iff_append.mp hfn_mem with ⟨pre, post, hsplit⟩
  have ⟨hwf, _, hwp⟩ := hM_mod.fnsOk pre fn post hsplit
  have hwp_spec := hwp xs m P E ⟨by simp [Module.sigs, hsplit, Fn.sig], hG⟩
  have hrenorm := Func.renorm_spec hwf hwp_spec
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
  exact ⟨fn.body, hlook, hrenorm⟩

/-! ## SLRO Read-Only Data Interpreter (`interpFlatRo`) & Soundness -/

/-- Fuel-indexed SLRO interpreter for `TFlat` with immutable `.rodata` state `ro`.
Loads read from `roLoadMem ro.mem m` (`ro.mem.union m`); stores strictly check and mutate `m`
so writes to disjoint `.rodata` deterministically return `.ub`. -/
@[expose] def interpFlatRo (M : Module) (ro : RoState) (fuel : Nat) {rs : List Ty}
    (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (tf : TFlat rs) (m : Mem 64) : InterpResult rs :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match tf with
    | .let_ op k =>
      match evalOp vs op with
      | some r => interpFlatRo M ro fuel ls (pushTup r vs) k m
      | none => .ub
    | .roAddr sym k =>
      match ro.addr sym with
      | some p => interpFlatRo M ro fuel ls (⟨i64, p⟩ :: vs) k m
      | none => .ub
    | .fnAddr _ _ => .ub
    | .load t a k =>
      match evalArg vs a with
      | some a_val =>
        match loadVal (roLoadMem ro.mem m) t a_val with
        | some v => interpFlatRo M ro fuel ls (⟨t, v⟩ :: vs) k m
        | none => .ub
      | none => .ub
    | .store (t := t) v a k =>
      match evalArg vs v, evalArg vs a with
      | some v_val, some a_val =>
        match m.loadInt a_val t.bytes with
        | some _ => interpFlatRo M ro fuel ls vs k (storeMem m t a_val v_val)
        | none => .ub
      | _, _ => .ub
    | .call f (as := as) bs args k _ =>
      match evalArgs vs args with
      | some vargs =>
        match lookupFn M f as bs with
        | some calleeBody =>
          let calleeTf := reifyFunc calleeBody
          match interpFlatRo M ro fuel [] (pushTup vargs []) calleeTf m with
          | .ok rets m' => interpFlatRo M ro fuel ls (pushTup rets vs) k m'
          | .outOfFuel => .outOfFuel
          | .ub => .ub
          | .exit sym eargs m' => .exit sym eargs m'
        | none => .ub
      | none => .ub
    | .callTable tbl (as := as) bs idx args k =>
      match evalArg vs idx, evalArgs vs args with
      | some vidx, some vargs =>
        match tbl.targets[vidx.toNat]? with
        | some f =>
          match lookupFn M f as bs with
          | some calleeBody =>
            let calleeTf := reifyFunc calleeBody
            match interpFlatRo M ro fuel [] (pushTup vargs []) calleeTf m with
            | .ok rets m' => interpFlatRo M ro fuel ls (pushTup rets vs) k m'
            | .outOfFuel => .outOfFuel
            | .ub => .ub
            | .exit sym eargs m' => .exit sym eargs m'
          | none => .ub
        | none => .ub
      | _, _ => .ub
    | .callInd _ _ _ _ => .ub
    | .stackalloc _ _ _ _ _ => .outOfFuel
    | .jnz c t e =>
      match evalArg vs c with
      | some true => interpFlatRo M ro fuel ls vs t m
      | some false => interpFlatRo M ro fuel ls vs e m
      | none => .ub
    | .jump (ts := ts) j args =>
      match evalArgs vs args with
      | some vargs =>
        match lookupLabel ls j with
        | some ⟨ts', b, vs_tgt, ls_tgt⟩ =>
          match listTyDecEq ts' ts with
          | isTrue hts =>
            let vargs' : Tup Val ts' := hts ▸ vargs
            interpFlatRo M ro fuel ls_tgt (pushTup vargs' vs_tgt) b m
          | isFalse _ => .ub
        | none => .ub
      | none => .ub
    | .ret vs' =>
      match evalArgs vs vs' with
      | some rets => .ok rets m
      | none => .ub
    | .exit f args =>
      match evalArgs vs args with
      | some eargs => .exit f eargs m
      | none => .ub
    | .hlt => .ub
    | .group bodies k =>
      let frame := GroupFrame.ofTBlocks bodies vs
      interpFlatRo M ro fuel (frame :: ls) vs k m

/-- Interpret a `Func` under immutable `.rodata` state `ro`. -/
@[expose] def interpFuncRo (M : Module) (ro : RoState) (fuel : Nat) {as rs : List Ty}
    (f : Func as rs) (args : Tup Val as) (m : Mem 64) : InterpResult rs :=
  interpFlatRo M ro fuel [] (pushTup args []) (reifyFunc f) m

/-- Interpret a top-level `Fn` under immutable `.rodata` state `ro`. -/
@[expose] def interpFnRo (M : Module) (ro : RoState) (fuel : Nat) (fn : Fn)
    (args : Tup Val fn.as) (m : Mem 64) : InterpResult fn.rs :=
  interpFuncRo M ro fuel fn.body args m

/-- Interpret a module entry point under explicit `.rodata` state `ro`. -/
@[expose] def interpModuleRo (M : Module) (ro : RoState) (fuel : Nat) (entry : Sym)
    (as rs : List Ty) (args : Tup Val as) (m : Mem 64) : InterpResult rs :=
  match lookupFn M entry as rs with
  | some f => interpFuncRo M ro fuel f args m
  | none => .ub

/-- Pack `M.rodata` at `base` via `RoState.ofModule` and interpret `entry`. -/
@[expose] def interpModuleRoAuto (M : Module) (fuel : Nat) (entry : Sym)
    (as rs : List Ty) (args : Tup Val as) (m : Mem 64)
    (base : BitVec 64 := 0x1000#64) : InterpResult rs :=
  match RoState.ofModule base M with
  | .ok ro => interpModuleRo M ro fuel entry as rs args m
  | .error _ => .ub

/-- Soundness predicate for an SLRO call environment `Γ` with respect to `M` and `ro`. -/
def ModuleEnvSoundRo (ro : RoState) (Γ : Env) (M : Module) : Prop :=
  ∀ (f : Sym) (as bs : List Ty) (xs : Tup Val as) (m : Mem 64) (P : Post bs) (E : XPost),
    Γ f as bs xs m P E →
    ∃ (fnBody : Func as bs),
      lookupFn M f as bs = some fnBody ∧
      wpRo ro Γ P E (denote Val Cont (reifyFunc fnBody) (pushTup xs []) []) m

def mkJsRo (M : Module) (ro : RoState) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (X : XPost) {sig : List (List Ty)} (bodies : TBlocks rs sig)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t)) : Tup Cont sig :=
  match sig, bodies with
  | [], .nil => ()
  | _ :: _, .cons b bs =>
      (fun xs m' => ∀ f ≤ fuel, InterpOk Q X (interpFlatRo M ro f frame_ls (pushTup xs vs) b m'),
       mkJsRo M ro fuel Q X bs frame_ls vs)

inductive FrameEntriesRelRo (M : Module) (ro : RoState) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (X : XPost)
    (ls_tgt : List (GroupFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    List ((ts : List Ty) × TFlat rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : FrameEntriesRelRo M ro fuel Q X ls_tgt vs_saved [] []
  | cons {ts : List Ty} (b : TFlat rs) (J : Cont ts)
      {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)} :
      (∀ f ≤ fuel, ∀ xs m', J xs m' →
        InterpOk Q X (interpFlatRo M ro f ls_tgt (pushTup xs vs_saved) b m')) →
      FrameEntriesRelRo M ro fuel Q X ls_tgt vs_saved entries seg →
      FrameEntriesRelRo M ro fuel Q X ls_tgt vs_saved (⟨ts, b⟩ :: entries) (⟨ts, J⟩ :: seg)

private theorem frameEntriesRelRo_mono {M : Module} {ro : RoState} {fuel fuel' : Nat}
    (hle : fuel ≤ fuel') {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : FrameEntriesRelRo M ro fuel' Q X ls_tgt vs_saved entries seg) :
    FrameEntriesRelRo M ro fuel Q X ls_tgt vs_saved entries seg := by
  induction h with
  | nil => exact .nil
  | cons b J hJ _ ih => exact .cons b J (fun f hf => hJ f (Nat.le_trans hf hle)) ih

private theorem frameEntriesRelRo_append {M : Module} {ro : RoState} {fuel : Nat}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {e1 e2 : List ((ts : List Ty) × TFlat rs)} {s1 s2 : List ((ts : List Ty) × Cont ts)}
    (h1 : FrameEntriesRelRo M ro fuel Q X ls_tgt vs_saved e1 s1)
    (h2 : FrameEntriesRelRo M ro fuel Q X ls_tgt vs_saved e2 s2) :
    FrameEntriesRelRo M ro fuel Q X ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 generalizing e2 s2 with
  | nil => exact h2
  | cons b J hJ _ ih => exact .cons b J hJ (ih h2)

private theorem frameEntriesRelRo_length {M : Module} {ro : RoState} {fuel : Nat}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (h : FrameEntriesRelRo M ro fuel Q X ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

private theorem frameEntriesRelRo_listGet? {M : Module} {ro : RoState} {fuel : Nat}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_tgt : List (GroupFrame rs)} {vs_saved : List ((t : Ty) × Val t)}
    {entries : List ((ts : List Ty) × TFlat rs)} {seg : List ((ts : List Ty) × Cont ts)}
    (hrel : FrameEntriesRelRo M ro fuel Q X ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ =>
          ∃ h : ts = ts', ∀ f ≤ fuel, ∀ xs m', (h ▸ J) xs m' →
            InterpOk Q X (interpFlatRo M ro f ls_tgt (pushTup xs vs_saved) b m')
      | none, none => True
      | _, _ => False
  | 0 => by
    cases hrel with
    | nil => trivial
    | cons b J hJ _ => exact ⟨rfl, hJ⟩
  | idx + 1 => by
    cases hrel with
    | nil => trivial
    | cons _ _ _ hrest => exact frameEntriesRelRo_listGet? hrest idx

private theorem frameEntriesRelRo_ofTBlocks (M : Module) (ro : RoState) (fuel : Nat)
    {rs : List Ty} (Q : Post rs) (X : XPost)
    (ls_tgt : List (GroupFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    FrameEntriesRelRo M ro fuel Q X ls_tgt vs_saved
      (pushTBlocks bodies []) (pushTup (mkJsRo M ro fuel Q X bodies ls_tgt vs_saved) [])
  | [], .nil => .nil
  | _ :: _, .cons b bs => by
    change FrameEntriesRelRo M ro fuel Q X ls_tgt vs_saved
      (pushTBlocks bs [⟨_, b⟩])
      (pushTup (mkJsRo M ro fuel Q X bs ls_tgt vs_saved) [⟨_, _⟩])
    rw [pushTBlocks_append bs [⟨_, b⟩], pushTup_append _ [⟨_, _⟩]]
    exact frameEntriesRelRo_append
      (frameEntriesRelRo_ofTBlocks M ro fuel Q X ls_tgt vs_saved bs)
      (.cons b _ (fun f hf xs m' hJ => hJ f hf) .nil)

inductive FramesRelRo (M : Module) (ro : RoState) (fuel : Nat) {rs : List Ty}
    (Q : Post rs) (X : XPost) :
    List (GroupFrame rs) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : FramesRelRo M ro fuel Q X [] []
  | cons (frame : GroupFrame rs) (rest_i : List (GroupFrame rs))
      (seg : List ((ts : List Ty) × Cont ts)) (rest_d : List ((ts : List Ty) × Cont ts)) :
      FrameEntriesRelRo M ro fuel Q X (frame :: rest_i) frame.vs frame.entries seg →
      FramesRelRo M ro fuel Q X rest_i rest_d →
      FramesRelRo M ro fuel Q X (frame :: rest_i) (seg ++ rest_d)

private theorem framesRelRo_mono {M : Module} {ro : RoState} {fuel fuel' : Nat}
    (hle : fuel ≤ fuel') {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : FramesRelRo M ro fuel' Q X ls_i ls_d) :
    FramesRelRo M ro fuel Q X ls_i ls_d := by
  induction h with
  | nil => exact .nil
  | cons frame rest_i seg rest_d hent _ ih =>
    exact .cons frame rest_i seg rest_d (frameEntriesRelRo_mono hle hent) ih

private theorem framesRelRo_lookup {M : Module} {ro : RoState} {fuel : Nat}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {ls_i : List (GroupFrame rs)} {ls_d : List ((ts : List Ty) × Cont ts)}
    (h : FramesRelRo M ro fuel Q X ls_i ls_d) :
    ∀ (ts : List Ty) (j : Nat) (J : Cont ts),
      lookupL ls_d ts j = some J →
      ∃ (b : TFlat rs) (vs_tgt : List ((t : Ty) × Val t)) (ls_tgt : List (GroupFrame rs)),
        lookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ ∧
        ∀ f ≤ fuel, ∀ xs m', J xs m' →
          InterpOk Q X (interpFlatRo M ro f ls_tgt (pushTup xs vs_tgt) b m') := by
  induction h with
  | nil =>
    intro ts j j' hj
    dsimp only [lookupL, listGet?] at hj
    contradiction
  | cons frame rest seg ls_d' hEntries _ ih =>
    intro ts j j' hj
    have hlen : frame.entries.length = seg.length := frameEntriesRelRo_length hEntries
    dsimp only [lookupLabel]
    by_cases hj_lt : j < frame.entries.length
    · simp only [hj_lt, ↓reduceIte]
      have hj_lt_seg : j < seg.length := hlen ▸ hj_lt
      dsimp only [lookupL] at hj
      rw [listGet?_append_left seg ls_d' j hj_lt_seg] at hj
      have hget := frameEntriesRelRo_listGet? hEntries j
      cases hg1 : listGet? frame.entries j with
      | none =>
        cases hg2 : listGet? seg j with
        | none => rw [hg2] at hj; contradiction
        | some entry => rw [hg1, hg2] at hget; contradiction
      | some entry =>
        cases hg2 : listGet? seg j with
        | none => rw [hg1, hg2] at hget; contradiction
        | some entry' =>
          rcases entry with ⟨ts_e, b⟩
          rcases entry' with ⟨ts_s, J⟩
          rw [hg1, hg2] at hget
          rcases hget with ⟨rfl, hJ⟩
          rw [hg2] at hj
          dsimp only [lookupL, castListTy] at hj
          revert hj
          cases h_dec : listTyDecEq ts_e ts with
          | isTrue heq =>
            intro hj
            cases hj
            cases heq
            exact ⟨b, frame.vs, frame :: rest, rfl, hJ⟩
          | isFalse _ =>
            intro hj
            contradiction
    · simp only [hj_lt, ↓reduceIte]
      have hle_seg : seg.length ≤ j := by
        rw [← hlen]
        exact Nat.le_of_not_lt hj_lt
      dsimp only [lookupL] at hj
      rw [listGet?_append_right seg ls_d' j hle_seg] at hj
      rw [hlen]
      exact ih ts (j - seg.length) j' hj

private theorem closedRo_of_mkJsRo (M : Module) (ro : RoState) (fuel : Nat) (Γ : Env)
    {rs : List Ty} (Q : Post rs) (X : XPost)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (ls_d : List ((ts : List Ty) × Cont ts)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (∀ {ts : List Ty} (b : TFlat rs) (xs : Tup Val ts) (m' : Mem 64),
      wpRo ro Γ Q X (denote Val Cont b (pushTup xs vs) ls_d) m' →
      ∀ f ≤ fuel, InterpOk Q X (interpFlatRo M ro f frame_ls (pushTup xs vs) b m')) →
    ClosedRo ro Γ Q X (denoteB Val Cont bodies vs ls_d)
      (mkJsRo M ro fuel Q X bodies frame_ls vs)
  | [], .nil, _ => trivial
  | _ :: _, .cons b bs, hstep =>
    ⟨fun xs m' hwp f hf => hstep b xs m' hwp f hf,
     closedRo_of_mkJsRo M ro fuel Γ Q X frame_ls vs ls_d bs hstep⟩

/-- Core SLRO soundness theorem for `interpFlatRo`: `wpRo` implies `InterpOk`. -/
theorem interpFlatRo_sound (M : Module) (ro : RoState) (Γ : Env)
    (hEnv : ModuleEnvSoundRo ro Γ M) :
    (fuel : Nat) → ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (ls_i : List (GroupFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64),
      FramesRelRo M ro fuel Q X ls_i ls_d →
      wpRo ro Γ Q X (denote Val Cont tf vs ls_d) m →
      InterpOk Q X (interpFlatRo M ro fuel ls_i vs tf m) := by
  intro fuel
  induction fuel using nat_strong_induction with
  | h fuel ih =>
    intro rs Q X ls_i ls_d vs tf m hrel hwp
    cases fuel with
    | zero => dsimp only [interpFlatRo, InterpOk]
    | succ fuel =>
      have hle_fuel : fuel ≤ fuel + 1 := Nat.le_succ fuel
      have hrel_fuel : FramesRelRo M ro fuel Q X ls_i ls_d := framesRelRo_mono hle_fuel hrel
      have hlt_fuel : fuel < fuel + 1 := Nat.lt_succ_self fuel
      cases tf with
      | let_ op k =>
        dsimp only [denote] at hwp
        cases hargs : denoteArgs vs op.args with
        | none => rw [hargs] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hargs] at hwp
          dsimp only [wpRo] at hwp
          have heval_args : evalArgs vs op.args = some (vals dargs) := evalArgs_of_denoteArgs hargs
          rcases OpCode.eval?_of_wp op.code (vals dargs) hwp with ⟨r, heval_op, hwp_k⟩
          have heval : evalOp vs op = some r := by
            dsimp only [evalOp]; rw [heval_args]; exact heval_op
          dsimp only [interpFlatRo]; rw [heval]; dsimp only
          exact ih fuel hlt_fuel Q X ls_i ls_d (pushTup r vs) k m hrel_fuel hwp_k
      | roAddr sym k =>
        dsimp only [denote, wpRo] at hwp
        rcases hwp with ⟨p, hp, hwp_k⟩
        dsimp only [interpFlatRo]; rw [hp]; dsimp only
        exact ih fuel hlt_fuel Q X ls_i ls_d (⟨i64, p⟩ :: vs) k m hrel_fuel hwp_k
      | fnAddr _ _ =>
        exact False.elim hwp
      | load t a k =>
        dsimp only [denote] at hwp
        cases ha : denoteArg vs a with
        | none => rw [ha] at hwp; exact False.elim hwp
        | some da =>
          rw [ha] at hwp
          dsimp only [wpRo] at hwp
          rcases hwp with ⟨v, hload, hwp_k⟩
          have heval_a : evalArg vs a = some da.val := evalArg_of_denoteArg ha
          dsimp only [interpFlatRo]; rw [heval_a]; dsimp only; rw [hload]; dsimp only
          exact ih fuel hlt_fuel Q X ls_i ls_d (⟨t, v⟩ :: vs) k m hrel_fuel hwp_k
      | store v a k =>
        dsimp only [denote] at hwp
        cases hv : denoteArg vs v with
        | none => rw [hv] at hwp; exact False.elim hwp
        | some dv =>
          cases ha : denoteArg vs a with
          | none => rw [hv, ha] at hwp; exact False.elim hwp
          | some da =>
            rw [hv, ha] at hwp
            dsimp only [wpRo] at hwp
            rcases hwp with ⟨⟨i, hload_int⟩, hwp_k⟩
            have heval_v : evalArg vs v = some dv.val := evalArg_of_denoteArg hv
            have heval_a : evalArg vs a = some da.val := evalArg_of_denoteArg ha
            dsimp only [interpFlatRo]; rw [heval_v, heval_a]; dsimp only; rw [hload_int]; dsimp only
            exact ih fuel hlt_fuel Q X ls_i ls_d vs k (storeMem m _ da.val dv.val) hrel_fuel hwp_k
      | call f bs args k =>
        dsimp only [denote] at hwp
        cases hargs : denoteArgs vs args with
        | none => rw [hargs] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hargs] at hwp
          dsimp only [wpRo] at hwp
          rcases hwp with ⟨P, E, hΓ, hP, hE⟩
          have heval_args : evalArgs vs args = some (vals dargs) := evalArgs_of_denoteArgs hargs
          rcases hEnv f _ bs (vals dargs) m P E hΓ with ⟨calleeBody, hlook, hwp_callee⟩
          have hcall_sound :=
            ih fuel hlt_fuel P E [] [] (pushTup (vals dargs) [])
              (reifyFunc calleeBody) m .nil hwp_callee
          dsimp only [interpFlatRo]; rw [heval_args, hlook]; dsimp only
          cases hres : interpFlatRo M ro fuel [] (pushTup (vals dargs) [])
              (reifyFunc calleeBody) m with
          | ok rets m' =>
            rw [hres] at hcall_sound; dsimp only [InterpOk] at hcall_sound
            exact ih fuel hlt_fuel Q X ls_i ls_d (pushTup rets vs) k m' hrel_fuel
              (hP rets m' hcall_sound)
          | outOfFuel => dsimp only [InterpOk]
          | ub => rw [hres] at hcall_sound; exact False.elim hcall_sound
          | exit sym eargs m' =>
            rw [hres] at hcall_sound; dsimp only [InterpOk] at hcall_sound ⊢
            exact hE sym _ eargs m' hcall_sound
      | callTable tbl bs idx args k =>
        dsimp only [denote] at hwp
        cases hidx : denoteArg vs idx with
        | none => rw [hidx] at hwp; exact False.elim hwp
        | some didx =>
          cases hargs : denoteArgs vs args with
          | none => rw [hidx, hargs] at hwp; exact False.elim hwp
          | some dargs =>
            rw [hidx, hargs] at hwp
            dsimp only [wpRo] at hwp
            rcases hwp with ⟨f, hget, P, E, hΓ, hP, hE⟩
            have heval_idx : evalArg vs idx = some didx.val := evalArg_of_denoteArg hidx
            have heval_args : evalArgs vs args = some (vals dargs) := evalArgs_of_denoteArgs hargs
            rcases hEnv f _ bs (vals dargs) m P E hΓ with ⟨calleeBody, hlook, hwp_callee⟩
            have hcall_sound :=
              ih fuel hlt_fuel P E [] [] (pushTup (vals dargs) [])
                (reifyFunc calleeBody) m .nil hwp_callee
            dsimp only [interpFlatRo]; rw [heval_idx, heval_args]; dsimp only
            rw [hget]; dsimp only; rw [hlook]; dsimp only
            cases hres : interpFlatRo M ro fuel [] (pushTup (vals dargs) [])
                (reifyFunc calleeBody) m with
            | ok rets m' =>
              rw [hres] at hcall_sound; dsimp only [InterpOk] at hcall_sound
              exact ih fuel hlt_fuel Q X ls_i ls_d (pushTup rets vs) k m' hrel_fuel
                (hP rets m' hcall_sound)
            | outOfFuel => dsimp only [InterpOk]
            | ub => rw [hres] at hcall_sound; exact False.elim hcall_sound
            | exit sym eargs m' =>
              rw [hres] at hcall_sound; dsimp only [InterpOk] at hcall_sound ⊢
              exact hE sym _ eargs m' hcall_sound
      | callInd fn bs args k =>
        dsimp only [denote] at hwp
        cases hfn : denoteArg vs fn <;> cases hargs : denoteArgs vs args <;>
          simp only [hfn, hargs] at hwp <;> exact False.elim hwp
      | stackalloc _ _ _ _ _ =>
        dsimp only [interpFlatRo, InterpOk]
      | jnz c t e =>
        dsimp only [denote] at hwp
        cases hc : denoteArg vs c with
        | none => rw [hc] at hwp; exact False.elim hwp
        | some dc =>
          rw [hc] at hwp; dsimp only [wpRo] at hwp
          have heval_c : evalArg vs c = some dc.val := evalArg_of_denoteArg hc
          dsimp only [interpFlatRo]; rw [heval_c]
          cases hval : dc.val with
          | true => exact ih fuel hlt_fuel Q X ls_i ls_d vs t m hrel_fuel (hwp.1 hval)
          | false => exact ih fuel hlt_fuel Q X ls_i ls_d vs e m hrel_fuel (hwp.2 hval)
      | jump j args =>
        dsimp only [denote] at hwp
        cases hj : lookupL ls_d _ j with
        | none => rw [hj] at hwp; exact False.elim hwp
        | some j' =>
          cases hargs : denoteArgs vs args with
          | none => rw [hj, hargs] at hwp; exact False.elim hwp
          | some dargs =>
            rw [hj, hargs] at hwp; dsimp only [wpRo] at hwp
            have heval_args : evalArgs vs args = some (vals dargs) := evalArgs_of_denoteArgs hargs
            rcases framesRelRo_lookup hrel _ j j' hj with ⟨b, vs_tgt, ls_tgt, hlook, hcont⟩
            dsimp only [interpFlatRo]; rw [heval_args, hlook]; dsimp only
            cases hdec : listTyDecEq _ _ with
            | isTrue heq => cases heq; dsimp only; exact hcont fuel hle_fuel (vals dargs) m hwp
            | isFalse _ => contradiction
      | ret vs' =>
        dsimp only [denote] at hwp
        cases hvs' : denoteArgs vs vs' with
        | none => rw [hvs'] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hvs'] at hwp; dsimp only [wpRo] at hwp
          dsimp only [interpFlatRo]; rw [evalArgs_of_denoteArgs hvs']; exact hwp
      | exit f args =>
        dsimp only [denote] at hwp
        cases hargs : denoteArgs vs args with
        | none => rw [hargs] at hwp; exact False.elim hwp
        | some dargs =>
          rw [hargs] at hwp; dsimp only [wpRo] at hwp
          dsimp only [interpFlatRo]; rw [evalArgs_of_denoteArgs hargs]; exact hwp
      | hlt => exact False.elim hwp
      | group bodies k =>
        dsimp only [denote, wpRo] at hwp
        let frame := GroupFrame.ofTBlocks bodies vs
        let Js := mkJsRo M ro fuel Q X bodies (frame :: ls_i) vs
        have hrel_frame : FrameEntriesRelRo M ro fuel Q X (frame :: ls_i) vs
            (pushTBlocks bodies []) (pushTup Js []) :=
          frameEntriesRelRo_ofTBlocks M ro fuel Q X (frame :: ls_i) vs bodies
        have hrel' : FramesRelRo M ro fuel Q X (frame :: ls_i) (pushTup Js ls_d) := by
          rw [pushTup_append Js ls_d]
          exact .cons frame ls_i (pushTup Js []) ls_d hrel_frame hrel_fuel
        have hclosed : ClosedRo ro Γ Q X (denoteB Val Cont bodies vs (pushTup Js ls_d)) Js := by
          apply closedRo_of_mkJsRo M ro fuel Γ Q X (frame :: ls_i) vs (pushTup Js ls_d) bodies
          intro ts b' xs' m' hwp_b f hf
          have hrel_f := framesRelRo_mono hf hrel'
          have hlt_f : f < fuel + 1 := Nat.lt_succ_of_le (Nat.le_trans hf (Nat.le_refl fuel))
          exact ih f hlt_f Q X (frame :: ls_i) (pushTup Js ls_d) (pushTup xs' vs) b' m'
            hrel_f hwp_b
        dsimp only [interpFlatRo]
        exact ih fuel hlt_fuel Q X (frame :: ls_i) (pushTup Js ls_d) vs k m hrel' (hwp Js hclosed)

/-- Soundness for SLRO `Func` execution (`Func.wpRo` implies `InterpOk`). -/
theorem interpFuncRo_sound (M : Module) (ro : RoState) (Γ : Env)
    (hEnv : ModuleEnvSoundRo ro Γ M)
    {as rs : List Ty} (f : Func as rs) (args : Tup Val as) (m : Mem 64)
    (Q : Post rs) (X : XPost) (hf : f.Wf)
    (hwp : Func.wpRo ro Γ f args m Q X) (fuel : Nat) :
    InterpOk Q X (interpFuncRo M ro fuel f args m) := by
  have hrenorm := (Func.renorm_wpRo_iff hf args m Q X).mpr hwp
  dsimp only [Func.wpRo, Func.renorm, denoteFunc] at hrenorm
  dsimp only [interpFuncRo]
  exact interpFlatRo_sound M ro Γ hEnv fuel Q X [] [] (pushTup args []) (reifyFunc f) m
    .nil hrenorm

/-- Soundness for SLRO `Fn` execution. -/
theorem interpFnRo_sound (M : Module) (ro : RoState) (Γ : Env)
    (hEnv : ModuleEnvSoundRo ro Γ M)
    (fn : Fn) (args : Tup Val fn.as) (m : Mem 64)
    (Q : Post fn.rs) (X : XPost) (hfn : fn.Wf)
    (hwp : Func.wpRo ro Γ fn.body args m Q X) (fuel : Nat) :
    InterpOk Q X (interpFnRo M ro fuel fn args m) :=
  interpFuncRo_sound M ro Γ hEnv fn.body args m Q X hfn hwp fuel

/-- Soundness for whole-module SLRO entry point execution. -/
theorem interpModuleRo_sound (M : Module) (ro : RoState) (Γ : Env)
    (hEnv : ModuleEnvSoundRo ro Γ M)
    (entry : Sym) (as rs : List Ty) (args : Tup Val as) (m : Mem 64)
    (Q : Post rs) (X : XPost) (fnBody : Func as rs)
    (hlook : lookupFn M entry as rs = some fnBody)
    (hWf : fnBody.Wf) (hwp : Func.wpRo ro Γ fnBody args m Q X) (fuel : Nat) :
    InterpOk Q X (interpModuleRo M ro fuel entry as rs args m) := by
  dsimp only [interpModuleRo]
  rw [hlook]
  exact interpFuncRo_sound M ro Γ hEnv fnBody args m Q X hWf hwp fuel

/-- A verified closed SLRO module (`ModuleOkRo Γ M`, `M.externs = []`) produces a sound SLRO
evaluation environment `ModuleEnvSoundRo ro (Env.ofModule M (Γ ro)) M` for any conforming `ro`. -/
theorem ModuleOkRo.env_sound {Γ : RoState → Env} {M : Module} (hM : ModuleOkRo Γ M)
    (hext : M.externs = []) {ro : RoState} (hconf : RoState.Conforms M ro) :
    ModuleEnvSoundRo ro (Env.ofModule M (Γ ro)) M := by
  intro f as bs xs m P E hspec
  dsimp only [Env.ofModule, Env.restrict] at hspec
  obtain ⟨hsig, hG⟩ := hspec
  simp only [Module.sigs, hext, List.map_nil, List.append_nil, List.mem_map] at hsig
  rcases hsig with ⟨fn, hfn_mem, hsig_eq⟩
  have hname : fn.name = f := congrArg (·.1) hsig_eq
  have has : fn.as = as := congrArg (·.2.1) hsig_eq
  have hrs : fn.rs = bs := congrArg (·.2.2) hsig_eq
  subst hname has hrs
  have hnodup : M.namesNodup := (List.nodup_append.mp hM.allNodup).1
  have hlook : lookupFn M fn.name fn.as fn.rs = some fn.body := lookupFn_of_mem hnodup hfn_mem
  rcases List.mem_iff_append.mp hfn_mem with ⟨pre, post, hsplit⟩
  have ⟨hwf, hcalls, _, _⟩ := hM.fnsOk ro hconf pre fn post hsplit
  have hwp_rest := hM.wpRo_restrict hconf hsplit hG
  have hwp_mod : Func.wpRo ro (Env.ofModule M (Γ ro)) fn.body xs m P E := by
    refine wpRo_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
      hcalls (fun g as' bs' hmem ys m' P' E' hg => ?_) m hwp_rest
    rcases List.mem_append.mp hmem with hp | he
    · exact ⟨List.mem_append_left _
        (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp), hg.2⟩
    · exact ⟨List.mem_append_right _ he, hg.2⟩
  have hrenorm := (Func.renorm_wpRo_iff hwf xs m P E).mpr hwp_mod
  dsimp only [Func.wpRo, Func.renorm, denoteFunc] at hrenorm
  exact ⟨fn.body, hlook, hrenorm⟩

end LeanQbe.T
