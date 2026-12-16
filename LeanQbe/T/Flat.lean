module

public import LeanQbe.T.IL

/-!
# Typed first-order de Bruijn mirror and reification

`TFlat rs` (mutually with `TBlocks rs sig`) is a first-order mirror of `Expr` / `Blocks` with
typed operations and de Bruijn *indices* (`Nat`, `0` = most recently bound variable/label).

* `toTFlat` extracts a `TFlat rs` from `Expr K KL rs` (`K := fun _ => Nat`, `KL := fun _ => Nat`),
  converting de Bruijn levels `(nv, nl)` into de Bruijn indices (`nv - 1 - lvl`), with out-of-scope
  levels mapped safely out of bounds (`nv`).
* `denote` turns a `TFlat rs` back into `Expr V L rs` for any `V L`, checking bounds and `Ty`
  equality via `castTy` / `castListTy` (mapping any mismatch to `.hlt`).
* `TFlat.wfCheck` checks that every variable and label index in a `TFlat` is in scope at its
  expected type (`Bool`).
* `FlatLemmas.denote_wf` proves every denotation `Wf`-related across any two instantiations, and
  `Func.wf_of_reify` proves `Func.Wf f` from a single kernel-checked `rfl` equation.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

@[expose] public section

namespace LeanQbe.T

/-- Type-erased variable level representation used during reification. -/
abbrev K : Ty → Type := fun _ => Nat

/-- Type-erased label level representation used during reification. -/
abbrev KL : List Ty → Type := fun _ => Nat

set_option genSizeOf true in
set_option genSizeOfSpec true in
set_option genCtorIdx true in
mutual
/-- Typed first-order mirror of `Expr` with de Bruijn indices (`0` = newest binder). -/
inductive TFlat (rs : List Ty) : Type
  | let_ {ts : List Ty} (op : Op K ts) (k : TFlat rs) : TFlat rs
  | roAddr (sym : Sym) (k : TFlat rs) : TFlat rs
  | fnAddr (sym : Sym) (k : TFlat rs) : TFlat rs
  | load (t : Ty) (a : Arg K i64) (k : TFlat rs) : TFlat rs
  | store {t : Ty} (v : Arg K t) (a : Arg K i64) (k : TFlat rs) : TFlat rs
  | call (f : Sym) {as : List Ty} (bs : List Ty) (args : Tup (Arg K) as) (k : TFlat rs)
      (hint : InlineHint := .auto) : TFlat rs
  | callTable (tbl : CallTable) {as : List Ty} (bs : List Ty)
      (idx : Arg K i32) (args : Tup (Arg K) as) (k : TFlat rs) : TFlat rs
  | callInd (fn : Arg K i64) {as : List Ty} (bs : List Ty)
      (args : Tup (Arg K) as) (k : TFlat rs) : TFlat rs
  | stackalloc (size align : Nat) (ts : List Ty) (body : TFlat rs) (k : TFlat rs) : TFlat rs
  | jnz (c : Arg K .bool) (t e : TFlat rs) : TFlat rs
  | jump {ts : List Ty} (j : Nat) (args : Tup (Arg K) ts) : TFlat rs
  | ret (vs : Tup (Arg K) rs) : TFlat rs
  | exit (f : Sym) {as : List Ty} (args : Tup (Arg K) as) : TFlat rs
  | hlt : TFlat rs
  | group {sig : List (List Ty)} (bodies : TBlocks rs sig) (k : TFlat rs) : TFlat rs

/-- Typed first-order mirror of `Blocks`. -/
inductive TBlocks (rs : List Ty) : List (List Ty) → Type
  | nil : TBlocks rs []
  | cons {ts : List Ty} {sig : List (List Ty)} (b : TFlat rs) (bs : TBlocks rs sig) :
      TBlocks rs (ts :: sig)
end

/-- Push a tuple onto a sigma-tagged context list (`0`-indexed newest first, matching
`Tup.levels as n`: the last element of `as` ends up at head index `0`). -/
def pushTup {α : Type} {f : α → Type} : {as : List α} → Tup f as →
    List ((a : α) × f a) → List ((a : α) × f a)
  | [], (), acc => acc
  | a :: _, (x, xs), acc => pushTup xs (⟨a, x⟩ :: acc)

/-- Push a list of types onto a context in the same order as `pushTup`. -/
def pushTypes {α : Type} : List α → List α → List α
  | [], acc => acc
  | a :: as, acc => pushTypes as (a :: acc)

/-- Convert a de Bruijn level in `Expr K KL` (`0` = oldest) into a de Bruijn index (`0` = newest),
mapping out-of-scope levels `≥ nv` to `nv`. -/
def idxArg (nv : Nat) {t : Ty} (a : Arg K t) : Arg K t :=
  Arg.casesOn a
    (fun lvl => .var (if lvl < nv then nv - 1 - lvl else nv))
    (fun c => .imm c)

/-- Convert a tuple of operand levels to de Bruijn indices. -/
def idxArgs (nv : Nat) : {ts : List Ty} → Tup (Arg K) ts → Tup (Arg K) ts
  | [], () => ()
  | _ :: _, (a, as) => (idxArg nv a, idxArgs nv as)

mutual
/-- Total reification of `Expr K KL rs` into `TFlat rs`, tracking current value/label depths
`nv`, `nl`. -/
def toTFlat {rs : List Ty} : Expr K KL rs → Nat → Nat → TFlat rs
  | .let_ (ts := ts) op k, nv, nl =>
    .let_ ⟨op.code, idxArgs nv op.args⟩ (toTFlat (k (Tup.levels ts nv)) (nv + ts.length) nl)
  | .roAddr sym k, nv, nl => .roAddr sym (toTFlat (k nv) (nv + 1) nl)
  | .fnAddr sym k, nv, nl => .fnAddr sym (toTFlat (k nv) (nv + 1) nl)
  | .load t a k, nv, nl => .load t (idxArg nv a) (toTFlat (k nv) (nv + 1) nl)
  | .store v a k, nv, nl => .store (idxArg nv v) (idxArg nv a) (toTFlat k nv nl)
  | .call f (bs := bs) (hint := h) args k, nv, nl =>
    .call f bs (hint := h) (idxArgs nv args)
      (toTFlat (k (Tup.levels bs nv)) (nv + bs.length) nl)
  | .callTable tbl (bs := bs) idx args k, nv, nl =>
    .callTable tbl bs (idxArg nv idx) (idxArgs nv args)
      (toTFlat (k (Tup.levels bs nv)) (nv + bs.length) nl)
  | .callInd fn (bs := bs) args k, nv, nl =>
    .callInd (idxArg nv fn) bs (idxArgs nv args)
      (toTFlat (k (Tup.levels bs nv)) (nv + bs.length) nl)
  | .stackalloc size align (ts := ts) body k, nv, nl =>
    .stackalloc size align ts
      (toTFlat (body nv 0) (nv + 1) 1)
      (toTFlat (k (Tup.levels ts nv)) (nv + ts.length) nl)
  | .jnz c t e, nv, nl => .jnz (idxArg nv c) (toTFlat t nv nl) (toTFlat e nv nl)
  | .jump j args, nv, nl => .jump (if j < nl then nl - 1 - j else nl) (idxArgs nv args)
  | .ret vs, nv, _ => .ret (idxArgs nv vs)
  | .exit f args, nv, _ => .exit f (idxArgs nv args)
  | .hlt, _, _ => .hlt
  | .group (sig := sig) bodies k, nv, nl =>
    let ls' := Tup.levels sig nl
    let nl' := nl + sig.length
    .group (toTBlocks (bodies ls') nv nl') (toTFlat (k ls') nv nl')

/-- Reify `Blocks K KL rs sig` into `TBlocks rs sig`. -/
def toTBlocks {rs : List Ty} :
    {sig : List (List Ty)} → Blocks K KL rs sig → Nat → Nat → TBlocks rs sig
  | _, .nil, _, _ => .nil
  | _, .cons (ts := ts) b bs, nv, nl =>
    .cons (toTFlat (b (Tup.levels ts nv)) (nv + ts.length) nl) (toTBlocks bs nv nl)
end

/-- Direct `List` indexing without `GetElem?` dispatch. -/
def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, n + 1 => listGet? as n

/-- Fast structural decidable equality on `Ty` (avoids derived `DecidableEq` matcher overhead). -/
def tyDecEq (a b : Ty) : Decidable (a = b) :=
  Ty.casesOn (motive := fun a => Decidable (a = b)) a
    (Ty.casesOn (motive := fun b => Decidable (Ty.bool = b)) b
      (isTrue rfl)
      (fun _ => isFalse fun e => nomatch e)
      (fun _ => isFalse fun e => nomatch e)
      (fun _ _ => isFalse fun e => nomatch e))
    (fun m => Ty.casesOn (motive := fun b => Decidable (Ty.bits m = b)) b
      (isFalse fun e => nomatch e)
      (fun n => if h : m = n then isTrue (h ▸ rfl) else isFalse fun e => h (Ty.bits.inj e))
      (fun _ => isFalse fun e => nomatch e)
      (fun _ _ => isFalse fun e => nomatch e))
    (fun f => Ty.casesOn (motive := fun b => Decidable (Ty.float f = b)) b
      (isFalse fun e => nomatch e)
      (fun _ => isFalse fun e => nomatch e)
      (fun g => if h : f = g then isTrue (h ▸ rfl) else isFalse fun e => h (Ty.float.inj e))
      (fun _ _ => isFalse fun e => nomatch e))
    (fun a1 b1 => Ty.casesOn (motive := fun b => Decidable (Ty.pair a1 b1 = b)) b
      (isFalse fun e => nomatch e)
      (fun _ => isFalse fun e => nomatch e)
      (fun _ => isFalse fun e => nomatch e)
      (fun a2 b2 =>
        match tyDecEq a1 a2, tyDecEq b1 b2 with
        | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
        | isFalse h, _ => isFalse fun e => h (Ty.pair.inj e).1
        | _, isFalse h => isFalse fun e => h (Ty.pair.inj e).2))
termination_by structural a

/-- Structural decidable equality on `List Ty`. -/
def listTyDecEq (a b : List Ty) : Decidable (a = b) :=
  List.casesOn (motive := fun a => Decidable (a = b)) a
    (List.casesOn (motive := fun b => Decidable ([] = b)) b
      (isTrue rfl) (fun _ _ => isFalse fun e => nomatch e))
    (fun x xs => List.casesOn (motive := fun b => Decidable (x :: xs = b)) b
      (isFalse fun e => nomatch e)
      (fun y ys =>
        match tyDecEq x y, listTyDecEq xs ys with
        | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
        | isFalse h, _ => isFalse fun e => h (List.cons.inj e).1
        | _, isFalse h => isFalse fun e => h (List.cons.inj e).2))
termination_by structural a

/-- Cast a value `f a` to `f b` if `a = b`. -/
def castTy {f : Ty → Type} (a b : Ty) (v : f a) : Option (f b) :=
  Ty.casesOn (motive := fun a => f a → Option (f b)) a
    (fun v => Ty.casesOn (motive := fun b => Option (f b)) b
      (some v) (fun _ => none) (fun _ => none) (fun _ _ => none))
    (fun m v => Ty.casesOn (motive := fun b => Option (f b)) b
      none (fun n => if h : m = n then some (h ▸ v) else none) (fun _ => none) (fun _ _ => none))
    (fun fm v => Ty.casesOn (motive := fun b => Option (f b)) b
      none (fun _ => none) (fun g => if h : fm = g then some (h ▸ v) else none) (fun _ _ => none))
    (fun a1 b1 v => Ty.casesOn (motive := fun b => Option (f b)) b
      none (fun _ => none) (fun _ => none)
      (fun a2 b2 =>
        match tyDecEq a1 a2, tyDecEq b1 b2 with
        | isTrue h1, isTrue h2 => some (h1 ▸ h2 ▸ v)
        | _, _ => none)) v

/-- Cast a label `f a` to `f b` if `a = b`. -/
def castListTy {f : List Ty → Type} (a b : List Ty) (v : f a) : Option (f b) :=
  match listTyDecEq a b with
  | isTrue h => some (h ▸ v)
  | isFalse _ => none

/-- Typed de Bruijn variable lookup in `vs`. -/
def lookupV {V : Ty → Type} (vs : List ((t : Ty) × V t)) (t : Ty) (idx : Nat) : Option (V t) :=
  match listGet? vs idx with
  | some ⟨t', v⟩ => castTy t' t v
  | none => none

/-- Typed de Bruijn label lookup in `ls`. -/
def lookupL {L : List Ty → Type} (ls : List ((ts : List Ty) × L ts)) (ts : List Ty) (idx : Nat) :
    Option (L ts) :=
  match listGet? ls idx with
  | some ⟨ts', l⟩ => castListTy ts' ts l
  | none => none

def denoteArg {V : Ty → Type} (vs : List ((t : Ty) × V t)) {t : Ty} (a : Arg K t) :
    Option (Arg V t) :=
  Arg.casesOn a
    (fun i => match lookupV vs t i with | some v => some (.var v) | none => none)
    (fun c => some (.imm c))

set_option backward.match.sparseCases true in
def denoteArgs {V : Ty → Type} (vs : List ((t : Ty) × V t)) :
    {ts : List Ty} → Tup (Arg K) ts → Option (Tup (Arg V) ts)
  | [], () => some ()
  | _ :: _, (a, as) =>
    match denoteArg vs a, denoteArgs vs as with
    | some a', some as' => some (a', as')
    | _, _ => none

set_option backward.match.sparseCases true in
mutual
/-- Denote `TFlat rs` into `Expr V L rs`; out-of-bounds or type-mismatched indices become `.hlt`. -/
def denote (V : Ty → Type) (L : List Ty → Type) {rs : List Ty} :
    (@& TFlat rs) → List ((t : Ty) × V t) → List ((ts : List Ty) × L ts) → Expr V L rs
  | .let_ op k, vs, ls =>
    match denoteArgs vs op.args with
    | some args' => .let_ ⟨op.code, args'⟩ fun xs => denote V L k (pushTup xs vs) ls
    | none => .hlt
  | .roAddr sym k, vs, ls =>
    .roAddr sym fun p => denote V L k (⟨i64, p⟩ :: vs) ls
  | .fnAddr sym k, vs, ls =>
    .fnAddr sym fun p => denote V L k (⟨i64, p⟩ :: vs) ls
  | .load t a k, vs, ls =>
    match denoteArg vs a with
    | some a' => .load t a' fun v => denote V L k (⟨t, v⟩ :: vs) ls
    | none => .hlt
  | .store v a k, vs, ls =>
    match denoteArg vs v, denoteArg vs a with
    | some v', some a' => .store v' a' (denote V L k vs ls)
    | _, _ => .hlt
  | .call f bs (hint := h) args k, vs, ls =>
    match denoteArgs vs args with
    | some args' =>
      .call f (bs := bs) (hint := h) args' fun xs => denote V L k (pushTup xs vs) ls
    | none => .hlt
  | .callTable tbl bs idx args k, vs, ls =>
    match denoteArg vs idx, denoteArgs vs args with
    | some idx', some args' =>
      .callTable tbl (bs := bs) idx' args' fun xs => denote V L k (pushTup xs vs) ls
    | _, _ => .hlt
  | .callInd fn bs args k, vs, ls =>
    match denoteArg vs fn, denoteArgs vs args with
    | some fn', some args' =>
      .callInd fn' (bs := bs) args' fun xs => denote V L k (pushTup xs vs) ls
    | _, _ => .hlt
  | .stackalloc size align ts body k, vs, ls =>
    .stackalloc size align (ts := ts)
      (fun p d => denote V L body (⟨i64, p⟩ :: vs) [⟨ts, d⟩])
      (fun xs => denote V L k (pushTup xs vs) ls)
  | .jnz c t e, vs, ls =>
    match denoteArg vs c with
    | some c' => .jnz c' (denote V L t vs ls) (denote V L e vs ls)
    | none => .hlt
  | .jump (ts := ts) j args, vs, ls =>
    match lookupL ls ts j, denoteArgs vs args with
    | some j', some args' => .jump j' args'
    | _, _ => .hlt
  | .ret vs', vs, _ =>
    match denoteArgs vs vs' with
    | some vs'' => .ret vs''
    | none => .hlt
  | .exit f args, vs, _ =>
    match denoteArgs vs args with
    | some args' => .exit f args'
    | none => .hlt
  | .hlt, _, _ => .hlt
  | .group (sig := sig) bodies k, vs, ls =>
    .group (sig := sig)
      (fun Js => denoteB V L bodies vs (pushTup Js ls))
      (fun Js => denote V L k vs (pushTup Js ls))

/-- Denote `TBlocks rs sig` into `Blocks V L rs sig`. -/
def denoteB (V : Ty → Type) (L : List Ty → Type) {rs : List Ty} :
    {sig : List (List Ty)} → (@& TBlocks rs sig) → List ((t : Ty) × V t) →
    List ((ts : List Ty) × L ts) → Blocks V L rs sig
  | _, .nil, _, _ => .nil
  | _, .cons b bs, vs, ls =>
    .cons (fun xs => denote V L b (pushTup xs vs) ls) (denoteB V L bs vs ls)
end

/-- Computable check that an operand's de Bruijn index is in bounds at type `t`. -/
def checkArg (Γ : List Ty) (t : Ty) (a : Arg K t) : Bool :=
  Arg.casesOn a
    (fun i =>
      match listGet? Γ i with
      | some t' => match tyDecEq t' t with | isTrue _ => true | isFalse _ => false
      | none => false)
    (fun _ => true)

/-- Computable check for a tuple of operands. -/
def checkArgs (Γ : List Ty) : {ts : List Ty} → Tup (Arg K) ts → Bool
  | [], () => true
  | t :: _, (a, as) => checkArg Γ t a && checkArgs Γ as

mutual
/-- Total computable scope/type checker for `TFlat rs` under value context `Γ` and label
context `Δ`. -/
def TFlat.wfCheck {rs : List Ty} (Γ : List Ty) (Δ : List (List Ty)) : (@& TFlat rs) → Bool
  | .let_ (ts := ts) op k => checkArgs Γ op.args && k.wfCheck (pushTypes ts Γ) Δ
  | .roAddr _ k => k.wfCheck (i64 :: Γ) Δ
  | .fnAddr _ k => k.wfCheck (i64 :: Γ) Δ
  | .load t a k => checkArg Γ i64 a && k.wfCheck (t :: Γ) Δ
  | .store (t := t) v a k => checkArg Γ t v && checkArg Γ i64 a && k.wfCheck Γ Δ
  | .call _ bs args k _ => checkArgs Γ args && k.wfCheck (pushTypes bs Γ) Δ
  | .callTable _ bs idx args k =>
    checkArg Γ i32 idx && checkArgs Γ args && k.wfCheck (pushTypes bs Γ) Δ
  | .callInd fn bs args k =>
    checkArg Γ i64 fn && checkArgs Γ args && k.wfCheck (pushTypes bs Γ) Δ
  | .stackalloc _ _ ts body k =>
    body.wfCheck (i64 :: Γ) [ts] && k.wfCheck (pushTypes ts Γ) Δ
  | .jnz c t e => checkArg Γ .bool c && t.wfCheck Γ Δ && e.wfCheck Γ Δ
  | .jump (ts := ts) j args =>
    (match listGet? Δ j with
     | some ts' => match listTyDecEq ts' ts with | isTrue _ => true | isFalse _ => false
     | none => false) && checkArgs Γ args
  | .ret vs => checkArgs Γ vs
  | .exit _ args => checkArgs Γ args
  | .hlt => true
  | .group (sig := sig) bodies k =>
    let Δ' := pushTypes sig Δ
    bodies.wfCheck Γ Δ' && k.wfCheck Γ Δ'

/-- Total computable scope/type checker for `TBlocks rs sig`. -/
def TBlocks.wfCheck {rs : List Ty} (Γ : List Ty) (Δ : List (List Ty)) :
    {sig : List (List Ty)} → (@& TBlocks rs sig) → Bool
  | _, .nil => true
  | _, .cons (ts := ts) b bs => b.wfCheck (pushTypes ts Γ) Δ && bs.wfCheck Γ Δ
end

mutual
/-- True iff `TFlat rs` contains no explicit `.hlt` node. -/
def TFlat.noHlt {rs : List Ty} (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun _ k => k.noHlt) (fun _ k => k.noHlt) (fun _ k => k.noHlt)
    (fun _ _ k => k.noHlt) (fun _ _ k => k.noHlt) (fun _ {_} _ _ k _ => k.noHlt)
    (fun _ {_} _ _ _ k => k.noHlt) (fun _ {_} _ _ k => k.noHlt)
    (fun _ _ _ body k => body.noHlt && k.noHlt)
    (fun _ t e => t.noHlt && e.noHlt)
    (fun _ _ => true) (fun _ => true) (fun _ {_} _ => true) false
    (fun bodies k => bodies.noHlt && k.noHlt)
termination_by structural tf

/-- True iff `TBlocks rs sig` contains no explicit `.hlt` node. -/
def TBlocks.noHlt {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig) : Bool :=
  TBlocks.casesOn (motive_2 := fun _ _ => Bool) tb true fun b bs => b.noHlt && bs.noHlt
termination_by structural tb
end

/-- Reify a closed function `f` into its first-order de Bruijn `TFlat` representation. -/
def reifyFunc {as rs : List Ty} (f : Func as rs) : TFlat rs :=
  toTFlat (f K KL (Tup.levels as 0)) as.length 0

/-- Denote a first-order `TFlat` term back into a closed PHOAS `Func`. -/
def denoteFunc {as rs : List Ty} (tf : TFlat rs) : Func as rs :=
  fun V L xs => denote V L tf (pushTup xs []) []

/-- Reification-denotation round-trip flattening nested PHOAS closures into canonical AST form. -/
def Func.renorm {as rs : List Ty} (f : Func as rs) : Func as rs :=
  denoteFunc (reifyFunc f)

/-- Total computable reification + scope/type check for a closed `Func as rs`.
This cross-checks `toTFlat`'s de Bruijn index arithmetic against `TFlat.wfCheck` (ensuring
no out-of-scope or type-mismatched variable/label index collapses to `.hlt` under `denote`,
as proved by `Func.denote_noHlt_of_check`); it is NOT a theorem bridge to `Func.Wf`, which
holds unconditionally by parametricity for any reified term (`Func.wf_of_reify`). -/
def Func.checkTFlat {as rs : List Ty} (f : Func as rs) : Bool :=
  (reifyFunc f).wfCheck (pushTypes as []) []

/-- First-order closed function payload carrying a `TFlat` body (`Type 0`). -/
structure TFlatFn where
  name : Sym
  as : List Ty
  rs : List Ty
  body : TFlat rs

/-- Default inhabited instance for `TFlatFn` container operations. -/
instance : Inhabited TFlatFn where
  default := ⟨"", [], [], .hlt⟩

/-- Denote a first-order `TFlatFn` back into a PHOAS `Fn`. -/
def TFlatFn.toFn (f : TFlatFn) : Fn :=
  ⟨f.name, f.as, f.rs, denoteFunc f.body⟩

/-- Scope-check `f.body` under parameter context `pushTypes f.as []`. -/
def TFlatFn.wfCheck (f : TFlatFn) : Bool :=
  f.body.wfCheck (pushTypes f.as []) []

end LeanQbe.T
