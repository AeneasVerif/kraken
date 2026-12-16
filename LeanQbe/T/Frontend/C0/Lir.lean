/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import LeanQbe.T.Flat

/-!
# Named-SSA Lowered IR (`LVar`, `LArg`, `LOp`, `LExpr`) & Pure `TFlat` Bridge (`Frontend.C0.Lir`)

Minimal, proof-free, zero-`Std.Data.{HashMap,HashSet}`, zero-`Parser`/`Layout`/`Elab` leaf hosting
the named-SSA IR shared by `Frontend.C0` and `LeanLCNF` (`LVar`, `LArg`, `LOp`, `LExpr`) together
with the pure scope-checking `LExpr → TFlat` bridge (`LFlatCtx`, `toFlatArg`, `toFlatArgs`,
`lExprToTFlat`, `lBlocksToTBlocks`, `TFlatFn`, `tflatFnsToFns`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0

open LeanQbe.T

section LirTypes

set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

public section

structure LVar : Type where
  id : Nat
  name : String
  ty : Ty

inductive LArg : Type
  | var (id : Nat) (ty : Ty)
  | imm (t : Ty) (v : Val t)

def LArg.ty : LArg → Ty
  | .var _ t => t
  | .imm t _ => t

structure LOp : Type where
  rs : List Ty
  sig : List Ty
  code : OpCode sig rs
  args : List LArg

inductive LExpr : Type
  | let_ (op : LOp) (binders : List LVar) (k : LExpr)
  | load (t : Ty) (addr : LArg) (binder : LVar) (k : LExpr)
  | store (t : Ty) (val addr : LArg) (k : LExpr)
  | call (f : Sym) (as bs : List Ty) (args : List LArg) (binders : List LVar) (k : LExpr)
  | jnz (c : LArg) (t e : LExpr)
  | jump (lblId : Nat) (ts : List Ty) (args : List LArg)
  | ret (rs : List Ty) (args : List LArg)
  | exit (f : Sym) (as : List Ty) (args : List LArg)
  | hlt
  | group (blocks : List (Nat × List LVar × LExpr)) (k : LExpr)
  | callTable (tbl : CallTable) (as bs : List Ty) (idx : LArg) (args : List LArg)
      (binders : List LVar) (k : LExpr)
  | roAddr (sym : Sym) (binder : LVar) (k : LExpr)
  | fnAddr (sym : Sym) (binder : LVar) (k : LExpr)
  | callInd (as bs : List Ty) (fp : LArg) (args : List LArg) (binders : List LVar) (k : LExpr)
  | stackalloc (size align : Nat) (ptr : LVar) (doneLbl : Nat) (outs : List LVar)
      (body : LExpr) (k : LExpr)

end

end LirTypes

@[expose] public section

/-- De Bruijn context mapping C0 `LVar` / label IDs to `TFlat` levels and types. -/
structure LFlatCtx where
  vdepth : Nat := 0
  ldepth : Nat := 0
  vars : List (Nat × Nat × Ty) := []
  lbls : List (Nat × Nat × List Ty) := []

/-- Push a single lowered variable onto `LFlatCtx`. -/
def LFlatCtx.pushVar (c : LFlatCtx) (lv : LVar) : LFlatCtx :=
  { c with vdepth := c.vdepth + 1, vars := (lv.id, c.vdepth, lv.ty) :: c.vars }

/-- Push a list of lowered variables in order onto `LFlatCtx`. -/
def LFlatCtx.pushVars (c : LFlatCtx) (lvs : List LVar) : LFlatCtx :=
  lvs.foldl LFlatCtx.pushVar c

/-- Push a join/loop label and its parameter signature onto `LFlatCtx`. -/
def LFlatCtx.pushLbl (c : LFlatCtx) (lid : Nat) (ts : List Ty) : LFlatCtx :=
  { c with ldepth := c.ldepth + 1, lbls := (lid, c.ldepth, ts) :: c.lbls }

/-- Resolve a lowered variable ID to a `TFlat` de Bruijn `Arg K t`. -/
def LFlatCtx.lookupVar (c : LFlatCtx) (id : Nat) (t : Ty) : Except String (Arg K t) :=
  match c.vars.find? (fun p => p.1 == id) with
  | some (_, lvl, t') =>
    if _ : t' = t then pure (.var (c.vdepth - 1 - lvl))
    else throw s!"LFlatCtx: variable {id} type mismatch"
  | none => throw s!"LFlatCtx: unbound variable {id}"

/-- Resolve a lowered label ID to a `TFlat` de Bruijn label index. -/
def LFlatCtx.lookupLbl (c : LFlatCtx) (lid : Nat) (ts : List Ty) : Except String Nat :=
  match c.lbls.find? (fun p => p.1 == lid) with
  | some (_, lvl, ts') =>
    if ts' == ts then pure (c.ldepth - 1 - lvl)
    else throw s!"LFlatCtx: label {lid} signature mismatch"
  | none => throw s!"LFlatCtx: unbound label {lid}"

/-- Lower an `LArg` at expected type `t` into a `TFlat` `Arg K t`. -/
def toFlatArg (c : LFlatCtx) (t : Ty) : LArg → Except String (Arg K t)
  | .var id t' => if t' == t then c.lookupVar id t else throw s!"toFlatArg: var {id} ty"
  | .imm t' v => if h : t' = t then pure (.imm (h ▸ v)) else throw "toFlatArg: imm ty"

/-- Lower a list of `LArg`s matching signature `ts` into a `Tup (Arg K) ts`. -/
def toFlatArgs (c : LFlatCtx) : (ts : List Ty) → List LArg → Except String (Tup (Arg K) ts)
  | [], [] => pure ()
  | t :: ts, a :: as => do pure (← toFlatArg c t a, ← toFlatArgs c ts as)
  | _, _ => throw "toFlatArgs: arity mismatch"

mutual
/-- Convert a lowered C0 `LExpr` into a scope-checked `TFlat rs`. -/
def lExprToTFlat (c : LFlatCtx) (rs : List Ty) : LExpr → Except String (TFlat rs)
  | .let_ op binders k => do
    let args ← toFlatArgs c op.sig op.args
    pure (.let_ ⟨op.code, args⟩ (← lExprToTFlat (c.pushVars binders) rs k))
  | .roAddr sym binder k => do
    if binder.ty == i64 then
      pure (.roAddr sym (← lExprToTFlat (c.pushVar binder) rs k))
    else throw s!"lExprToTFlat: roAddr binder {binder.id} must have type i64"
  | .fnAddr sym binder k => do
    if binder.ty == i64 then
      pure (.fnAddr sym (← lExprToTFlat (c.pushVar binder) rs k))
    else throw s!"lExprToTFlat: fnAddr binder {binder.id} must have type i64"
  | .callInd as bs fp args binders k => do
    let ffp ← toFlatArg c i64 fp
    let fargs ← toFlatArgs c as args
    pure (.callInd ffp bs fargs (← lExprToTFlat (c.pushVars binders) rs k))
  | .load t addr binder k => do
    pure (.load t (← toFlatArg c i64 addr) (← lExprToTFlat (c.pushVar binder) rs k))
  | .store t val addr k => do
    pure (.store (← toFlatArg c t val) (← toFlatArg c i64 addr) (← lExprToTFlat c rs k))
  | .call f as bs args binders k => do
    let fargs ← toFlatArgs c as args
    pure (.call f bs fargs (← lExprToTFlat (c.pushVars binders) rs k))
  | .jnz cond t e => do
    pure (.jnz (← toFlatArg c .bool cond) (← lExprToTFlat c rs t) (← lExprToTFlat c rs e))
  | .jump lid ts args => do
    pure (.jump (← c.lookupLbl lid ts) (← toFlatArgs c ts args))
  | .ret rs' args => do
    if _ : rs' = rs then pure (.ret (← toFlatArgs c rs args))
    else throw "lExprToTFlat: return signature mismatch"
  | .exit f as args => do pure (.exit f (← toFlatArgs c as args))
  | .hlt => pure .hlt
  | .group blocks k => do
    let c' := blocks.foldl (fun acc (lid, ps, _) => acc.pushLbl lid (ps.map (·.ty))) c
    pure (.group (← lBlocksToTBlocks c' rs blocks) (← lExprToTFlat c' rs k))
  | .callTable tbl as bs idx args binders k => do
    let fidx ← toFlatArg c i32 idx
    let fargs ← toFlatArgs c as args
    pure (.callTable tbl bs fidx fargs (← lExprToTFlat (c.pushVars binders) rs k))
  | .stackalloc size align ptr doneLbl outs body k => do
    if ptr.ty == i64 then
      let ts := outs.map (·.ty)
      let cBody := ({ (c.pushVar ptr) with ldepth := 0, lbls := [] }).pushLbl doneLbl ts
      pure (.stackalloc size align ts
        (← lExprToTFlat cBody rs body)
        (← lExprToTFlat (c.pushVars outs) rs k))
    else throw s!"lExprToTFlat: stackalloc pointer binder {ptr.id} must have type i64"

/-- Convert a list of lowered C0 `group` blocks into `TBlocks`. -/
def lBlocksToTBlocks (c : LFlatCtx) (rs : List Ty) :
    (blks : List (Nat × List LVar × LExpr)) →
    Except String (TBlocks rs (blks.map fun (_, ps, _) => ps.map (·.ty)))
  | [] => pure .nil
  | (_, ps, b) :: rest => do
    pure (.cons (← lExprToTFlat (c.pushVars ps) rs b) (← lBlocksToTBlocks c rs rest))
end

/-- `Type 0` packaged `TFlat` function descriptor for runtime lowering pipelines. -/
structure TFlatFn where
  name : Sym
  as : List Ty
  rs : List Ty
  flat : TFlat rs

/-- Reify `TFlatFn` into a well-formed `LeanQbe.T.Fn`. -/
def TFlatFn.toFn (tf : TFlatFn) : Fn :=
  ⟨tf.name, tf.as, tf.rs, denoteFunc tf.flat⟩

/-- Convert `Frontend.C0.TFlatFn` into core `LeanQbe.T.TFlatFn` (preserving `.toFn` by `rfl`). -/
def TFlatFn.toCoreFlat (tf : TFlatFn) : LeanQbe.T.TFlatFn :=
  ⟨tf.name, tf.as, tf.rs, tf.flat⟩

/-- Convert a list of `TFlatFn`s into reified PHOAS `Fn`s. -/
def tflatFnsToFns (tfs : List TFlatFn) : List Fn :=
  tfs.map TFlatFn.toFn

end

end LeanQbe.T.Frontend.C0
