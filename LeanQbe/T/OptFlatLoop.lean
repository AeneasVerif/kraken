module

public import LeanQbe.T.FlatDirect
public import LeanQbe.T.OptFlatPlanKit
public import LeanQbe.T.Licm
public import LeanQbe.T.LoopRotate

/-!
# Native `TFlat` Loop Optimizations (`OptFlatLoop`)

Direct `TFlat rs → TFlat rs` implementations of `Func.licm` (`OptFlatLoop.licmFlat`) and
re-exports of `TFlat`-canonical `LoopRotate.loopRotateFlat` (`OptFlatLoop.loopRotateFlat`):

* `OptFlatLoop.licmFlat`: two-stage pure-total LICM (`licmPureFlat`), read-only loop load hoisting
  and forwarding (`roSweepFlat`), and follow-up `licmPureFlat` when loads move.
* `OptFlatLoop.loopRotateFlat`: delegates directly to `LoopRotate.loopRotateFlat`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T
namespace OptFlatLoop

open OptFlatPlanKit

/-! ## 1. Native `TFlat` Loop-Invariant Code Motion (`licmFlat`) -/

/-- Result of emitting a validated prefix of hoisted pure-total `.let_` bindings on `TFlat`. -/
structure HoistEmitRes (rs : List Ty) where
  wrap : TFlat rs → TFlat rs
  next : Nat
  env : VEnv K
  tbl : GvnTbl K
  outDepth : Nat

/-- Emit a validated prefix of hoisted pure-total `.let_` bindings before a `.group`, extending
`next`, `env`, `tbl`, and `outDepth`. Matches `emitHoists` on `(K, KL)`. -/
def emitHoistsFlat {rs : List Ty} :
    List HoistOp → Nat → VEnv K → GvnTbl K → Nat → HoistEmitRes rs
  | [], next, env, tbl, outD => ⟨id, next, env, tbl, outD⟩
  | h :: rest, next, env, tbl, outD =>
    if h.code.isLicmPure then
      match tbl.find h.sig h.ts h.code h.args with
      | some _ => emitHoistsFlat rest next env tbl outD
      | none =>
        match resolveArgs env h.args with
        | some vArgs =>
          let xs := Tup.levels h.ts outD
          let gs := freshGVals h.ts xs next
          let env' := envInsertTup env next xs
          let tbl' := tbl.insert h.sig h.ts h.code h.args gs
          let r := emitHoistsFlat rest (next + h.ts.length) env' tbl' (outD + h.ts.length)
          ⟨fun tail => .let_ ⟨h.code, idxArgs outD vArgs⟩ (r.wrap tail),
            r.next, r.env, r.tbl, r.outDepth⟩
        | none => emitHoistsFlat rest next env tbl outD
    else
      emitHoistsFlat rest next env tbl outD

mutual
/-- Native `TFlat` LICM sweep matching `licmSweep` on `(GVal K, KL)`. -/
def licmSweepFlat {rs : List Ty} (next : Nat) (env : VEnv K) (tbl : GvnTbl K)
    (plan : HoistPlan) :
    TFlat rs → Nat → Trie ((t : Ty) × GVal K t) → Nat → TFlat rs
  | .let_ (ts := ts) op k, inD, inE, outD =>
    let kPlan := match plan with | .node1 p => p | _ => .leaf
    let gArgs := resolveEnvArgs inD inE op.args
    let kArgs := tupGKey gArgs
    match tbl.find op.sig ts op.code kArgs with
    | some cached =>
      licmSweepFlat next env tbl kPlan k (inD + ts.length) (insertTupEnv inD inE cached) outD
    | none =>
      let xs := Tup.levels ts outD
      let gs := freshGVals ts xs next
      .let_ ⟨op.code, idxArgs outD (tupGOut gArgs)⟩
        (licmSweepFlat (next + ts.length) (envInsertTup env next xs) tbl kPlan k
          (inD + ts.length) (insertTupEnv inD inE gs) (outD + ts.length))
  | .roAddr sym k, inD, inE, outD =>
    let kPlan := match plan with | .node1 p => p | _ => .leaf
    .roAddr sym
      (licmSweepFlat (next + 1) (env.insert next ⟨i64, outD⟩) tbl kPlan k
        (inD + 1) (inE.insert inD ⟨i64, (outD, next)⟩) (outD + 1))
  | .fnAddr sym k, inD, inE, outD =>
    let kPlan := match plan with | .node1 p => p | _ => .leaf
    .fnAddr sym
      (licmSweepFlat (next + 1) (env.insert next ⟨i64, outD⟩) tbl kPlan k
        (inD + 1) (inE.insert inD ⟨i64, (outD, next)⟩) (outD + 1))
  | .load t a k, inD, inE, outD =>
    let kPlan := match plan with | .node1 p => p | _ => .leaf
    let a' := (resolveEnvArg inD inE a).gout
    .load t (idxArg outD a')
      (licmSweepFlat (next + 1) (env.insert next ⟨t, outD⟩) tbl kPlan k
        (inD + 1) (inE.insert inD ⟨t, (outD, next)⟩) (outD + 1))
  | .store v a k, inD, inE, outD =>
    let kPlan := match plan with | .node1 p => p | _ => .leaf
    let v' := (resolveEnvArg inD inE v).gout
    let a' := (resolveEnvArg inD inE a).gout
    .store (idxArg outD v') (idxArg outD a') (licmSweepFlat next env tbl kPlan k inD inE outD)
  | .call f bs (hint := h) args k, inD, inE, outD =>
    let kPlan := match plan with | .node1 p => p | _ => .leaf
    let args' := tupGOut (resolveEnvArgs inD inE args)
    let xs := Tup.levels bs outD
    let gs := freshGVals bs xs next
    .call f bs (hint := h) (idxArgs outD args')
      (licmSweepFlat (next + bs.length) (envInsertTup env next xs) tbl kPlan k
        (inD + bs.length) (insertTupEnv inD inE gs) (outD + bs.length))
  | .callTable ctbl bs idx args k, inD, inE, outD =>
    let kPlan := match plan with | .node1 p => p | _ => .leaf
    let idx' := (resolveEnvArg inD inE idx).gout
    let args' := tupGOut (resolveEnvArgs inD inE args)
    let xs := Tup.levels bs outD
    let gs := freshGVals bs xs next
    .callTable ctbl bs (idxArg outD idx') (idxArgs outD args')
      (licmSweepFlat (next + bs.length) (envInsertTup env next xs) tbl kPlan k
        (inD + bs.length) (insertTupEnv inD inE gs) (outD + bs.length))
  | .callInd fn bs args k, inD, inE, outD =>
    let kPlan := match plan with | .node1 p => p | _ => .leaf
    let fn' := (resolveEnvArg inD inE fn).gout
    let args' := tupGOut (resolveEnvArgs inD inE args)
    let xs := Tup.levels bs outD
    let gs := freshGVals bs xs next
    .callInd (idxArg outD fn') bs (idxArgs outD args')
      (licmSweepFlat (next + bs.length) (envInsertTup env next xs) tbl kPlan k
        (inD + bs.length) (insertTupEnv inD inE gs) (outD + bs.length))
  | .jnz c t e, inD, inE, outD =>
    let (pt, pe) := match plan with | .node2 pt pe => (pt, pe) | _ => (.leaf, .leaf)
    let c' := (resolveEnvArg inD inE c).gout
    .jnz (idxArg outD c')
      (licmSweepFlat next env tbl pt t inD inE outD)
      (licmSweepFlat next env tbl pe e inD inE outD)
  | .jump j args, inD, inE, outD =>
    .jump j (idxArgs outD (tupGOut (resolveEnvArgs inD inE args)))
  | .ret vs, inD, inE, outD =>
    .ret (idxArgs outD (tupGOut (resolveEnvArgs inD inE vs)))
  | .exit f args, inD, inE, outD =>
    .exit f (idxArgs outD (tupGOut (resolveEnvArgs inD inE args)))
  | .hlt, _, _, _ => .hlt
  | .group bodies k, inD, inE, outD =>
    let (hoists, bsPlan, kPlan) := match plan with
      | .groupNode hs bsP kP => (hs, bsP, kP)
      | _ => ([], .nil, .leaf)
    let r := emitHoistsFlat hoists next env tbl outD
    r.wrap (.group
      (licmSweepBFlat r.next r.env r.tbl bsPlan bodies inD inE r.outDepth)
      (licmSweepFlat r.next r.env r.tbl kPlan k inD inE r.outDepth))
  | .stackalloc size align ts body k, inD, inE, outD =>
    let (pb, pk) := match plan with | .node2 pb pk => (pb, pk) | _ => (.leaf, .leaf)
    let xs := Tup.levels ts outD
    let gs := freshGVals ts xs next
    .stackalloc size align ts
      (licmSweepFlat (next + 1) (env.insert next ⟨i64, outD⟩) tbl pb body
        (inD + 1) (inE.insert inD ⟨i64, (outD, next)⟩) (outD + 1))
      (licmSweepFlat (next + ts.length) (envInsertTup env next xs) tbl pk k
        (inD + ts.length) (insertTupEnv inD inE gs) (outD + ts.length))

/-- Block-list companion of `licmSweepFlat`. -/
def licmSweepBFlat {rs : List Ty} (next : Nat) (env : VEnv K) (tbl : GvnTbl K)
    (bsPlan : HoistBlocks) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → Trie ((t : Ty) × GVal K t) → Nat →
    TBlocks rs sig
  | _, .nil, _, _, _ => .nil
  | _, .cons (ts := ts) b bs, inD, inE, outD =>
    let (ph, pt) := match bsPlan with | .cons ph pt => (ph, pt) | _ => (.leaf, .nil)
    let xs := Tup.levels ts outD
    let gs := freshGVals ts xs next
    .cons
      (licmSweepFlat (next + ts.length) (envInsertTup env next xs) tbl ph b
        (inD + ts.length) (insertTupEnv inD inE gs) (outD + ts.length))
      (licmSweepBFlat next env tbl pt bs inD inE outD)
end

/-- Native `TFlat` pure Loop-Invariant Code Motion matching `reifyFunc (Func.licmPure ...)`. -/
def licmPureFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  let plan := Licm.buildHoistPlan as.length tf
  if plan.hasHoists then
    let xs := Tup.levels as 0
    licmSweepFlat as.length (insertTupEnv 0 .empty xs) .empty plan tf
      as.length (initEnv (fun x next => (x, next)) as) as.length
  else tf

/-- Result of emitting hoisted `.load`s before a clean `.group` on `TFlat`. -/
structure RoEmitRes (rs : List Ty) where
  wrap : TFlat rs → TFlat rs
  next : Nat
  env : VEnv K
  outDepth : Nat

/-- Emit hoisted `.load`s before a clean `.group` on `TFlat`, matching `emitRoHoists`. -/
def emitRoHoistsFlat {rs : List Ty} :
    List HoistLoad → Nat → VEnv K → Nat → RoEmitRes rs
  | [], next, env, outD => ⟨id, next, env, outD⟩
  | h :: rest, next, env, outD =>
    match resolveArg env h.addr with
    | some va =>
      let r := emitRoHoistsFlat rest (next + 1) (env.insert next ⟨h.ty, outD⟩) (outD + 1)
      ⟨fun tail => .load h.ty (idxArg outD va) (r.wrap tail), r.next, r.env, r.outDepth⟩
    | none => emitRoHoistsFlat rest next env outD

mutual
/-- Native `TFlat` read-only loop load hoisting and dominating load forwarding sweep matching
`roSweep` on `(K, KL)`. -/
def roSweepFlat {rs : List Ty} (next : Nat) (env : VEnv K) (plan : RoPlan) :
    TFlat rs → Nat → Trie ((t : Ty) × K t) → Nat → TFlat rs
  | .let_ (ts := ts) op k, inD, inE, outD =>
    let kPlan := match plan with | .node1 p => p | _ => .leaf
    let args' := resolveEnvArgs inD inE op.args
    let xs := Tup.levels ts outD
    .let_ ⟨op.code, idxArgs outD args'⟩
      (roSweepFlat (next + ts.length) (envInsertTup env next xs) kPlan k
        (inD + ts.length) (insertTupEnv inD inE xs) (outD + ts.length))
  | .roAddr sym k, inD, inE, outD =>
    let kPlan := match plan with | .node1 p => p | _ => .leaf
    .roAddr sym
      (roSweepFlat (next + 1) (env.insert next ⟨i64, outD⟩) kPlan k
        (inD + 1) (inE.insert inD ⟨i64, outD⟩) (outD + 1))
  | .fnAddr sym k, inD, inE, outD =>
    let kPlan := match plan with | .node1 p => p | _ => .leaf
    .fnAddr sym
      (roSweepFlat (next + 1) (env.insert next ⟨i64, outD⟩) kPlan k
        (inD + 1) (inE.insert inD ⟨i64, outD⟩) (outD + 1))
  | .load t a k, inD, inE, outD =>
    let a' := resolveEnvArg inD inE a
    match plan with
    | .fwdLoad lvl kPlan =>
      match env.find? lvl with
      | some ⟨t', v⟩ =>
        if h : t' = t then
          roSweepFlat next env kPlan k (inD + 1) (inE.insert inD ⟨t, h ▸ v⟩) outD
        else
          .load t (idxArg outD a')
            (roSweepFlat (next + 1) (env.insert next ⟨t, outD⟩) kPlan k
              (inD + 1) (inE.insert inD ⟨t, outD⟩) (outD + 1))
      | none =>
        .load t (idxArg outD a')
          (roSweepFlat (next + 1) (env.insert next ⟨t, outD⟩) kPlan k
            (inD + 1) (inE.insert inD ⟨t, outD⟩) (outD + 1))
    | _ =>
      let kPlan := match plan with | .node1 p => p | _ => .leaf
      .load t (idxArg outD a')
        (roSweepFlat (next + 1) (env.insert next ⟨t, outD⟩) kPlan k
          (inD + 1) (inE.insert inD ⟨t, outD⟩) (outD + 1))
  | .store v a k, inD, inE, outD =>
    let kPlan := match plan with | .node1 p => p | _ => .leaf
    let v' := resolveEnvArg inD inE v
    let a' := resolveEnvArg inD inE a
    .store (idxArg outD v') (idxArg outD a') (roSweepFlat next env kPlan k inD inE outD)
  | .call f bs (hint := h) args k, inD, inE, outD =>
    let kPlan := match plan with | .node1 p => p | _ => .leaf
    let args' := resolveEnvArgs inD inE args
    let xs := Tup.levels bs outD
    .call f bs (hint := h) (idxArgs outD args')
      (roSweepFlat (next + bs.length) (envInsertTup env next xs) kPlan k
        (inD + bs.length) (insertTupEnv inD inE xs) (outD + bs.length))
  | .callTable ctbl bs idx args k, inD, inE, outD =>
    let kPlan := match plan with | .node1 p => p | _ => .leaf
    let idx' := resolveEnvArg inD inE idx
    let args' := resolveEnvArgs inD inE args
    let xs := Tup.levels bs outD
    .callTable ctbl bs (idxArg outD idx') (idxArgs outD args')
      (roSweepFlat (next + bs.length) (envInsertTup env next xs) kPlan k
        (inD + bs.length) (insertTupEnv inD inE xs) (outD + bs.length))
  | .callInd fn bs args k, inD, inE, outD =>
    let kPlan := match plan with | .node1 p => p | _ => .leaf
    let fn' := resolveEnvArg inD inE fn
    let args' := resolveEnvArgs inD inE args
    let xs := Tup.levels bs outD
    .callInd (idxArg outD fn') bs (idxArgs outD args')
      (roSweepFlat (next + bs.length) (envInsertTup env next xs) kPlan k
        (inD + bs.length) (insertTupEnv inD inE xs) (outD + bs.length))
  | .jnz c t e, inD, inE, outD =>
    let (tPlan, ePlan) := match plan with | .node2 tp ep => (tp, ep) | _ => (.leaf, .leaf)
    let c' := resolveEnvArg inD inE c
    .jnz (idxArg outD c')
      (roSweepFlat next env tPlan t inD inE outD)
      (roSweepFlat next env ePlan e inD inE outD)
  | .jump j args, inD, inE, outD =>
    .jump j (idxArgs outD (resolveEnvArgs inD inE args))
  | .ret vs, inD, inE, outD =>
    .ret (idxArgs outD (resolveEnvArgs inD inE vs))
  | .exit f args, inD, inE, outD =>
    .exit f (idxArgs outD (resolveEnvArgs inD inE args))
  | .hlt, _, _, _ => .hlt
  | .group bodies k, inD, inE, outD =>
    let (hoists, bsPlan, kPlan) := match plan with
      | .groupNode hs bsP kP => (hs, bsP, kP)
      | _ => ([], .nil, .leaf)
    let r := emitRoHoistsFlat hoists next env outD
    r.wrap (.group
      (roSweepBFlat r.next r.env bsPlan bodies inD inE r.outDepth)
      (roSweepFlat r.next r.env kPlan k inD inE r.outDepth))
  | .stackalloc size align ts body k, inD, inE, outD =>
    let (pb, pk) := match plan with | .node2 pb pk => (pb, pk) | _ => (.leaf, .leaf)
    let xs := Tup.levels ts outD
    .stackalloc size align ts
      (roSweepFlat (next + 1) (env.insert next ⟨i64, outD⟩) pb body
        (inD + 1) (inE.insert inD ⟨i64, outD⟩) (outD + 1))
      (roSweepFlat (next + ts.length) (envInsertTup env next xs) pk k
        (inD + ts.length) (insertTupEnv inD inE xs) (outD + ts.length))

/-- Block-list companion of `roSweepFlat`. -/
def roSweepBFlat {rs : List Ty} (next : Nat) (env : VEnv K) (plan : RoBlocks) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → Trie ((t : Ty) × K t) → Nat → TBlocks rs sig
  | _, .nil, _, _, _ => .nil
  | _, .cons (ts := ts) b bs, inD, inE, outD =>
    let (hdP, tlP) := match plan with | .cons hd tl => (hd, tl) | _ => (.leaf, .nil)
    let xs := Tup.levels ts outD
    .cons
      (roSweepFlat (next + ts.length) (envInsertTup env next xs) hdP b
        (inD + ts.length) (insertTupEnv inD inE xs) (outD + ts.length))
      (roSweepBFlat next env tlP bs inD inE outD)
end

/-- Direct `TFlat` Loop-Invariant Code Motion matching `reifyFunc (Func.licm (denoteFunc tf))`. -/
def licmFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  let tf1 := licmPureFlat as tf
  let plan := Licm.buildRoPlan as.length tf1
  if plan.hasChanges then
    let initE := insertTupEnv 0 .empty (Tup.levels as 0)
    let tf2 := roSweepFlat as.length initE plan tf1 as.length initE as.length
    licmPureFlat as tf2
  else tf1

/-- `TFlatFn` wrapper for `licmFlat`. -/
def licmFlatFn (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, licmFlat f.as f.body⟩

/-! ## 2. Native `TFlat` CFG Loop Rotation (`loopRotateFlat`) -/

/-- Native `TFlat` loop rotation delegating directly to `LoopRotate.loopRotateFlat`. -/
def loopRotateFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (cfg : LoopRotate.RotConfig := LoopRotate.defaultRotConfig) : TFlat rs :=
  LoopRotate.loopRotateFlat as tf cfg

/-- `TFlatFn` wrapper for `loopRotateFlat`. -/
def loopRotateFlatFn (f : TFlatFn)
    (cfg : LoopRotate.RotConfig := LoopRotate.defaultRotConfig) : TFlatFn :=
  LoopRotate.loopRotateFlatFn f cfg

end OptFlatLoop
end LeanQbe.T
