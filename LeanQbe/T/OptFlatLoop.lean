module

public import LeanQbe.T.FlatDirect
public import LeanQbe.T.OptFlatPlanKit
public import LeanQbe.T.Licm
public import LeanQbe.T.LoopRotate

/-!
# Native `TFlat` Loop Optimizations (`OptFlatLoop`)

Direct `TFlat rs → TFlat rs` implementations of `Func.licm` (`OptFlatLoop.licmFlat`) and
re-exports of `TFlat`-canonical `LoopRotate.loopRotateFlat` (`OptFlatLoop.loopRotateFlat`):

* `LoopSweepSpec` / `LoopSweepSpec.run` / `LoopSweepSpec.runB`: unified plan-guided `(W, KL)`
  forward sweep factoring the shared `TFlat`/`TBlocks` traversal of `licmSweepFlat` and
  `roSweepFlat`.
* `OptFlatLoop.licmFlat`: two-stage pure-total LICM (`licmPureFlat`), read-only loop load hoisting
  and forwarding (`roSweepFlat`), and follow-up `licmPureFlat` when loads move.
* `OptFlatLoop.loopRotateFlat`: delegates directly to `LoopRotate.loopRotateFlat`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T
namespace OptFlatLoop

open OptFlatPlanKit

/-! ## 1. Shared Plan-Guided `TFlat` Loop Sweep (`LoopSweepSpec`) -/

/-- Specification of a plan-guided `(W, KL)` forward sweep over `TFlat`/`TBlocks` that threads
`(next, env, extra, plan)` through binders and emits optional prefixes before `.group`. -/
structure LoopSweepSpec (W : Ty → Type) (Plan PlanB Extra : Type) where
  argOut : {t : Ty} → Arg W t → Arg K t
  mkOne : Nat → Nat → (t : Ty) → W t
  mkTup : Nat → Nat → (ts : List Ty) → Tup W ts
  plan1 : Plan → Plan
  planLoad : Plan → Plan := plan1
  plan2 : Plan → Plan × Plan
  planCons : PlanB → Plan × PlanB
  onLet : Extra → {ts : List Ty} → Op W ts → Option (Tup W ts)
  onLoad : VEnv K → Plan → (t : Ty) → Option (W t)
  onGroup : {rs : List Ty} → Nat → VEnv K → Extra → Plan → Nat →
    (TFlat rs → TFlat rs) × Nat × VEnv K × Extra × Nat × PlanB × Plan

mutual
/-- Execute a `LoopSweepSpec` forward sweep over `TFlat rs`. -/
@[specialize sp] def LoopSweepSpec.run {W : Ty → Type} {Plan PlanB Extra : Type}
    (sp : LoopSweepSpec W Plan PlanB Extra) {rs : List Ty}
    (next : Nat) (env : VEnv K) (extra : Extra) (plan : Plan) :
    TFlat rs → Nat → Trie ((t : Ty) × W t) → Nat → TFlat rs
  | .let_ (ts := ts) op k, inD, inE, outD =>
    let argsW := resolveEnvArgs inD inE op.args
    match sp.onLet extra ⟨op.code, argsW⟩ with
    | some cached =>
      sp.run next env extra (sp.plan1 plan) k (inD + ts.length) (insertTupEnv inD inE cached) outD
    | none =>
      let xs := Tup.levels ts outD
      .let_ ⟨op.code, idxArgs outD (mapArgTup sp.argOut argsW)⟩
        (sp.run (next + ts.length) (envInsertTup env next xs) extra (sp.plan1 plan) k
          (inD + ts.length) (insertTupEnv inD inE (sp.mkTup next outD ts)) (outD + ts.length))
  | .roAddr sym k, inD, inE, outD =>
    .roAddr sym
      (sp.run (next + 1) (env.insert next ⟨i64, outD⟩) extra (sp.plan1 plan) k
        (inD + 1) (inE.insert inD ⟨i64, sp.mkOne next outD i64⟩) (outD + 1))
  | .fnAddr sym k, inD, inE, outD =>
    .fnAddr sym
      (sp.run (next + 1) (env.insert next ⟨i64, outD⟩) extra (sp.plan1 plan) k
        (inD + 1) (inE.insert inD ⟨i64, sp.mkOne next outD i64⟩) (outD + 1))
  | .load t a k, inD, inE, outD =>
    let kPlan := sp.planLoad plan
    match sp.onLoad env plan t with
    | some w => sp.run next env extra kPlan k (inD + 1) (inE.insert inD ⟨t, w⟩) outD
    | none =>
      let a' := sp.argOut (resolveEnvArg inD inE a)
      .load t (idxArg outD a')
        (sp.run (next + 1) (env.insert next ⟨t, outD⟩) extra kPlan k
          (inD + 1) (inE.insert inD ⟨t, sp.mkOne next outD t⟩) (outD + 1))
  | .store v a k, inD, inE, outD =>
    let v' := sp.argOut (resolveEnvArg inD inE v)
    let a' := sp.argOut (resolveEnvArg inD inE a)
    .store (idxArg outD v') (idxArg outD a') (sp.run next env extra (sp.plan1 plan) k inD inE outD)
  | .call f bs (hint := h) args k, inD, inE, outD =>
    let args' := mapArgTup sp.argOut (resolveEnvArgs inD inE args)
    let xs := Tup.levels bs outD
    .call f bs (hint := h) (idxArgs outD args')
      (sp.run (next + bs.length) (envInsertTup env next xs) extra (sp.plan1 plan) k
        (inD + bs.length) (insertTupEnv inD inE (sp.mkTup next outD bs)) (outD + bs.length))
  | .callTable ctbl bs idx args k, inD, inE, outD =>
    let idx' := sp.argOut (resolveEnvArg inD inE idx)
    let args' := mapArgTup sp.argOut (resolveEnvArgs inD inE args)
    let xs := Tup.levels bs outD
    .callTable ctbl bs (idxArg outD idx') (idxArgs outD args')
      (sp.run (next + bs.length) (envInsertTup env next xs) extra (sp.plan1 plan) k
        (inD + bs.length) (insertTupEnv inD inE (sp.mkTup next outD bs)) (outD + bs.length))
  | .callInd fn bs args k, inD, inE, outD =>
    let fn' := sp.argOut (resolveEnvArg inD inE fn)
    let args' := mapArgTup sp.argOut (resolveEnvArgs inD inE args)
    let xs := Tup.levels bs outD
    .callInd (idxArg outD fn') bs (idxArgs outD args')
      (sp.run (next + bs.length) (envInsertTup env next xs) extra (sp.plan1 plan) k
        (inD + bs.length) (insertTupEnv inD inE (sp.mkTup next outD bs)) (outD + bs.length))
  | .jnz c t e, inD, inE, outD =>
    let (pt, pe) := sp.plan2 plan
    let c' := sp.argOut (resolveEnvArg inD inE c)
    .jnz (idxArg outD c') (sp.run next env extra pt t inD inE outD)
      (sp.run next env extra pe e inD inE outD)
  | .jump j args, inD, inE, outD =>
    .jump j (idxArgs outD (mapArgTup sp.argOut (resolveEnvArgs inD inE args)))
  | .ret vs, inD, inE, outD =>
    .ret (idxArgs outD (mapArgTup sp.argOut (resolveEnvArgs inD inE vs)))
  | .exit f args, inD, inE, outD =>
    .exit f (idxArgs outD (mapArgTup sp.argOut (resolveEnvArgs inD inE args)))
  | .hlt, _, _, _ => .hlt
  | .group bodies k, inD, inE, outD =>
    let (wrap, next', env', extra', outD', bsPlan, kPlan) := sp.onGroup next env extra plan outD
    wrap (.group
      (sp.runB next' env' extra' bsPlan bodies inD inE outD')
      (sp.run next' env' extra' kPlan k inD inE outD'))
  | .stackalloc size align ts body k, inD, inE, outD =>
    let (pb, pk) := sp.plan2 plan
    let xs := Tup.levels ts outD
    .stackalloc size align ts
      (sp.run (next + 1) (env.insert next ⟨i64, outD⟩) extra pb body
        (inD + 1) (inE.insert inD ⟨i64, sp.mkOne next outD i64⟩) (outD + 1))
      (sp.run (next + ts.length) (envInsertTup env next xs) extra pk k
        (inD + ts.length) (insertTupEnv inD inE (sp.mkTup next outD ts)) (outD + ts.length))

/-- Block-list companion of `LoopSweepSpec.run`. -/
@[specialize sp] def LoopSweepSpec.runB {W : Ty → Type} {Plan PlanB Extra : Type}
    (sp : LoopSweepSpec W Plan PlanB Extra) {rs : List Ty}
    (next : Nat) (env : VEnv K) (extra : Extra) (bsPlan : PlanB) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → Trie ((t : Ty) × W t) → Nat → TBlocks rs sig
  | _, .nil, _, _, _ => .nil
  | _, .cons (ts := ts) b bs, inD, inE, outD =>
    let (ph, pt) := sp.planCons bsPlan
    let xs := Tup.levels ts outD
    .cons
      (sp.run (next + ts.length) (envInsertTup env next xs) extra ph b
        (inD + ts.length) (insertTupEnv inD inE (sp.mkTup next outD ts)) (outD + ts.length))
      (sp.runB next env extra pt bs inD inE outD)
end

/-! ## 2. Native `TFlat` Loop-Invariant Code Motion (`licmFlat`) -/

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
          let r := emitHoistsFlat rest (next + h.ts.length) (envInsertTup env next xs)
            (tbl.insert h.sig h.ts h.code h.args (freshGVals h.ts xs next)) (outD + h.ts.length)
          ⟨fun tail => .let_ ⟨h.code, idxArgs outD vArgs⟩ (r.wrap tail),
            r.next, r.env, r.tbl, r.outDepth⟩
        | none => emitHoistsFlat rest next env tbl outD
    else emitHoistsFlat rest next env tbl outD

/-- `LoopSweepSpec` instance for pure-total LICM (`licmSweepFlat`). -/
def licmSweepSpec : LoopSweepSpec (GVal K) HoistPlan HoistBlocks (GvnTbl K) where
  argOut := Arg.gout
  mkOne next outD _ := (outD, next)
  mkTup next outD ts := freshGVals ts (Tup.levels ts outD) next
  plan1 := HoistPlan.child1
  plan2 := HoistPlan.child2
  planCons := HoistBlocks.uncons
  onLet tbl {ts} op := tbl.find op.sig ts op.code (tupGKey op.args)
  onLoad _ _ _ := none
  onGroup next env tbl plan outD :=
    let (hoists, bsPlan, kPlan) := plan.groupParts
    let r := emitHoistsFlat hoists next env tbl outD
    (r.wrap, r.next, r.env, r.tbl, r.outDepth, bsPlan, kPlan)

/-- Native `TFlat` LICM sweep matching `licmSweep` on `(GVal K, KL)`. -/
def licmSweepFlat {rs : List Ty} (next : Nat) (env : VEnv K) (tbl : GvnTbl K)
    (plan : HoistPlan) (tf : TFlat rs) (inD : Nat) (inE : Trie ((t : Ty) × GVal K t))
    (outD : Nat) : TFlat rs :=
  licmSweepSpec.run next env tbl plan tf inD inE outD

/-- Block-list companion of `licmSweepFlat`. -/
def licmSweepBFlat {rs : List Ty} (next : Nat) (env : VEnv K) (tbl : GvnTbl K)
    (bsPlan : HoistBlocks) {sig : List (List Ty)} (tb : TBlocks rs sig) (inD : Nat)
    (inE : Trie ((t : Ty) × GVal K t)) (outD : Nat) : TBlocks rs sig :=
  licmSweepSpec.runB next env tbl bsPlan tb inD inE outD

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
def emitRoHoistsFlat {rs : List Ty} : List HoistLoad → Nat → VEnv K → Nat → RoEmitRes rs
  | [], next, env, outD => ⟨id, next, env, outD⟩
  | h :: rest, next, env, outD =>
    match resolveArg env h.addr with
    | some va =>
      let r := emitRoHoistsFlat rest (next + 1) (env.insert next ⟨h.ty, outD⟩) (outD + 1)
      ⟨fun tail => .load h.ty (idxArg outD va) (r.wrap tail), r.next, r.env, r.outDepth⟩
    | none => emitRoHoistsFlat rest next env outD

/-- `LoopSweepSpec` instance for read-only load hoisting and forwarding (`roSweepFlat`). -/
def roSweepSpec : LoopSweepSpec K RoPlan RoBlocks Unit where
  argOut := id
  mkOne _ outD _ := outD
  mkTup _ outD ts := Tup.levels ts outD
  plan1 := RoPlan.child1
  planLoad := RoPlan.childLoad
  plan2 := RoPlan.child2
  planCons := RoBlocks.uncons
  onLet _ {_} _ := none
  onLoad env plan t :=
    match plan with
    | .fwdLoad lvl _ =>
      match env.find? lvl with
      | some ⟨t', v⟩ => if h : t' = t then some (h ▸ v) else none
      | none => none
    | _ => none
  onGroup next env _ plan outD :=
    let (hoists, bsPlan, kPlan) := plan.groupParts
    let r := emitRoHoistsFlat hoists next env outD
    (r.wrap, r.next, r.env, (), r.outDepth, bsPlan, kPlan)

/-- Native `TFlat` read-only loop load hoisting and dominating load forwarding sweep matching
`roSweep` on `(K, KL)`. -/
def roSweepFlat {rs : List Ty} (next : Nat) (env : VEnv K) (plan : RoPlan)
    (tf : TFlat rs) (inD : Nat) (inE : Trie ((t : Ty) × K t)) (outD : Nat) : TFlat rs :=
  roSweepSpec.run next env () plan tf inD inE outD

/-- Block-list companion of `roSweepFlat`. -/
def roSweepBFlat {rs : List Ty} (next : Nat) (env : VEnv K) (plan : RoBlocks)
    {sig : List (List Ty)} (tb : TBlocks rs sig) (inD : Nat)
    (inE : Trie ((t : Ty) × K t)) (outD : Nat) : TBlocks rs sig :=
  roSweepSpec.runB next env () plan tb inD inE outD

/-- Direct `TFlat` Loop-Invariant Code Motion matching `reifyFunc (Func.licm (denoteFunc tf))`. -/
def licmFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  let tf1 := licmPureFlat as tf
  let plan := Licm.buildRoPlan as.length tf1
  if plan.hasChanges then
    let initE := insertTupEnv 0 .empty (Tup.levels as 0)
    licmPureFlat as (roSweepFlat as.length initE plan tf1 as.length initE as.length)
  else tf1

/-- `TFlatFn` wrapper for `licmFlat`. -/
def licmFlatFn (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, licmFlat f.as f.body⟩

/-! ## 3. Native `TFlat` CFG Loop Rotation (`loopRotateFlat`) -/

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
