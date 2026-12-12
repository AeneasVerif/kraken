module

public import LeanQbe.T.FlatDirect
public import LeanQbe.T.OptFlatPlanKit
public import LeanQbe.T.Fold
public import LeanQbe.T.Copy
public import LeanQbe.T.Canon
public import LeanQbe.T.Gvn

/-!
# Native `Trie`-Env First-Order Mid-End Value Passes (`OptFlatValue`)

Direct `TFlat rs → TFlat rs` implementations of the core PHOAS value passes (`Func.fold`,
`Func.copy`, `Func.canon`, `Func.gvn`) using a de Bruijn level `Trie ((t : Ty) × W t)`
environment and output level counter `outDepth` (`0` = oldest parameter, `outDepth - 1` = newest
bound output):

* `OptFlatValue.foldFlat`: constant folding, algebraic rules, strength reduction, and static
  branch pruning (`Fold.lean`).
* `OptFlatValue.copyFlat`: copy, `mkpair`/`unpair` pair-projection propagation (`Copy.lean`).
* `OptFlatValue.canonFlat`: commutative canonicalization and associative constant chains
  (`Canon.lean`).
* `OptFlatValue.gvnFlat`: lexical-scope CSE / GVN over hash-bucketed `GvnTbl K` (`Gvn.lean`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T
namespace OptFlatValue

open OptFlatPlanKit

/-! ## 1. Native `TFlat` Constant Folding, Strength Reduction & Idiom Recognition (`foldFlat`) -/

/-- Bounded straight-line `TFlat` scan matching `peekFlagsExpr`. -/
def peekFlagsFlat {rs : List Ty}
    (stepFlags : {sig ts : List Ty} → OpCode sig ts → Tup FKey sig → UInt8) :
    Nat → Nat → Nat → Trie ((t : Ty) × FVal K t) → TFlat rs → UInt8
  | 0, _, _, _, _ => 0
  | fuel + 1, nk, inD, inE, .let_ (ts := ts) op k =>
    let argsW := resolveEnvArgs inD inE op.args
    stepFlags op.code (tupMapArg (fun _ => Arg.fkey) argsW) |||
      peekFlagsFlat stepFlags fuel (nk + ts.length) (inD + ts.length)
        (insertTupEnv inD inE (dummyFVals ts nk)) k
  | fuel + 1, nk, inD, inE, .roAddr _ k =>
    peekFlagsFlat stepFlags fuel (nk + 1) (inD + 1) (inE.insert inD ⟨i64, dummyFVal nk⟩) k
  | fuel + 1, nk, inD, inE, .fnAddr _ k =>
    peekFlagsFlat stepFlags fuel (nk + 1) (inD + 1) (inE.insert inD ⟨i64, dummyFVal nk⟩) k
  | fuel + 1, nk, inD, inE, .load t _ k =>
    peekFlagsFlat stepFlags fuel (nk + 1) (inD + 1) (inE.insert inD ⟨t, dummyFVal nk⟩) k
  | fuel + 1, nk, inD, inE, .store _ _ k =>
    peekFlagsFlat stepFlags fuel nk inD inE k
  | fuel + 1, nk, inD, inE, .call _ bs _ k _
  | fuel + 1, nk, inD, inE, .callTable _ bs _ _ k
  | fuel + 1, nk, inD, inE, .callInd _ bs _ k =>
    peekFlagsFlat stepFlags fuel (nk + bs.length) (inD + bs.length)
      (insertTupEnv inD inE (dummyFVals bs nk)) k
  | _, _, _, _, _ => 0

/-- Native `TFlat` companion of `Op.peekWant2`. -/
def peekWant2Flat {ts rs : List Ty} (op : Op (FVal K) ts) (outD inD : Nat)
    (inE : Trie ((t : Ty) × FVal K t)) (k : TFlat rs) : Bool :=
  let ⟨code, args⟩ := op
  match code, args with
  | .add (.bits n), (a, b, ()) =>
    if isWideBitsWidth n then
      peekFlagsFlat (addCarryFlagStep n (.var outD) a.fkey b.fkey) peekBudget (outD + 1)
        (inD + 1) (insertTupEnv inD inE (dummyFVals [.bits n] outD)) k != 0
    else false
  | .sub (.bits n), (a, b, ()) =>
    if isWideBitsWidth n then
      peekFlagsFlat (subBorrowFlagStep n a.fkey b.fkey) peekBudget (outD + 1)
        (inD + 1) (insertTupEnv inD inE (dummyFVals [.bits n] outD)) k != 0
    else false
  | .cmp .ult (.bits n) m h, (a, b, ()) =>
    match m, h with
    | .bool, rfl =>
      if isWideBitsWidth n then
        (peekFlagsFlat (cmpBorrowFlagStep n (.var outD) a.fkey b.fkey) peekBudget (outD + 1)
          (inD + 1) (insertTupEnv inD inE (dummyFVals [.bool] outD)) k &&& 3) == 3
      else false
  | .cmp .ugt (.bits n) m h, (a, b, ()) =>
    match m, h with
    | .bool, rfl =>
      if isWideBitsWidth n then
        (peekFlagsFlat (cmpBorrowFlagStep n (.var outD) b.fkey a.fkey) peekBudget (outD + 1)
          (inD + 1) (insertTupEnv inD inE (dummyFVals [.bool] outD)) k &&& 3) == 3
      else false
  | _, _ => false

mutual
/-- Execute `fold` directly over `TFlat rs`. -/
def foldFlatRun {rs : List Ty} : TFlat rs → Nat → Trie ((t : Ty) × FVal K t) → Nat → TFlat rs
  | .let_ (ts := ts) op k, inD, inE, outD =>
    let opW : Op (FVal K) ts := ⟨op.code, resolveEnvArgs inD inE op.args⟩
    match opW.simpAct with
    | some act =>
      foldFlatRun k (inD + ts.length) (insertTupEnv inD inE (act.apply opW.args)) outD
    | none =>
      match opW.simpProv? with
      | some res =>
        foldFlatRun k (inD + ts.length) (insertTupEnv inD inE res) outD
      | none =>
        let step := opW.foldEmitCore outD (peekWant2Flat opW outD inD inE k)
        .let_ ⟨step.op.code, idxArgs outD step.op.args⟩
          (foldFlatRun k (inD + ts.length)
            (insertTupEnv inD inE (step.wrap (Tup.levels step.ts' outD)))
            (outD + step.ts'.length))
  | .roAddr sym k, inD, inE, outD =>
    .roAddr sym
      (foldFlatRun k (inD + 1) (inE.insert inD ⟨i64, FVal.fresh outD outD⟩) (outD + 1))
  | .fnAddr sym k, inD, inE, outD =>
    .fnAddr sym
      (foldFlatRun k (inD + 1) (inE.insert inD ⟨i64, FVal.fresh outD outD⟩) (outD + 1))
  | .load t a k, inD, inE, outD =>
    let a' := (resolveEnvArg inD inE a).fout
    .load t (idxArg outD a')
      (foldFlatRun k (inD + 1) (inE.insert inD ⟨t, FVal.fresh outD outD⟩) (outD + 1))
  | .store v a k, inD, inE, outD =>
    let v' := (resolveEnvArg inD inE v).fout
    let a' := (resolveEnvArg inD inE a).fout
    .store (idxArg outD v') (idxArg outD a') (foldFlatRun k inD inE outD)
  | .call f bs (hint := h) args k, inD, inE, outD =>
    let args' := mapArgTup Arg.fout (resolveEnvArgs inD inE args)
    .call f bs (hint := h) (idxArgs outD args')
      (foldFlatRun k (inD + bs.length)
        (insertTupEnv inD inE (freshFVals bs (Tup.levels bs outD) outD)) (outD + bs.length))
  | .callTable tbl bs idx args k, inD, inE, outD =>
    match (resolveEnvArg inD inE idx).fout with
    | .imm c =>
      match tbl.targets[c.toNat]? with
      | some f =>
        let args' := mapArgTup Arg.fout (resolveEnvArgs inD inE args)
        .call f bs (idxArgs outD args')
          (foldFlatRun k (inD + bs.length)
            (insertTupEnv inD inE (freshFVals bs (Tup.levels bs outD) outD)) (outD + bs.length))
      | none => .hlt
    | .var v =>
      let args' := mapArgTup Arg.fout (resolveEnvArgs inD inE args)
      .callTable tbl bs (idxArg outD (.var v)) (idxArgs outD args')
        (foldFlatRun k (inD + bs.length)
          (insertTupEnv inD inE (freshFVals bs (Tup.levels bs outD) outD)) (outD + bs.length))
  | .callInd fn bs args k, inD, inE, outD =>
    let fn' := (resolveEnvArg inD inE fn).fout
    let args' := mapArgTup Arg.fout (resolveEnvArgs inD inE args)
    .callInd (idxArg outD fn') bs (idxArgs outD args')
      (foldFlatRun k (inD + bs.length)
        (insertTupEnv inD inE (freshFVals bs (Tup.levels bs outD) outD)) (outD + bs.length))
  | .stackalloc size align ts body k, inD, inE, outD =>
    .stackalloc size align ts
      (foldFlatRun body (inD + 1) (inE.insert inD ⟨i64, FVal.fresh outD outD⟩) (outD + 1))
      (foldFlatRun k (inD + ts.length)
        (insertTupEnv inD inE (freshFVals ts (Tup.levels ts outD) outD)) (outD + ts.length))
  | .jnz c t e, inD, inE, outD =>
    match (resolveEnvArg inD inE c).fout with
    | .imm true => foldFlatRun t inD inE outD
    | .imm false => foldFlatRun e inD inE outD
    | .var v =>
      .jnz (idxArg outD (.var v)) (foldFlatRun t inD inE outD) (foldFlatRun e inD inE outD)
  | .jump j args, inD, inE, outD =>
    .jump j (idxArgs outD (mapArgTup Arg.fout (resolveEnvArgs inD inE args)))
  | .ret vs, inD, inE, outD =>
    .ret (idxArgs outD (mapArgTup Arg.fout (resolveEnvArgs inD inE vs)))
  | .exit f args, inD, inE, outD =>
    .exit f (idxArgs outD (mapArgTup Arg.fout (resolveEnvArgs inD inE args)))
  | .hlt, _, _, _ => .hlt
  | .group bodies k, inD, inE, outD =>
    .group (foldFlatRunB bodies inD inE outD) (foldFlatRun k inD inE outD)

/-- Block-list companion of `foldFlatRun`. -/
def foldFlatRunB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig →
    Nat → Trie ((t : Ty) × FVal K t) → Nat → TBlocks rs sig
  | _, .nil, _, _, _ => .nil
  | _, .cons (ts := ts) b bs, inD, inE, outD =>
    .cons
      (foldFlatRun b (inD + ts.length)
        (insertTupEnv inD inE (freshFVals ts (Tup.levels ts outD) outD)) (outD + ts.length))
      (foldFlatRunB bs inD inE outD)
end

/-- Direct `TFlat` constant folding, algebraic simplification, strength reduction, idiom
recognition, and static branch pruning matching `reifyFunc (Func.fold (denoteFunc tf))`. -/
def foldFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  foldFlatRun tf as.length (initEnv FVal.fresh as) as.length

/-- `TFlatFn` wrapper for `foldFlat`. -/
def foldFlatFn (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, foldFlat f.as f.body⟩

/-! ## 2. Native `TFlat` Copy & Pair-Projection Propagation (`copyFlat`) -/

/-- `SweepKL` specification for `copyFlat`. -/
def copySweep : SweepKL (CVal K) Unit where
  argOut := Arg.cout
  freshLoad outD _ := CVal.fresh outD outD
  freshTup ts outD := freshCVals ts (Tup.levels ts outD) outD
  onLet _ outD {ts} op :=
    match op.copyLet outD with
    | .elim res => .elim res ()
    | .emit op' next' wrap => .emit1 op' (wrap (Tup.levels ts outD)) () next'
  onJnz _ c := .emit c.cout () ()

/-- Direct `TFlat` copy and pair-projection propagation matching
`reifyFunc (Func.copy (denoteFunc tf))`. -/
def copyFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  copySweep.run tf as.length (initEnv CVal.fresh as) as.length ()

/-- `TFlatFn` wrapper for `copyFlat`. -/
def copyFlatFn (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, copyFlat f.as f.body⟩

/-! ## 3. Native `TFlat` Commutative Canonicalization & Constant Chains (`canonFlat`) -/

/-- `SweepKL` specification for `canonFlat`. -/
def canonSweep : SweepKL (CanonVal K) Unit where
  argOut := Arg.cnout
  freshLoad outD _ := CanonVal.fresh outD outD
  freshTup ts outD := freshCanonVals ts (Tup.levels ts outD) outD
  onLet _ outD {ts} op :=
    let step := op.canonLet outD
    .emit1 step.op (step.wrap (Tup.levels ts outD)) () (outD + ts.length)
  onJnz _ c := .emit c.cnout () ()

/-- Direct `TFlat` commutative canonicalization and associative constant-chain reassociation
matching `reifyFunc (Func.canon (denoteFunc tf))`. -/
def canonFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  canonSweep.run tf as.length (initEnv CanonVal.fresh as) as.length ()

/-- `TFlatFn` wrapper for `canonFlat`. -/
def canonFlatFn (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, canonFlat f.as f.body⟩

/-! ## 4. Native `TFlat` Lexical GVN / CSE (`gvnFlat`) -/

/-- `SweepKL` specification for `gvnFlat`. -/
def gvnSweep : SweepKL (GVal K) (GvnTbl K) where
  argOut := Arg.gout
  freshLoad outD _ := (outD, outD)
  freshTup ts outD := freshGVals ts (Tup.levels ts outD) outD
  onLet tbl outD {ts} op :=
    if op.code.isEffectful then
      let gs := freshGVals ts (Tup.levels ts outD) outD
      .emit1 ⟨op.code, tupGOut op.args⟩ gs tbl (outD + ts.length)
    else
      let kArgs := tupGKey op.args
      match tbl.find op.sig ts op.code kArgs with
      | some cached => .elim cached tbl
      | none =>
        let gs := freshGVals ts (Tup.levels ts outD) outD
        .emit1 ⟨op.code, tupGOut op.args⟩ gs (tbl.insert op.sig ts op.code kArgs gs)
          (outD + ts.length)
  onJnz tbl c := .emit c.gout tbl tbl

/-- Direct `TFlat` lexical GVN/CSE matching `reifyFunc (Func.gvn (denoteFunc tf))`. -/
def gvnFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  gvnSweep.run tf as.length (initEnv (fun x next => (x, next)) as) as.length .empty

/-- `TFlatFn` wrapper for `gvnFlat`. -/
def gvnFlatFn (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, gvnFlat f.as f.body⟩

end OptFlatValue
end LeanQbe.T
