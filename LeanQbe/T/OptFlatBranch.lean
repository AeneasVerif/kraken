module

public import LeanQbe.T.Flat
public import LeanQbe.T.OptFlatPlanKit
public import LeanQbe.T.CondThreadOpt
public import LeanQbe.T.TailDup

/-!
# Native `TFlat` Conditional Branch Threading & Tail Duplication (`OptFlatBranch`)

Direct `TFlat rs → TFlat rs` implementations of `Func.tailDup` and `Func.condThreadPass`,
eliminating PHOAS `denoteFunc`/`reifyFunc` overhead using level-indexed `Trie` environments and
output-depth closures:

* `OptFlatBranch.tailDupFlat` / `OptFlatBranch.tailDupFlatFn`: native `TFlat` loop/once/plan
  mirror of `Func.tailDup` (`PlanLFlat` closures, `0` `shiftTFlat`, `termination_by structural`).
* `OptFlatBranch.condThreadPassFlat` / `OptFlatBranch.condThreadPassFlatFn`: native `TFlat`
  mirror of `Func.condThreadPass` (`ValidLFlat`, `CTLabelFlat`, `peelThreadHeadFlat`,
  `validateInlineFlat`, `rewriteCTInlineFlat`, `validateCTPlanFlat`, `rewriteCTFlat`).
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

@[expose] public section

namespace LeanQbe.T
namespace OptFlatBranch

open OptFlatPlanKit

/-! ## Shared Helpers -/

/-- Fallback `.hlt` `TBlocks` for structural mismatch cases. -/
def mkHltTBlocks {rs : List Ty} (sig : List (List Ty)) : TBlocks rs sig :=
  List.casesOn (motive := fun s => TBlocks rs s) sig .nil fun _ sig' =>
    .cons .hlt (mkHltTBlocks sig')
termination_by structural sig

/-! ## 1. Native `TFlat` Tail Duplication (`tailDupFlat`) -/

/-- Expand kept output label levels `Tup KL (TailDup.filterActsSig acts sig)` into
`Tup (PlanLFlat rs) sig`. -/
def expandDupKeepFlat {rs : List Ty} (acts : List TailDup.DupAct) (sig : List (List Ty)) :
    Tup KL (TailDup.filterActsSig acts sig) → Tup (PlanLFlat rs) sig :=
  List.casesOn
    (motive := fun s => Tup KL (TailDup.filterActsSig acts s) → Tup (PlanLFlat rs) s) sig
    (fun _ => ())
    (fun ts sig' =>
      List.casesOn
        (motive := fun a =>
          Tup KL (TailDup.filterActsSig a (ts :: sig')) → Tup (PlanLFlat rs) (ts :: sig')) acts
        (fun _ => (.dead, deadTupFlat sig'))
        (fun act acts' =>
          TailDup.DupAct.casesOn
            (motive := fun a =>
              Tup KL (TailDup.filterActsSig (a :: acts') (ts :: sig')) →
                Tup (PlanLFlat rs) (ts :: sig')) act
            (fun xs => (.keep xs.1, expandDupKeepFlat acts' sig' xs.2))
            (fun js => (.dead, expandDupKeepFlat acts' sig' js))
            (fun js => (.dead, expandDupKeepFlat acts' sig' js))))
termination_by structural sig

mutual
/-- Native `TFlat` mirror of `TailDup.validatePlan`, structurally recursive on `plan`. -/
def validateDupPlanFlat {rs : List Ty} (plan : TailDup.DupPlan)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × TailDup.BoolL ts)) (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {_} _ k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => Bool) plan
        false (fun pk => validateDupPlanFlat pk inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun _ k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => Bool) plan
        false (fun pk => validateDupPlanFlat pk inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun _ k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => Bool) plan
        false (fun pk => validateDupPlanFlat pk inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun _ _ k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => Bool) plan
        false (fun pk => validateDupPlanFlat pk inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun {_} _ _ k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => Bool) plan
        false (fun pk => validateDupPlanFlat pk inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun _ {_} _ _ k _ =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => Bool) plan
        false (fun pk => validateDupPlanFlat pk inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun _ {_} _ _ _ k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => Bool) plan
        false (fun pk => validateDupPlanFlat pk inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun _ {_} _ _ k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => Bool) plan
        false (fun pk => validateDupPlanFlat pk inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun _ _ ts body k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => Bool) plan
        false (fun _ => false)
        (fun pb pk =>
          validateDupPlanFlat pb 1 (Trie.empty.insert 0 ⟨ts, true⟩) body &&
          validateDupPlanFlat pk inLD inLE k)
        (fun _ _ _ => false))
    (fun _ t e =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => Bool) plan
        false (fun _ => false)
        (fun pt pe => validateDupPlanFlat pt inLD inLE t && validateDupPlanFlat pe inLD inLE e)
        (fun _ _ _ => false))
    (fun {ts} j _ =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => Bool) plan
        ((resolveLabel inLD inLE ts j).getD false)
        (fun _ => false) (fun _ _ => false) (fun _ _ _ => false))
    (fun _ =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => Bool) plan
        true (fun _ => false) (fun _ _ => false) (fun _ _ _ => false))
    (fun _ {_} _ =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => Bool) plan
        true (fun _ => false) (fun _ _ => false) (fun _ _ _ => false))
    (TailDup.DupPlan.casesOn (motive_1 := fun _ => Bool) plan
      true (fun _ => false) (fun _ _ => false) (fun _ _ _ => false))
    (fun {sig} bodies k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => Bool) plan
        false (fun _ => false) (fun _ _ => false)
        (fun acts pbs pk =>
          let lsNo := TailDup.noDupBoolTup acts sig
          let lsYes := TailDup.dupBoolTup acts sig
          let inLD' := inLD + sig.length
          validateDupBlocksFlat acts pbs inLD' (insertTupEnv inLD inLE lsNo) bodies &&
          validateKeptBlocksFlat acts pbs inLD' (insertTupEnv inLD inLE lsYes) bodies &&
          validateDupPlanFlat pk inLD' (insertTupEnv inLD inLE lsYes) k))
termination_by structural plan

/-- Validate every `.dup` block under `lsNo` matching `TailDup.validateDupBlocks`. -/
def validateDupBlocksFlat {rs : List Ty} (acts : List TailDup.DupAct) (pbs : TailDup.DupPlanB)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × TailDup.BoolL ts)) :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | [], .nil =>
    List.casesOn acts
      (TailDup.DupPlanB.casesOn (motive_2 := fun _ => Bool) pbs true fun _ _ => false)
      (fun _ _ => false)
  | _ :: _, .cons b bs =>
    List.casesOn acts false fun act acts' =>
      TailDup.DupPlanB.casesOn (motive_2 := fun _ => Bool) pbs false fun pb pbs' =>
        TailDup.DupAct.casesOn act
          (validateDupBlocksFlat acts' pbs' inLD inLE bs)
          (validateDupPlanFlat pb inLD inLE b && validateDupBlocksFlat acts' pbs' inLD inLE bs)
          (validateDupBlocksFlat acts' pbs' inLD inLE bs)
termination_by structural pbs

/-- Validate every `.keep` block under `lsYes` matching `TailDup.validateKeptBlocks`. -/
def validateKeptBlocksFlat {rs : List Ty} (acts : List TailDup.DupAct) (pbs : TailDup.DupPlanB)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × TailDup.BoolL ts)) :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | [], .nil =>
    List.casesOn acts
      (TailDup.DupPlanB.casesOn (motive_2 := fun _ => Bool) pbs true fun _ _ => false)
      (fun _ _ => false)
  | _ :: _, .cons b bs =>
    List.casesOn acts false fun act acts' =>
      TailDup.DupPlanB.casesOn (motive_2 := fun _ => Bool) pbs false fun pb pbs' =>
        TailDup.DupAct.casesOn act
          (validateDupPlanFlat pb inLD inLE b && validateKeptBlocksFlat acts' pbs' inLD inLE bs)
          (validateKeptBlocksFlat acts' pbs' inLD inLE bs)
          (validateKeptBlocksFlat acts' pbs' inLD inLE bs)
termination_by structural pbs
end

mutual
/-- Native `TFlat` mirror of `TailDup.rewriteExpr` using `PlanLFlat` output-depth closures,
structurally recursive on `plan`. -/
def rewriteDupFlat {rs : List Ty} (plan : TailDup.DupPlan)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (outVD outLD : Nat) (tf : TFlat rs) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun {ts} op k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          let args' := flattenArgs (resolveEnvArgs inVD inVE op.args)
          .let_ ⟨op.code, idxArgs outVD args'⟩
            (rewriteDupFlat pk (inVD + ts.length)
              (insertFreshWith (fun _ _ od => .var od) inVD outVD ts inVE)
              inLD inLE (outVD + ts.length) outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun sym k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          .roAddr sym
            (rewriteDupFlat pk (inVD + 1) (inVE.insert inVD ⟨i64, .var outVD⟩)
              inLD inLE (outVD + 1) outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun sym k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          .fnAddr sym
            (rewriteDupFlat pk (inVD + 1) (inVE.insert inVD ⟨i64, .var outVD⟩)
              inLD inLE (outVD + 1) outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun t a k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          let a' := flattenArg (resolveEnvArg inVD inVE a)
          .load t (idxArg outVD a')
            (rewriteDupFlat pk (inVD + 1) (inVE.insert inVD ⟨t, .var outVD⟩)
              inLD inLE (outVD + 1) outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun {_} v a k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          let v' := flattenArg (resolveEnvArg inVD inVE v)
          let a' := flattenArg (resolveEnvArg inVD inVE a)
          .store (idxArg outVD v') (idxArg outVD a')
            (rewriteDupFlat pk inVD inVE inLD inLE outVD outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun f {_} bs args k h =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          let args' := flattenArgs (resolveEnvArgs inVD inVE args)
          .call f bs (hint := h) (idxArgs outVD args')
            (rewriteDupFlat pk (inVD + bs.length)
              (insertFreshWith (fun _ _ od => .var od) inVD outVD bs inVE)
              inLD inLE (outVD + bs.length) outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun tbl {_} bs idx args k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          let idx' := flattenArg (resolveEnvArg inVD inVE idx)
          let args' := flattenArgs (resolveEnvArgs inVD inVE args)
          .callTable tbl bs (idxArg outVD idx') (idxArgs outVD args')
            (rewriteDupFlat pk (inVD + bs.length)
              (insertFreshWith (fun _ _ od => .var od) inVD outVD bs inVE)
              inLD inLE (outVD + bs.length) outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun fn {_} bs args k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          let fn' := flattenArg (resolveEnvArg inVD inVE fn)
          let args' := flattenArgs (resolveEnvArgs inVD inVE args)
          .callInd (idxArg outVD fn') bs (idxArgs outVD args')
            (rewriteDupFlat pk (inVD + bs.length)
              (insertFreshWith (fun _ _ od => .var od) inVD outVD bs inVE)
              inLD inLE (outVD + bs.length) outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun size align ts body k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt (fun _ => .hlt)
        (fun pb pk =>
          .stackalloc size align ts
            (rewriteDupFlat pb (inVD + 1) (inVE.insert inVD ⟨i64, .var outVD⟩)
              1 (Trie.empty.insert 0 ⟨ts, .keep 0⟩) (outVD + 1) 1 body)
            (rewriteDupFlat pk (inVD + ts.length)
              (insertFreshWith (fun _ _ od => .var od) inVD outVD ts inVE)
              inLD inLE (outVD + ts.length) outLD k))
        (fun _ _ _ => .hlt))
    (fun c t e =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt (fun _ => .hlt)
        (fun pt pe =>
          let c' := flattenArg (resolveEnvArg inVD inVE c)
          .jnz (idxArg outVD c')
            (rewriteDupFlat pt inVD inVE inLD inLE outVD outLD t)
            (rewriteDupFlat pe inVD inVE inLD inLE outVD outLD e))
        (fun _ _ _ => .hlt))
    (fun {ts} j args =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => TFlat rs) plan
        (let args' := flattenArgs (resolveEnvArgs inVD inVE args)
         Option.casesOn (resolveLabel inLD inLE ts j) .hlt fun pl =>
           PlanLFlat.casesOn (motive := fun _ => TFlat rs) pl
             (fun outLbl => .jump (idxLabel outLD outLbl) (idxArgs outVD args'))
             .hlt
             (fun body => body outVD outLD args'))
        (fun _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun vs =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => TFlat rs) plan
        (.ret (idxArgs outVD (flattenArgs (resolveEnvArgs inVD inVE vs))))
        (fun _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun f {_} args =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => TFlat rs) plan
        (.exit f (idxArgs outVD (flattenArgs (resolveEnvArgs inVD inVE args))))
        (fun _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    .hlt
    (fun {sig} bodies k =>
      TailDup.DupPlan.casesOn (motive_1 := fun _ => TFlat rs) plan
        .hlt (fun _ => .hlt) (fun _ _ => .hlt)
        (fun acts pbs pk =>
          let inLD' := inLD + sig.length
          if acts.any (· == .keep) then
            let keptSig := TailDup.filterActsSig acts sig
            let lsNo := expandDupKeepFlat acts sig (Tup.levels keptSig outLD)
            let inLENo := insertTupEnv inLD inLE lsNo
            let lsDup := buildDupLabelsFlat acts pbs inVD inVE inLD' inLENo bodies lsNo
            let inLEDup := insertTupEnv inLD inLE lsDup
            let outLD' := outLD + keptSig.length
            .group
              (rewriteDupKeptBlocksFlat acts pbs inVD inVE inLD' inLEDup outVD outLD' bodies)
              (rewriteDupFlat pk inVD inVE inLD' inLEDup outVD outLD' k)
          else
            let lsNo : Tup (PlanLFlat rs) sig := deadTupFlat sig
            let inLENo := insertTupEnv inLD inLE lsNo
            let lsDup := buildDupLabelsFlat acts pbs inVD inVE inLD' inLENo bodies lsNo
            let inLEDup := insertTupEnv inLD inLE lsDup
            rewriteDupFlat pk inVD inVE inLD' inLEDup outVD outLD k))
termination_by structural plan

/-- Native `TFlat` mirror of `TailDup.buildDupLabels`, structurally recursive on `pbs`. -/
def buildDupLabelsFlat {rs : List Ty} (acts : List TailDup.DupAct) (pbs : TailDup.DupPlanB)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts)) :
    {sig : List (List Ty)} → TBlocks rs sig → Tup (PlanLFlat rs) sig → Tup (PlanLFlat rs) sig
  | [], .nil, () => ()
  | ts :: sig', .cons b bs, (l, ls) =>
    let dflt : Tup (PlanLFlat rs) (ts :: sig') := (.dead, deadTupFlat sig')
    List.casesOn acts dflt fun act acts' =>
      TailDup.DupPlanB.casesOn (motive_2 := fun _ => Tup (PlanLFlat rs) (ts :: sig')) pbs dflt
        fun pb pbs' =>
          TailDup.DupAct.casesOn act
            (l, buildDupLabelsFlat acts' pbs' inVD inVE inLD inLE bs ls)
            (.splice fun ovd old args =>
              rewriteDupFlat pb (inVD + ts.length) (insertTupEnv inVD inVE args)
                inLD inLE ovd old b,
             buildDupLabelsFlat acts' pbs' inVD inVE inLD inLE bs ls)
            (.dead, buildDupLabelsFlat acts' pbs' inVD inVE inLD inLE bs ls)
termination_by structural pbs

/-- Native `TFlat` mirror of `TailDup.rewriteKeptBlocks`, handling `pbs = .nil` via
`mkHltTBlocks` so recursion is strictly structural on `pbs`. -/
def rewriteDupKeptBlocksFlat {rs : List Ty}
    (acts : List TailDup.DupAct) (pbs : TailDup.DupPlanB)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × PlanLFlat rs ts))
    (outVD outLD : Nat) : {sig : List (List Ty)} → TBlocks rs sig →
    TBlocks rs (TailDup.filterActsSig acts sig)
  | [], .nil => mkHltTBlocks (TailDup.filterActsSig acts [])
  | ts :: sig', .cons b bs =>
    List.casesOn
      (motive := fun a => TBlocks rs (TailDup.filterActsSig a (ts :: sig'))) acts
      (mkHltTBlocks (TailDup.filterActsSig [] (ts :: sig')))
      (fun act acts' =>
        TailDup.DupPlanB.casesOn
          (motive_2 := fun _ => TBlocks rs (TailDup.filterActsSig (act :: acts') (ts :: sig')))
          pbs
          (mkHltTBlocks (TailDup.filterActsSig (act :: acts') (ts :: sig')))
          (fun pb pbs' =>
            TailDup.DupAct.casesOn
              (motive := fun a => TBlocks rs (TailDup.filterActsSig (a :: acts') (ts :: sig')))
              act
              (.cons
                (rewriteDupFlat pb (inVD + ts.length)
                  (insertFreshWith (fun _ _ od => .var od) inVD outVD ts inVE)
                  inLD inLE (outVD + ts.length) outLD b)
                (rewriteDupKeptBlocksFlat acts' pbs' inVD inVE inLD inLE outVD outLD bs))
              (rewriteDupKeptBlocksFlat acts' pbs' inVD inVE inLD inLE outVD outLD bs)
              (rewriteDupKeptBlocksFlat acts' pbs' inVD inVE inLD inLE outVD outLD bs)))
termination_by structural pbs
end

/-- Apply a precomputed `DupPlan` directly to `tf` if `validateDupPlanFlat` passes. -/
def tailDupWithPlanFlat (as : List Ty) {rs : List Ty} (plan : TailDup.DupPlan)
    (tf : TFlat rs) : TFlat rs :=
  if validateDupPlanFlat plan 0 .empty tf then
    rewriteDupFlat plan as.length (initEnv (fun x _ => .var x) as) 0 .empty as.length 0 tf
  else
    tf

/-- Single native `TFlat` pass of `tailDupOnce`. -/
def tailDupOnceFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (cfg : TailDup.TailDupConfig := {}) : TFlat rs × Bool :=
  let (plan, info) := TailDup.buildPlan cfg 0 tf
  if info.changed then
    (tailDupWithPlanFlat as plan tf, true)
  else
    (tf, false)

/-- Bounded-iteration native `TFlat` loop matching `Func.tailDupLoop`. -/
def tailDupLoopFlat (as : List Ty) {rs : List Ty} (cfg : TailDup.TailDupConfig) :
    Nat → TFlat rs → TFlat rs
  | 0, tf => tf
  | fuel + 1, tf =>
    let (tf', ch) := tailDupOnceFlat as tf cfg
    if ch then tailDupLoopFlat as cfg fuel tf' else tf'

mutual
/-- Native `TFlat` mirror of `TailDup.validateSpecPlan`, structurally recursive on `plan`. -/
def validateSpecPlanFlat {rs : List Ty} (plan : TailDup.SpecPlan)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg (fun _ => Unit) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × TailDup.SpecValidL ts)) (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {ts} op k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk =>
          let args' := flattenArgs (resolveEnvArgs inVD inVE op.args)
          let vs' : Tup (Arg (fun _ => Unit)) ts :=
            Option.casesOn (TailDup.evalSpecLet? op.code args') (toArgTup (Tup.units ts)) id
          validateSpecPlanFlat pk (inVD + ts.length) (insertTupEnv inVD inVE vs') inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun _ k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk => validateSpecPlanFlat pk (inVD + 1) (inVE.insert inVD ⟨i64, .var ()⟩) inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun _ k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk => validateSpecPlanFlat pk (inVD + 1) (inVE.insert inVD ⟨i64, .var ()⟩) inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun t _ k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk => validateSpecPlanFlat pk (inVD + 1) (inVE.insert inVD ⟨t, .var ()⟩) inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun {_} _ _ k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk => validateSpecPlanFlat pk inVD inVE inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun _ {_} bs _ k _ =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk =>
          validateSpecPlanFlat pk (inVD + bs.length)
            (insertTupEnv inVD inVE (toArgTup (Tup.units bs))) inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun _ {_} bs _ _ k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk =>
          validateSpecPlanFlat pk (inVD + bs.length)
            (insertTupEnv inVD inVE (toArgTup (Tup.units bs))) inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun _ {_} bs _ k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk =>
          validateSpecPlanFlat pk (inVD + bs.length)
            (insertTupEnv inVD inVE (toArgTup (Tup.units bs))) inLD inLE k)
        (fun _ _ => false) (fun _ _ _ => false))
    (fun _ _ ts body k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => Bool) plan false (fun _ => false)
        (fun pb pk =>
          validateSpecPlanFlat pb (inVD + 1) (inVE.insert inVD ⟨i64, .var ()⟩)
            1 (Trie.empty.insert 0 ⟨ts, .keep ()⟩) body &&
          validateSpecPlanFlat pk (inVD + ts.length)
            (insertTupEnv inVD inVE (toArgTup (Tup.units ts))) inLD inLE k)
        (fun _ _ _ => false))
    (fun c t e =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => Bool) plan false (fun _ => false)
        (fun pt pe =>
          Arg.casesOn (flattenArg (resolveEnvArg inVD inVE c))
            (fun _ =>
              validateSpecPlanFlat pt inVD inVE inLD inLE t &&
              validateSpecPlanFlat pe inVD inVE inLD inLE e)
            (fun b =>
              if b then validateSpecPlanFlat pt inVD inVE inLD inLE t
              else validateSpecPlanFlat pe inVD inVE inLD inLE e))
        (fun _ _ _ => false))
    (fun {ts} j args =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => Bool) plan
        (Option.casesOn (resolveLabel inLD inLE ts j) false fun l =>
          l.canEmit (flattenArgs (resolveEnvArgs inVD inVE args)))
        (fun _ => false) (fun _ _ => false) (fun _ _ _ => false))
    (fun _ =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => Bool) plan
        true (fun _ => false) (fun _ _ => false) (fun _ _ _ => false))
    (fun _ {_} _ =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => Bool) plan
        true (fun _ => false) (fun _ _ => false) (fun _ _ _ => false))
    (TailDup.SpecPlan.casesOn (motive_1 := fun _ => Bool) plan
      true (fun _ => false) (fun _ _ => false) (fun _ _ _ => false))
    (fun {sig} bodies k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => Bool) plan
        false (fun _ => false) (fun _ _ => false)
        (fun acts pbs pk =>
          let ls := TailDup.buildSpecLabels acts sig (Tup.units (TailDup.specGroupSig acts sig))
          let inLD' := inLD + sig.length
          let inLE' := insertTupEnv inLD inLE ls
          validateSpecBlocksFlat acts pbs inVD inVE inLD' inLE' bodies &&
          validateSpecPlanFlat pk inVD inVE inLD' inLE' k))
termination_by structural plan

/-- Validate block branches under `pbs` matching `TailDup.validateSpecBlocks`. -/
def validateSpecBlocksFlat {rs : List Ty} (acts : List TailDup.BlockSpecAct)
    (pbs : TailDup.SpecPlanB)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg (fun _ => Unit) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × TailDup.SpecValidL ts)) :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | [], .nil =>
    List.casesOn acts
      (TailDup.SpecPlanB.casesOn (motive_2 := fun _ => Bool) pbs true fun _ _ => false)
      (fun _ _ => false)
  | ts :: _, .cons b bs =>
    List.casesOn acts false fun a acts' =>
      TailDup.SpecPlanB.casesOn (motive_2 := fun _ => Bool) pbs false fun pb pbs' =>
        let bodyOk : Bool :=
          TailDup.BlockSpecAct.casesOn a
            (validateSpecPlanFlat pb (inVD + ts.length)
              (insertTupEnv inVD inVE (toArgTup (Tup.units ts))) inLD inLE b)
            (fun p ty vals keepOrig =>
              match TailDup.specMember? p ty ts with
              | none =>
                validateSpecPlanFlat pb (inVD + ts.length)
                  (insertTupEnv inVD inVE (toArgTup (Tup.units ts))) inLD inLE b
              | some m =>
                (!keepOrig || validateSpecPlanFlat pb (inVD + ts.length)
                  (insertTupEnv inVD inVE (toArgTup (Tup.units ts))) inLD inLE b) &&
                let base := toArgTup (Tup.units (TailDup.specEraseMem m))
                vals.all (fun v => validateSpecPlanFlat pb (inVD + ts.length)
                  (insertTupEnv inVD inVE (TailDup.specInsertTupMem m (.imm v) base)) inLD inLE b))
        bodyOk && validateSpecBlocksFlat acts' pbs' inVD inVE inLD inLE bs
termination_by structural pbs
end

/-- Native `TFlat` emission for `TailDup.SpecL KL ts` at output depth `(outVD, outLD)`. -/
def emitSpecLFlat {rs : List Ty} (outVD outLD : Nat)
    {ts : List Ty} (args : Tup (Arg K) ts) (sl : TailDup.SpecL KL ts) : TFlat rs :=
  TailDup.SpecL.casesOn (motive := fun _ => TFlat rs) sl
    (fun l => .jump (idxLabel outLD l) (idxArgs outVD args))
    (fun m orig? clones =>
      let emitOrig : TFlat rs :=
        Option.casesOn orig? .hlt fun lo => .jump (idxLabel outLD lo) (idxArgs outVD args)
      Arg.casesOn (TailDup.specGetTupMem m args)
        (fun _ => emitOrig)
        (fun c =>
          Option.casesOn (clones.find? (fun p => p.1 == c)) emitOrig fun p =>
            .jump (idxLabel outLD p.2) (idxArgs outVD (TailDup.specDropTupMem m args))))

/-- Native `TFlat` block-list append matching `TailDup.specBlocksAppend`. -/
def specBlocksAppendFlat {rs : List Ty}
    {s₁ s₂ : List (List Ty)} (bs₁ : TBlocks rs s₁) (bs₂ : TBlocks rs s₂) :
    TBlocks rs (s₁ ++ s₂) :=
  TBlocks.casesOn (motive_2 := fun s _ => TBlocks rs (s ++ s₂)) bs₁ bs₂
    fun {_} {_} b tl => .cons b (specBlocksAppendFlat tl bs₂)
termination_by structural bs₁

/-- Conditionally prepend one block matching `TailDup.condConsSpecBlock`. -/
def condConsSpecBlockFlat {rs ts : List Ty} (b : Bool) (blk : Unit → TFlat rs)
    {rest : List (List Ty)} (tl : TBlocks rs rest) :
    TBlocks rs ((if b then [ts] else []) ++ rest) :=
  Bool.casesOn (motive := fun b => TBlocks rs ((if b then [ts] else []) ++ rest)) b
    tl (.cons (blk ()) tl)

/-- Emit specialized clone blocks for `vals` matching `TailDup.mapSpecBlocks`. -/
def mapSpecBlocksFlat {rs ts' : List Ty} {ty : Ty}
    (vals : List (Val ty)) (f : Val ty → TFlat rs) : TBlocks rs (vals.map (fun _ => ts')) :=
  List.casesOn (motive := fun vs => TBlocks rs (vs.map (fun _ => ts'))) vals .nil
    fun v vs => .cons (f v) (mapSpecBlocksFlat vs f)
termination_by structural vals

/-- Emit block(s) for `.spec`, indexed on `specMember? p ty ts`. -/
def mkSpecCurBlocksFlat {rs ts : List Ty} {ty : Ty} (keepOrig : Bool) (vals : List (Val ty))
    (rwOrig : TFlat rs) (rwVal : (m : Member ty ts) → Val ty → TFlat rs)
    (sp : Option (Member ty ts)) : TBlocks rs (TailDup.specMemberSig ts ty vals keepOrig sp) :=
  Option.casesOn
    (motive := fun o => TBlocks rs (TailDup.specMemberSig ts ty vals keepOrig o)) sp
    (.cons rwOrig .nil)
    (fun m => condConsSpecBlockFlat keepOrig (fun _ => rwOrig) (mapSpecBlocksFlat vals (rwVal m)))

mutual
/-- Native `TFlat` mirror of `TailDup.rewriteSpecExpr`, structurally recursive on `plan`. -/
def rewriteSpecFlat {rs : List Ty} (plan : TailDup.SpecPlan)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × TailDup.SpecL KL ts))
    (outVD outLD : Nat) (tf : TFlat rs) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun {ts} op k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          let args' := flattenArgs (resolveEnvArgs inVD inVE op.args)
          Option.casesOn (TailDup.evalSpecLet? op.code args')
            (.let_ ⟨op.code, idxArgs outVD args'⟩
              (rewriteSpecFlat pk (inVD + ts.length)
                (insertFreshWith (fun _ _ od => .var od) inVD outVD ts inVE)
                inLD inLE (outVD + ts.length) outLD k))
            (fun out =>
              rewriteSpecFlat pk (inVD + ts.length) (insertTupEnv inVD inVE out)
                inLD inLE outVD outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun sym k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          .roAddr sym
            (rewriteSpecFlat pk (inVD + 1) (inVE.insert inVD ⟨i64, .var outVD⟩)
              inLD inLE (outVD + 1) outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun sym k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          .fnAddr sym
            (rewriteSpecFlat pk (inVD + 1) (inVE.insert inVD ⟨i64, .var outVD⟩)
              inLD inLE (outVD + 1) outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun t a k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          let a' := flattenArg (resolveEnvArg inVD inVE a)
          .load t (idxArg outVD a')
            (rewriteSpecFlat pk (inVD + 1) (inVE.insert inVD ⟨t, .var outVD⟩)
              inLD inLE (outVD + 1) outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun {_} v a k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          let v' := flattenArg (resolveEnvArg inVD inVE v)
          let a' := flattenArg (resolveEnvArg inVD inVE a)
          .store (idxArg outVD v') (idxArg outVD a')
            (rewriteSpecFlat pk inVD inVE inLD inLE outVD outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun f {_} bs args k h =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          let args' := flattenArgs (resolveEnvArgs inVD inVE args)
          .call f bs (hint := h) (idxArgs outVD args')
            (rewriteSpecFlat pk (inVD + bs.length)
              (insertFreshWith (fun _ _ od => .var od) inVD outVD bs inVE)
              inLD inLE (outVD + bs.length) outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun tbl {_} bs idx args k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          let idx' := flattenArg (resolveEnvArg inVD inVE idx)
          let args' := flattenArgs (resolveEnvArgs inVD inVE args)
          .callTable tbl bs (idxArg outVD idx') (idxArgs outVD args')
            (rewriteSpecFlat pk (inVD + bs.length)
              (insertFreshWith (fun _ _ od => .var od) inVD outVD bs inVE)
              inLD inLE (outVD + bs.length) outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun fn {_} bs args k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          let fn' := flattenArg (resolveEnvArg inVD inVE fn)
          let args' := flattenArgs (resolveEnvArgs inVD inVE args)
          .callInd (idxArg outVD fn') bs (idxArgs outVD args')
            (rewriteSpecFlat pk (inVD + bs.length)
              (insertFreshWith (fun _ _ od => .var od) inVD outVD bs inVE)
              inLD inLE (outVD + bs.length) outLD k))
        (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun size align ts body k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt (fun _ => .hlt)
        (fun pb pk =>
          .stackalloc size align ts
            (rewriteSpecFlat pb (inVD + 1) (inVE.insert inVD ⟨i64, .var outVD⟩)
              1 (Trie.empty.insert 0 ⟨ts, .keep 0⟩) (outVD + 1) 1 body)
            (rewriteSpecFlat pk (inVD + ts.length)
              (insertFreshWith (fun _ _ od => .var od) inVD outVD ts inVE)
              inLD inLE (outVD + ts.length) outLD k))
        (fun _ _ _ => .hlt))
    (fun c t e =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt (fun _ => .hlt)
        (fun pt pe =>
          Arg.casesOn (flattenArg (resolveEnvArg inVD inVE c))
            (fun v =>
              .jnz (idxArg outVD (.var v))
                (rewriteSpecFlat pt inVD inVE inLD inLE outVD outLD t)
                (rewriteSpecFlat pe inVD inVE inLD inLE outVD outLD e))
            (fun b =>
              if b then rewriteSpecFlat pt inVD inVE inLD inLE outVD outLD t
              else rewriteSpecFlat pe inVD inVE inLD inLE outVD outLD e))
        (fun _ _ _ => .hlt))
    (fun {ts} j args =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => TFlat rs) plan
        (let args' := flattenArgs (resolveEnvArgs inVD inVE args)
         Option.casesOn (resolveLabel inLD inLE ts j) .hlt fun l =>
           emitSpecLFlat outVD outLD args' l)
        (fun _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun vs =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => TFlat rs) plan
        (.ret (idxArgs outVD (flattenArgs (resolveEnvArgs inVD inVE vs))))
        (fun _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    (fun f {_} args =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => TFlat rs) plan
        (.exit f (idxArgs outVD (flattenArgs (resolveEnvArgs inVD inVE args))))
        (fun _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt))
    .hlt
    (fun {sig} bodies k =>
      TailDup.SpecPlan.casesOn (motive_1 := fun _ => TFlat rs) plan
        .hlt (fun _ => .hlt) (fun _ _ => .hlt)
        (fun acts pbs pk =>
          let outSig := TailDup.specGroupSig acts sig
          let ls := TailDup.buildSpecLabels acts sig (Tup.levels outSig outLD)
          let inLD' := inLD + sig.length
          let inLE' := insertTupEnv inLD inLE ls
          let outLD' := outLD + outSig.length
          .group
            (rewriteSpecBlocksFlat acts pbs inVD inVE inLD' inLE' outVD outLD' bodies)
            (rewriteSpecFlat pk inVD inVE inLD' inLE' outVD outLD' k)))
termination_by structural plan

/-- Native `TFlat` mirror of `TailDup.rewriteSpecBlocks`, structurally recursive on `pbs`. -/
def rewriteSpecBlocksFlat {rs : List Ty}
    (acts : List TailDup.BlockSpecAct) (pbs : TailDup.SpecPlanB)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × TailDup.SpecL KL ts))
    (outVD outLD : Nat) : {sig : List (List Ty)} → TBlocks rs sig →
    TBlocks rs (TailDup.specGroupSig acts sig)
  | [], .nil => mkHltTBlocks (TailDup.specGroupSig acts [])
  | ts :: sig', .cons b bs =>
    List.casesOn
      (motive := fun a => TBlocks rs (TailDup.specGroupSig a (ts :: sig'))) acts
      (mkHltTBlocks (TailDup.specGroupSig [] (ts :: sig')))
      (fun a acts' =>
        TailDup.SpecPlanB.casesOn
          (motive_2 := fun _ => TBlocks rs (TailDup.specGroupSig (a :: acts') (ts :: sig'))) pbs
          (mkHltTBlocks (TailDup.specGroupSig (a :: acts') (ts :: sig')))
          (fun pb pbs' =>
            let origEnv := insertFreshWith (fun _ _ od => .var od) inVD outVD ts inVE
            let cur : TBlocks rs (TailDup.specActSig ts a) :=
              TailDup.BlockSpecAct.casesOn
                (motive := fun x => TBlocks rs (TailDup.specActSig ts x)) a
                (.cons
                  (rewriteSpecFlat pb
                    (inVD + ts.length) origEnv inLD inLE (outVD + ts.length) outLD b)
                  .nil)
                (fun p ty vals keepOrig =>
                  mkSpecCurBlocksFlat keepOrig vals
                    (rewriteSpecFlat pb (inVD + ts.length) origEnv inLD inLE
                      (outVD + ts.length) outLD b)
                    (fun m v =>
                      let ts' := TailDup.specEraseMem m
                      let cloneArgs :=
                        TailDup.specInsertTupMem m (.imm v) (toArgTup (Tup.levels ts' outVD))
                      rewriteSpecFlat pb (inVD + ts.length) (insertTupEnv inVD inVE cloneArgs)
                        inLD inLE (outVD + ts'.length) outLD b)
                    (TailDup.specMember? p ty ts))
            specBlocksAppendFlat cur
              (rewriteSpecBlocksFlat acts' pbs' inVD inVE inLD inLE outVD outLD bs)))
termination_by structural pbs
end

/-- Apply a precomputed `SpecPlan` directly to `tf` if `validateSpecPlanFlat` passes. -/
def constSpecWithPlanFlat (as : List Ty) {rs : List Ty} (plan : TailDup.SpecPlan)
    (tf : TFlat rs) : TFlat rs :=
  if validateSpecPlanFlat plan as.length (initEnv (fun _ _ => .var ()) as) 0 .empty tf then
    rewriteSpecFlat plan as.length (initEnv (fun x _ => .var x) as) 0 .empty as.length 0 tf
  else
    tf

/-- Single native `TFlat` pass of `constSpecOnce`. -/
def constSpecOnceFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs × Bool :=
  let stats := TailDup.collectSpecStats 0 .empty tf
  let plan := TailDup.buildSpecPlan 0 stats tf
  if plan.hasChanges then
    (constSpecWithPlanFlat as plan tf, true)
  else
    (tf, false)

/-- Bounded-iteration native `TFlat` loop matching `Func.constSpecLoop`. -/
def constSpecLoopFlat (as : List Ty) {rs : List Ty} : Nat → TFlat rs → TFlat rs × Bool
  | 0, tf => (tf, false)
  | fuel + 1, tf =>
    let (tf', ch) := constSpecOnceFlat as tf
    if ch then
      let (tf'', _) := constSpecLoopFlat as fuel tf'
      (tf'', true)
    else
      (tf', false)

/-- Native `TFlat` tiny join/tail block duplication matching `reifyFunc (Func.tailDup ...)`. -/
def tailDupFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs)
    (cfg : TailDup.TailDupConfig := {}) : TFlat rs :=
  let tf1 := tailDupLoopFlat as cfg cfg.maxIters tf
  if cfg.constSpec then
    let (tf2, ch) := constSpecLoopFlat as cfg.constSpecIters tf1
    if ch then (tailDupOnceFlat as tf2 cfg).1 else tf2
  else tf1

/-- `TFlatFn` wrapper for `tailDupFlat`. -/
def tailDupFlatFn (f : TFlatFn) (cfg : TailDup.TailDupConfig := {}) : TFlatFn :=
  ⟨f.name, f.as, f.rs, tailDupFlat f.as f.body cfg⟩

/-! ## 2. Native `TFlat` Conditional Branch Threading (`condThreadPassFlat`) -/

open CondThreadOpt

/-- Default fallback operand for out-of-scope variable lookups in `CTOptV` environments. -/
def ctDflt {W : Ty → Type} : ∀ t, Arg (Arg (CTOptV W)) t := fun _ => .var (.var none)

/-- Validation-time label payload matching `CondThreadOpt.ValidL`. -/
structure ValidLFlat (rs : List Ty) (ts : List Ty) where
  target : CTTarget UnitV (fun _ => Unit) ts
  inlineOk? : Tup (Arg (CTOptV UnitV)) ts → Bool

/-- Rewriter-time label payload matching `CondThreadOpt.CTLabel K KL rs ts` using output-depth
closures for `inline?`. -/
structure CTLabelFlat (rs : List Ty) (ts : List Ty) where
  target : CTTarget K KL ts
  inline? : Nat → Nat → Tup (Arg (CTOptV K)) ts → Option (TFlat rs)

/-- Build a `CTLabelFlat` without head-inlining (`inline? := none`). -/
def CTLabelFlat.noInline {rs : List Ty} {ts : List Ty} (t : CTTarget K KL ts) :
    CTLabelFlat rs ts :=
  ⟨t, fun _ _ _ => none⟩

/-- Native `TFlat` emission for a `CTTarget K KL ts` at output depth `(outVD, outLD)`. -/
def emitCTTargetFlat {rs : List Ty} {ts : List Ty} (outVD outLD : Nat)
    (args : Tup (Arg (CTOptV K)) ts) (tgt : CTTarget K KL ts) : TFlat rs :=
  CTTarget.casesOn (motive := fun _ => TFlat rs) tgt
    (fun l =>
      Option.casesOn (toRealArgs? args) .hlt fun ra =>
        .jump (idxLabel outLD l) (idxArgs outVD ra))
    .hlt
    (fun m lT? lF? lD? =>
      Arg.casesOn (getTupMem m args)
        (fun optV =>
          Option.casesOn optV .hlt fun v =>
            Option.casesOn lD?
              (Option.casesOn lT? .hlt fun lT =>
                Option.casesOn lF? .hlt fun lF =>
                  Option.casesOn (toRealArgs? (dropTupMem m args)) .hlt fun ra =>
                    .jnz (idxArg outVD (.var v))
                      (.jump (idxLabel outLD lT) (idxArgs outVD ra))
                      (.jump (idxLabel outLD lF) (idxArgs outVD ra)))
              (fun lD =>
                Option.casesOn (toRealArgs? args) .hlt fun ra =>
                  .jump (idxLabel outLD lD) (idxArgs outVD ra)))
        (fun b =>
          Option.casesOn (if b then lT? else lF?) .hlt fun l =>
            Option.casesOn (toRealArgs? (dropTupMem m args)) .hlt fun ra =>
              .jump (idxLabel outLD l) (idxArgs outVD ra)))

/-- Emit a `.jump` through a `CTLabelFlat` at output depth `(outVD, outLD)`. -/
def CTLabelFlat.emitJump {rs : List Ty} {ts : List Ty} (tryInline : Bool)
    (j : CTLabelFlat rs ts) (outVD outLD : Nat) (args : Tup (Arg (CTOptV K)) ts) : TFlat rs :=
  if tryInline then
    Option.casesOn (j.inline? outVD outLD args) (emitCTTargetFlat outVD outLD args j.target) id
  else
    emitCTTargetFlat outVD outLD args j.target

/-- Native `TFlat` head constant/copy reduction matching `CondThreadOpt.peelThreadHead`. -/
def peelThreadHeadFlat {W : Ty → Type} {rs : List Ty}
    (fuel : Nat) (res : Bool) (p : CTPlan) (inVD : Nat)
    (inVE : Trie ((t : Ty) × Arg (CTOptV W) t)) (tf : TFlat rs) :
    Bool × CTPlan × Nat × Trie ((t : Ty) × Arg (CTOptV W) t) × TFlat rs :=
  let R := Bool × CTPlan × Nat × Trie ((t : Ty) × Arg (CTOptV W) t) × TFlat rs
  let stop : R := (res, p, inVD, inVE, tf)
  Nat.casesOn fuel stop fun fuel' =>
    CTPlan.casesOn (motive_1 := fun _ => R) p
      stop
      (fun pk =>
        TFlat.casesOn (motive_1 := fun _ => R) tf
          (fun {dts} op k =>
            let args' := flattenArgs (resolveEnvArgs inVD inVE op.args ctDflt)
            Option.casesOn (evalThreadLet? op.code args') stop fun out =>
              peelThreadHeadFlat fuel' res pk (inVD + dts.length) (insertTupEnv inVD inVE out) k)
          (fun _ _ => stop) (fun _ _ => stop) (fun _ _ _ => stop) (fun {_} _ _ _ => stop)
          (fun _ {_} _ _ _ _ => stop) (fun _ {_} _ _ _ _ => stop) (fun _ {_} _ _ _ => stop)
          (fun _ _ _ _ _ => stop) (fun _ _ _ => stop) (fun {_} _ _ => stop)
          (fun _ => stop) (fun _ {_} _ => stop) stop (fun {_} _ _ => stop))
      (fun pt pe =>
        TFlat.casesOn (motive_1 := fun _ => R) tf
          (fun {_} _ _ => stop) (fun _ _ => stop) (fun _ _ => stop) (fun _ _ _ => stop)
          (fun {_} _ _ _ => stop) (fun _ {_} _ _ _ _ => stop) (fun _ {_} _ _ _ _ => stop)
          (fun _ {_} _ _ _ => stop) (fun _ _ _ _ _ => stop)
          (fun c t e =>
            Arg.casesOn (flattenArg (resolveEnvArg inVD inVE c ctDflt))
              (fun _ => stop)
              (fun b =>
                if b then peelThreadHeadFlat fuel' true pt inVD inVE t
                else peelThreadHeadFlat fuel' true pe inVD inVE e))
          (fun {_} _ _ => stop) (fun _ => stop) (fun _ {_} _ => stop) stop (fun {_} _ _ => stop))
      (fun _ => stop)
      (fun _ _ _ => stop)
termination_by structural fuel

/-- Native `TFlat` validator for `.group`-free inline snippets matching
`CondThreadOpt.validateInline`, parameterized over label validity check `checkJ` and
structurally recursive on `plan`. -/
def validateInlineFlat {W : Ty → Type} {LFlat : List Ty → Type} {rs : List Ty}
    (checkJ : ∀ {ts : List Ty}, LFlat ts → Tup (Arg (CTOptV W)) ts → Bool)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × LFlat ts))
    (budget : Nat) (plan : CTPlan) (inVD : Nat)
    (inVE : Trie ((t : Ty) × Arg (CTOptV W) t)) (tf : TFlat rs) : Option Nat :=
  let inc (o : Option Nat) : Option Nat := o.map (· + 1)
  Nat.casesOn budget none fun b =>
    TFlat.casesOn (motive_1 := fun _ => Option Nat) tf
      (fun {dts} op k =>
        CTPlan.casesOn (motive_1 := fun _ => Option Nat) plan none
          (fun pk =>
            let args' := flattenArgs (resolveEnvArgs inVD inVE op.args ctDflt)
            Option.casesOn (evalThreadLet? op.code args')
              (inc (validateInlineFlat checkJ inLD inLE b pk (inVD + dts.length)
                (insertTupEnv inVD inVE (noneArgTup dts)) k))
              (fun out =>
                validateInlineFlat checkJ inLD inLE (b + 1) pk (inVD + dts.length)
                  (insertTupEnv inVD inVE out) k))
          (fun _ _ => none) (fun _ => none) (fun _ _ _ => none))
      (fun _ k =>
        CTPlan.casesOn (motive_1 := fun _ => Option Nat) plan none
          (fun pk => inc (validateInlineFlat checkJ inLD inLE b pk (inVD + 1)
            (inVE.insert inVD ⟨i64, .var none⟩) k))
          (fun _ _ => none) (fun _ => none) (fun _ _ _ => none))
      (fun _ k =>
        CTPlan.casesOn (motive_1 := fun _ => Option Nat) plan none
          (fun pk => inc (validateInlineFlat checkJ inLD inLE b pk (inVD + 1)
            (inVE.insert inVD ⟨i64, .var none⟩) k))
          (fun _ _ => none) (fun _ => none) (fun _ _ _ => none))
      (fun t _ k =>
        CTPlan.casesOn (motive_1 := fun _ => Option Nat) plan none
          (fun pk => inc (validateInlineFlat checkJ inLD inLE b pk (inVD + 1)
            (inVE.insert inVD ⟨t, .var none⟩) k))
          (fun _ _ => none) (fun _ => none) (fun _ _ _ => none))
      (fun {_} _ _ k =>
        CTPlan.casesOn (motive_1 := fun _ => Option Nat) plan none
          (fun pk => inc (validateInlineFlat checkJ inLD inLE b pk inVD inVE k))
          (fun _ _ => none) (fun _ => none) (fun _ _ _ => none))
      (fun _ {_} bs _ k _ =>
        CTPlan.casesOn (motive_1 := fun _ => Option Nat) plan none
          (fun pk => inc (validateInlineFlat checkJ inLD inLE b pk (inVD + bs.length)
            (insertTupEnv inVD inVE (noneArgTup bs)) k))
          (fun _ _ => none) (fun _ => none) (fun _ _ _ => none))
      (fun _ {_} bs _ _ k =>
        CTPlan.casesOn (motive_1 := fun _ => Option Nat) plan none
          (fun pk => inc (validateInlineFlat checkJ inLD inLE b pk (inVD + bs.length)
            (insertTupEnv inVD inVE (noneArgTup bs)) k))
          (fun _ _ => none) (fun _ => none) (fun _ _ _ => none))
      (fun _ {_} bs _ k =>
        CTPlan.casesOn (motive_1 := fun _ => Option Nat) plan none
          (fun pk => inc (validateInlineFlat checkJ inLD inLE b pk (inVD + bs.length)
            (insertTupEnv inVD inVE (noneArgTup bs)) k))
          (fun _ _ => none) (fun _ => none) (fun _ _ _ => none))
      (fun _ _ _ _ _ => none)
      (fun c t e =>
        CTPlan.casesOn (motive_1 := fun _ => Option Nat) plan none (fun _ => none)
          (fun pt pe =>
            Arg.casesOn (flattenArg (resolveEnvArg inVD inVE c ctDflt))
              (fun _ => do
                let st ← validateInlineFlat checkJ inLD inLE b pt inVD inVE t
                let se ← validateInlineFlat checkJ inLD inLE (b - st) pe inVD inVE e
                pure (1 + st + se))
              (fun bv =>
                if bv then validateInlineFlat checkJ inLD inLE (b + 1) pt inVD inVE t
                else validateInlineFlat checkJ inLD inLE (b + 1) pe inVD inVE e))
          (fun _ => none) (fun _ _ _ => none))
      (fun {ts} j args =>
        CTPlan.casesOn (motive_1 := fun _ => Option Nat) plan none (fun _ => none) (fun _ _ => none)
          (fun _ =>
            let args' := flattenArgs (resolveEnvArgs inVD inVE args ctDflt)
            Option.casesOn (resolveLabel inLD inLE ts j) none fun jl =>
              if checkJ jl args' then some 1 else none)
          (fun _ _ _ => none))
      (fun _ =>
        CTPlan.casesOn (motive_1 := fun _ => Option Nat) plan
          (some 1) (fun _ => none) (fun _ _ => none) (fun _ => none) (fun _ _ _ => none))
      (fun _ {_} _ =>
        CTPlan.casesOn (motive_1 := fun _ => Option Nat) plan
          (some 1) (fun _ => none) (fun _ _ => none) (fun _ => none) (fun _ _ _ => none))
      (CTPlan.casesOn (motive_1 := fun _ => Option Nat) plan
        (some 1) (fun _ => none) (fun _ _ => none) (fun _ => none) (fun _ _ _ => none))
      (fun {_} _ _ => none)
termination_by structural plan

/-- Non-`.group` single-pass native `TFlat` rewriter for validated inline snippets matching
`CondThreadOpt.rewriteCTInline`, structurally recursive on `plan`. -/
def rewriteCTInlineFlat {rs : List Ty}
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CTLabelFlat rs ts))
    (plan : CTPlan) (inVD : Nat) (inVE : Trie ((t : Ty) × Arg (CTOptV K) t))
    (outVD outLD : Nat) (tf : TFlat rs) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun {dts} op k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          let args' := flattenArgs (resolveEnvArgs inVD inVE op.args ctDflt)
          Option.casesOn (evalThreadLet? op.code args')
            (Option.casesOn (toRealArgs? args') .hlt fun rargs =>
              .let_ ⟨op.code, idxArgs outVD rargs⟩
                (rewriteCTInlineFlat inLD inLE pk (inVD + dts.length)
                  (insertFreshWith (fun _ _ od => .var (some od)) inVD outVD dts inVE)
                  (outVD + dts.length) outLD k))
            (fun out =>
              rewriteCTInlineFlat inLD inLE pk (inVD + dts.length) (insertTupEnv inVD inVE out)
                outVD outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun sym k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          .roAddr sym
            (rewriteCTInlineFlat inLD inLE pk (inVD + 1)
              (inVE.insert inVD ⟨i64, .var (some outVD)⟩) (outVD + 1) outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun sym k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          .fnAddr sym
            (rewriteCTInlineFlat inLD inLE pk (inVD + 1)
              (inVE.insert inVD ⟨i64, .var (some outVD)⟩) (outVD + 1) outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun t a k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          Option.casesOn (toRealArg? (flattenArg (resolveEnvArg inVD inVE a ctDflt))) .hlt fun ra =>
            .load t (idxArg outVD ra)
              (rewriteCTInlineFlat inLD inLE pk (inVD + 1)
                (inVE.insert inVD ⟨t, .var (some outVD)⟩) (outVD + 1) outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun {_} v a k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          Option.casesOn (toRealArg? (flattenArg (resolveEnvArg inVD inVE v ctDflt))) .hlt fun rv =>
            Option.casesOn (toRealArg? (flattenArg (resolveEnvArg inVD inVE a ctDflt))) .hlt
              fun ra =>
                .store (idxArg outVD rv) (idxArg outVD ra)
                  (rewriteCTInlineFlat inLD inLE pk inVD inVE outVD outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun f {_} bs args k h =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          Option.casesOn (toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt))) .hlt
            fun rargs =>
              .call f bs (hint := h) (idxArgs outVD rargs)
                (rewriteCTInlineFlat inLD inLE pk (inVD + bs.length)
                  (insertFreshWith (fun _ _ od => .var (some od)) inVD outVD bs inVE)
                  (outVD + bs.length) outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun tbl {_} bs idx args k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          Option.casesOn (toRealArg? (flattenArg (resolveEnvArg inVD inVE idx ctDflt))) .hlt
            fun ridx =>
              Option.casesOn (toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt))) .hlt
                fun rargs =>
                  .callTable tbl bs (idxArg outVD ridx) (idxArgs outVD rargs)
                    (rewriteCTInlineFlat inLD inLE pk (inVD + bs.length)
                      (insertFreshWith (fun _ _ od => .var (some od)) inVD outVD bs inVE)
                      (outVD + bs.length) outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun fn {_} bs args k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          Option.casesOn (toRealArg? (flattenArg (resolveEnvArg inVD inVE fn ctDflt))) .hlt
            fun rfn =>
              Option.casesOn (toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt))) .hlt
                fun rargs =>
                  .callInd (idxArg outVD rfn) bs (idxArgs outVD rargs)
                    (rewriteCTInlineFlat inLD inLE pk (inVD + bs.length)
                      (insertFreshWith (fun _ _ od => .var (some od)) inVD outVD bs inVE)
                      (outVD + bs.length) outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun _ _ _ _ _ => .hlt)
    (fun c t e =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt (fun _ => .hlt)
        (fun pt pe =>
          Arg.casesOn (flattenArg (resolveEnvArg inVD inVE c ctDflt))
            (fun optV =>
              Option.casesOn optV .hlt fun v =>
                .jnz (idxArg outVD (.var v))
                  (rewriteCTInlineFlat inLD inLE pt inVD inVE outVD outLD t)
                  (rewriteCTInlineFlat inLD inLE pe inVD inVE outVD outLD e))
            (fun b =>
              if b then rewriteCTInlineFlat inLD inLE pt inVD inVE outVD outLD t
              else rewriteCTInlineFlat inLD inLE pe inVD inVE outVD outLD e))
        (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun {ts} j args =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt (fun _ => .hlt) (fun _ _ => .hlt)
        (fun _ =>
          let args' := flattenArgs (resolveEnvArgs inVD inVE args ctDflt)
          Option.casesOn (resolveLabel inLD inLE ts j) .hlt fun jl =>
            if jl.target.canEmit args' then emitCTTargetFlat outVD outLD args' jl.target
            else (jl.inline? outVD outLD args').getD .hlt)
        (fun _ _ _ => .hlt))
    (fun vs =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan
        (Option.casesOn (toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE vs ctDflt))) .hlt
          fun rvs => .ret (idxArgs outVD rvs))
        (fun _ => .hlt) (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun f {_} args =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan
        (Option.casesOn (toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt))) .hlt
          fun rargs => .exit f (idxArgs outVD rargs))
        (fun _ => .hlt) (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    .hlt
    (fun {_} _ _ => .hlt)
termination_by structural plan

/-- Build validation-time `ValidLFlat` targets matching `CondThreadOpt.validTargets`. -/
def validTargetsFlat {rs : List Ty} (acts : List BlockAct) (sig : List (List Ty)) :
    Tup (ValidLFlat rs) sig :=
  List.casesOn (motive := fun s => Tup (ValidLFlat rs) s) sig () fun ts sig' =>
    List.casesOn acts
      (⟨.keep (), fun _ => false⟩, validTargetsFlat [] sig')
      fun a acts' =>
        let tgt : CTTarget UnitV (fun _ => Unit) ts := match a with
          | .keep true _ => .keep ()
          | .keep false _ => .dead
          | .splitBool p keepT keepF keepDisp _ _ =>
            match splitMember? p ts with
            | none => .keep ()
            | some m =>
              .split m (if keepT then some () else none) (if keepF then some () else none)
                (if keepDisp then some () else none)
        (⟨tgt, fun _ => false⟩, validTargetsFlat acts' sig')
termination_by structural sig

/-- Attach validation-time inline checks onto a `ValidLFlat` matching
`CondThreadOpt.tryMakeInlineLabel` (`V := UnitV`, `L := fun _ => Unit`). -/
def tryMakeValidInlineFlat {rs ts : List Ty} (inVD : Nat)
    (inVE : Trie ((t : Ty) × Arg (CTOptV UnitV) t))
    (inLD : Nat) (inLE : Trie ((ts' : List Ty) × ValidLFlat rs ts'))
    (act : BlockAct) (pb : CTPlan) (b : TFlat rs) (l : ValidLFlat rs ts) : ValidLFlat rs ts :=
  let checkJ : ∀ {ts' : List Ty}, ValidLFlat rs ts' → Tup (Arg (CTOptV UnitV)) ts' → Bool :=
    fun jl a => jl.target.canEmit a || jl.inlineOk? a
  BlockAct.casesOn act
    (fun _ allowTh =>
      if allowTh then
        ⟨l.target, fun args =>
          let (res, p', inVD', inVE', tf') :=
            peelThreadHeadFlat 4 false pb (inVD + ts.length) (insertTupEnv inVD inVE args) b
          let budget := if res then 8 else 3
          (validateInlineFlat checkJ inLD inLE budget p' inVD' inVE' tf').isSome⟩
      else l)
    (fun _ _ _ _ inlT inlF =>
      if inlT || inlF then
        ⟨l.target, fun args =>
          let (res, p', inVD', inVE', tf') :=
            peelThreadHeadFlat 4 false pb (inVD + ts.length) (insertTupEnv inVD inVE args) b
          res && (validateInlineFlat checkJ inLD inLE 8 p' inVD' inVE' tf').isSome⟩
      else l)

/-- Attach validation-time inline checks across a block list matching
`CondThreadOpt.attachInlines`. -/
def attachValidInlinesFlat {rs : List Ty} (inVD : Nat)
    (inVE : Trie ((t : Ty) × Arg (CTOptV UnitV) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × ValidLFlat rs ts))
    (acts : List BlockAct) (pbs : CTPlanB) : {sig : List (List Ty)} →
    TBlocks rs sig → Tup (ValidLFlat rs) sig → Tup (ValidLFlat rs) sig
  | [], .nil, () => ()
  | _ :: _, .cons b bs, (l, ls) =>
    List.casesOn acts (l, attachValidInlinesFlat inVD inVE inLD inLE [] .nil bs ls) fun a acts' =>
      CTPlanB.casesOn (motive_2 := fun _ => Tup (ValidLFlat rs) (_ :: _)) pbs
        (l, attachValidInlinesFlat inVD inVE inLD inLE [] .nil bs ls)
        fun pb pbs' =>
          (tryMakeValidInlineFlat inVD inVE inLD inLE a pb b l,
           attachValidInlinesFlat inVD inVE inLD inLE acts' pbs' bs ls)

mutual
/-- Native `TFlat` structural validator matching `CondThreadOpt.validateCTPlan`,
structurally recursive on `plan`. -/
def validateCTPlanFlat {rs : List Ty} (plan : CTPlan)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg (CTOptV UnitV) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × ValidLFlat rs ts)) (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {dts} op k =>
      CTPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk =>
          let args' := flattenArgs (resolveEnvArgs inVD inVE op.args ctDflt)
          Option.casesOn (evalThreadLet? op.code args')
            (validateCTPlanFlat pk (inVD + dts.length)
              (insertTupEnv inVD inVE (toOptArgTup (Tup.units dts))) inLD inLE k)
            (fun out =>
              validateCTPlanFlat pk (inVD + dts.length) (insertTupEnv inVD inVE out) inLD inLE k))
        (fun _ _ => false) (fun _ => false) (fun _ _ _ => false))
    (fun _ k =>
      CTPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk =>
          validateCTPlanFlat pk (inVD + 1) (inVE.insert inVD ⟨i64, .var (some ())⟩) inLD inLE k)
        (fun _ _ => false) (fun _ => false) (fun _ _ _ => false))
    (fun _ k =>
      CTPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk =>
          validateCTPlanFlat pk (inVD + 1) (inVE.insert inVD ⟨i64, .var (some ())⟩) inLD inLE k)
        (fun _ _ => false) (fun _ => false) (fun _ _ _ => false))
    (fun t _ k =>
      CTPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk =>
          validateCTPlanFlat pk (inVD + 1) (inVE.insert inVD ⟨t, .var (some ())⟩) inLD inLE k)
        (fun _ _ => false) (fun _ => false) (fun _ _ _ => false))
    (fun {_} _ _ k =>
      CTPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk => validateCTPlanFlat pk inVD inVE inLD inLE k)
        (fun _ _ => false) (fun _ => false) (fun _ _ _ => false))
    (fun _ {_} bs _ k _ =>
      CTPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk =>
          validateCTPlanFlat pk (inVD + bs.length)
            (insertTupEnv inVD inVE (toOptArgTup (Tup.units bs))) inLD inLE k)
        (fun _ _ => false) (fun _ => false) (fun _ _ _ => false))
    (fun _ {_} bs _ _ k =>
      CTPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk =>
          validateCTPlanFlat pk (inVD + bs.length)
            (insertTupEnv inVD inVE (toOptArgTup (Tup.units bs))) inLD inLE k)
        (fun _ _ => false) (fun _ => false) (fun _ _ _ => false))
    (fun _ {_} bs _ k =>
      CTPlan.casesOn (motive_1 := fun _ => Bool) plan false
        (fun pk =>
          validateCTPlanFlat pk (inVD + bs.length)
            (insertTupEnv inVD inVE (toOptArgTup (Tup.units bs))) inLD inLE k)
        (fun _ _ => false) (fun _ => false) (fun _ _ _ => false))
    (fun _ _ ts body k =>
      CTPlan.casesOn (motive_1 := fun _ => Bool) plan false (fun _ => false)
        (fun pb pk =>
          validateCTPlanFlat pb (inVD + 1) (inVE.insert inVD ⟨i64, .var (some ())⟩)
            1 (Trie.empty.insert 0 ⟨ts, ⟨.keep (), fun _ => false⟩⟩) body &&
          validateCTPlanFlat pk (inVD + ts.length)
            (insertTupEnv inVD inVE (toOptArgTup (Tup.units ts))) inLD inLE k)
        (fun _ => false) (fun _ _ _ => false))
    (fun c t e =>
      CTPlan.casesOn (motive_1 := fun _ => Bool) plan false (fun _ => false)
        (fun pt pe =>
          Arg.casesOn (flattenArg (resolveEnvArg inVD inVE c ctDflt))
            (fun _ =>
              validateCTPlanFlat pt inVD inVE inLD inLE t &&
              validateCTPlanFlat pe inVD inVE inLD inLE e)
            (fun b =>
              if b then validateCTPlanFlat pt inVD inVE inLD inLE t
              else validateCTPlanFlat pe inVD inVE inLD inLE e))
        (fun _ => false) (fun _ _ _ => false))
    (fun {ts} j args =>
      CTPlan.casesOn (motive_1 := fun _ => Bool) plan false (fun _ => false) (fun _ _ => false)
        (fun tryInl =>
          let args' := flattenArgs (resolveEnvArgs inVD inVE args ctDflt)
          Option.casesOn (resolveLabel inLD inLE ts j) false fun jl =>
            if tryInl then jl.inlineOk? args' || jl.target.canEmit args'
            else jl.target.canEmit args')
        (fun _ _ _ => false))
    (fun _ =>
      CTPlan.casesOn (motive_1 := fun _ => Bool) plan
        true (fun _ => false) (fun _ _ => false) (fun _ => false) (fun _ _ _ => false))
    (fun _ {_} _ =>
      CTPlan.casesOn (motive_1 := fun _ => Bool) plan
        true (fun _ => false) (fun _ _ => false) (fun _ => false) (fun _ _ _ => false))
    (CTPlan.casesOn (motive_1 := fun _ => Bool) plan
      true (fun _ => false) (fun _ _ => false) (fun _ => false) (fun _ _ _ => false))
    (fun {sig} bodies k =>
      CTPlan.casesOn (motive_1 := fun _ => Bool) plan
        false (fun _ => false) (fun _ _ => false) (fun _ => false)
        (fun acts pbs pk =>
          let lsNoInl := validTargetsFlat acts sig
          let inLD' := inLD + sig.length
          let inLENoInl := insertTupEnv inLD inLE lsNoInl
          let lsBody := attachValidInlinesFlat inVD inVE inLD' inLENoInl acts pbs bodies lsNoInl
          let inLEBody := insertTupEnv inLD inLE lsBody
          validateCTBlocksFlat acts pbs inVD inVE inLD' inLEBody bodies &&
          validateCTPlanFlat pk inVD inVE inLD' inLEBody k))
termination_by structural plan

/-- Validate block branches matching `CondThreadOpt.validateCTBlocks`, structurally recursive on
`pbs`. -/
def validateCTBlocksFlat {rs : List Ty} (acts : List BlockAct) (pbs : CTPlanB)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg (CTOptV UnitV) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × ValidLFlat rs ts)) :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | [], .nil =>
    List.casesOn acts
      (CTPlanB.casesOn (motive_2 := fun _ => Bool) pbs true fun _ _ => false)
      (fun _ _ => false)
  | ts :: _, .cons b bs =>
    List.casesOn acts false fun a acts' =>
      CTPlanB.casesOn (motive_2 := fun _ => Bool) pbs false fun pb pbs' =>
        let bodyOk : Bool :=
          BlockAct.casesOn a
            (fun keepB _ =>
              if keepB then
                validateCTPlanFlat pb (inVD + ts.length)
                  (insertTupEnv inVD inVE (toOptArgTup (Tup.units ts))) inLD inLE b
              else true)
            (fun p keepT keepF _ _ _ =>
              Option.casesOn (splitMember? p ts)
                (validateCTPlanFlat pb (inVD + ts.length)
                  (insertTupEnv inVD inVE (toOptArgTup (Tup.units ts))) inLD inLE b)
                fun m =>
                  let argsBase := toOptArgTup (Tup.units (eraseMem m))
                  (!keepT || validateCTPlanFlat pb (inVD + ts.length)
                    (insertTupEnv inVD inVE (insertTupMem m (.imm true) argsBase)) inLD inLE b) &&
                  (!keepF || validateCTPlanFlat pb (inVD + ts.length)
                    (insertTupEnv inVD inVE (insertTupMem m (.imm false) argsBase)) inLD inLE b))
        validateAct ts a && bodyOk && validateCTBlocksFlat acts' pbs' inVD inVE inLD inLE bs
termination_by structural pbs
end

/-- Build `Tup (CTLabelFlat rs) sig` without `inline?`, matching `CondThreadOpt.buildTargets`. -/
def buildTargetsFlat {rs : List Ty} (acts : List BlockAct) (sig : List (List Ty)) :
    Tup KL (threadSig acts sig) → Tup (CTLabelFlat rs) sig :=
  List.casesOn
    (motive := fun s => Tup KL (threadSig acts s) → Tup (CTLabelFlat rs) s) sig
    (fun _ => ())
    (fun ts sig' =>
      List.casesOn
        (motive := fun a => Tup KL (threadSig a (ts :: sig')) → Tup (CTLabelFlat rs) (ts :: sig'))
        acts
        (fun xs => (CTLabelFlat.noInline (.keep xs.1), buildTargetsFlat [] sig' xs.2))
        (fun a acts' js =>
          let (headJs, tailJs) := splitLabelTup (actSig ts a) (threadSig acts' sig') js
          (CTLabelFlat.noInline (mkActTarget ts a headJs), buildTargetsFlat acts' sig' tailJs)))
termination_by structural sig

/-- Attach depth-1 `inline?` closure onto a `CTLabelFlat` matching
`CondThreadOpt.tryMakeInlineLabel`. -/
def tryMakeInlineLabelFlat {rs ts : List Ty} (inVD : Nat)
    (inVE : Trie ((t : Ty) × Arg (CTOptV K) t))
    (inLD : Nat) (inLE : Trie ((ts' : List Ty) × CTLabelFlat rs ts'))
    (act : BlockAct) (pb : CTPlan) (b : TFlat rs) (l : CTLabelFlat rs ts) : CTLabelFlat rs ts :=
  let checkJ : ∀ {ts' : List Ty}, CTLabelFlat rs ts' → Tup (Arg (CTOptV K)) ts' → Bool :=
    fun jl a => jl.target.canEmit a || (jl.inline? 0 0 a).isSome
  BlockAct.casesOn act
    (fun _ allowTh =>
      if allowTh then
        ⟨l.target, fun ovd old args =>
          let (res, p', inVD', inVE', tf') :=
            peelThreadHeadFlat 4 false pb (inVD + ts.length) (insertTupEnv inVD inVE args) b
          let budget := if res then 8 else 3
          if (validateInlineFlat checkJ inLD inLE budget p' inVD' inVE' tf').isSome then
            some (rewriteCTInlineFlat inLD inLE p' inVD' inVE' ovd old tf')
          else none⟩
      else l)
    (fun _ _ _ _ inlT inlF =>
      if inlT || inlF then
        ⟨l.target, fun ovd old args =>
          let (res, p', inVD', inVE', tf') :=
            peelThreadHeadFlat 4 false pb (inVD + ts.length) (insertTupEnv inVD inVE args) b
          if res && (validateInlineFlat checkJ inLD inLE 8 p' inVD' inVE' tf').isSome then
            some (rewriteCTInlineFlat inLD inLE p' inVD' inVE' ovd old tf')
          else none⟩
      else l)

/-- Attach `inline?` closures onto `lsNoInl` matching `CondThreadOpt.attachInlines`. -/
def attachInlinesFlat {rs : List Ty} (inVD : Nat)
    (inVE : Trie ((t : Ty) × Arg (CTOptV K) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CTLabelFlat rs ts))
    (acts : List BlockAct) (pbs : CTPlanB) : {sig : List (List Ty)} →
    TBlocks rs sig → Tup (CTLabelFlat rs) sig → Tup (CTLabelFlat rs) sig
  | [], .nil, () => ()
  | _ :: _, .cons b bs, (l, ls) =>
    List.casesOn acts (l, attachInlinesFlat inVD inVE inLD inLE [] .nil bs ls) fun a acts' =>
      CTPlanB.casesOn (motive_2 := fun _ => Tup (CTLabelFlat rs) (_ :: _)) pbs
        (l, attachInlinesFlat inVD inVE inLD inLE [] .nil bs ls)
        fun pb pbs' =>
          (tryMakeInlineLabelFlat inVD inVE inLD inLE a pb b l,
           attachInlinesFlat inVD inVE inLD inLE acts' pbs' bs ls)

/-- Concatenate two `TBlocks` lists matching `CondThreadOpt.blocksAppend`. -/
def tblocksAppend {rs : List Ty}
    {s₁ s₂ : List (List Ty)} (bs₁ : TBlocks rs s₁) (bs₂ : TBlocks rs s₂) :
    TBlocks rs (s₁ ++ s₂) :=
  TBlocks.casesOn (motive_2 := fun s _ => TBlocks rs (s ++ s₂)) bs₁ bs₂
    fun {_} {_} b tl => .cons b (tblocksAppend tl bs₂)
termination_by structural bs₁

/-- Prepend a block conditionally matching `CondThreadOpt.condConsBlock`. -/
def condConsTBlock {rs : List Ty} {ts : List Ty} (b : Bool) (blk : Unit → TFlat rs)
    {rest : List (List Ty)} (tl : TBlocks rs rest) :
    TBlocks rs ((if b then [ts] else []) ++ rest) :=
  Bool.casesOn (motive := fun b => TBlocks rs ((if b then [ts] else []) ++ rest)) b
    tl (.cons (blk ()) tl)

/-- Assemble transformed `TBlocks` for a `.splitBool` block matching
`CondThreadOpt.mkSplitBlocks`. -/
def mkSplitBlocksFlat {rs ts : List Ty} (m : Member .bool ts) (keepDisp keepT keepF : Bool)
    (lbl : CTLabelFlat rs ts) (outVD outLD : Nat)
    (rwT rwF : TFlat rs) : TBlocks rs (splitSig keepDisp keepT keepF ts (eraseMem m)) :=
  condConsTBlock keepDisp (fun () =>
    CTTarget.casesOn (motive := fun _ => TFlat rs) lbl.target (fun _ => .hlt) .hlt
      fun m' lT? lF? _ =>
        Option.casesOn lT? .hlt fun lT =>
          Option.casesOn lF? .hlt fun lF =>
            let outVD' := outVD + ts.length
            let xs := Tup.levels ts outVD
            let args' := dropTupMem m' (toArgTup xs)
            .jnz (idxArg outVD' (.var (getTupMem m' xs)))
              (.jump (idxLabel outLD lT) (idxArgs outVD' args'))
              (.jump (idxLabel outLD lF) (idxArgs outVD' args')))
    (condConsTBlock keepT (fun () => rwT)
      (condConsTBlock keepF (fun () => rwF) .nil))

/-- Helper for `rewriteCTBlocksFlat` indexed on `splitMember? p ts`. -/
def mkSplitCurBlocksFlat {rs ts : List Ty} (keepT keepF keepDisp : Bool)
    (l : CTLabelFlat rs ts) (outVD outLD : Nat) (rwId : TFlat rs)
    (rwSplit : (m : Member .bool ts) → Bool → TFlat rs)
    (sp : Option (Member .bool ts)) : TBlocks rs (splitMemberSig ts keepT keepF keepDisp sp) :=
  Option.casesOn
    (motive := fun o => TBlocks rs (splitMemberSig ts keepT keepF keepDisp o)) sp
    (.cons rwId .nil)
    (fun m => mkSplitBlocksFlat m keepDisp keepT keepF l outVD outLD
      (rwSplit m true) (rwSplit m false))

mutual
/-- Emit all transformed blocks of a `.group` matching `CondThreadOpt.rewriteCTBlocks`,
handling mismatched `.nil` lengths via `mkHltTBlocks` so recursion is strictly structural on
`pbs`. -/
def rewriteCTBlocksFlat {rs : List Ty}
    (acts : List BlockAct) (pbs : CTPlanB)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg (CTOptV K) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CTLabelFlat rs ts))
    (outVD outLD : Nat) : {sig : List (List Ty)} → TBlocks rs sig →
    Tup (CTLabelFlat rs) sig → TBlocks rs (threadSig acts sig)
  | [], .nil, () => mkHltTBlocks (threadSig acts [])
  | ts :: sig', .cons b bs, (l, ls') =>
    List.casesOn
      (motive := fun a => TBlocks rs (threadSig a (ts :: sig'))) acts
      (mkHltTBlocks (threadSig [] (ts :: sig')))
      (fun a acts' =>
        CTPlanB.casesOn
          (motive_2 := fun _ => TBlocks rs (threadSig (a :: acts') (ts :: sig'))) pbs
          (mkHltTBlocks (threadSig (a :: acts') (ts :: sig')))
          (fun pb pbs' =>
            let cur : TBlocks rs (actSig ts a) :=
              BlockAct.casesOn
                (motive := fun x => TBlocks rs (actSig ts x)) a
                (fun keepB _ =>
                  Bool.casesOn
                    (motive := fun kb => TBlocks rs (actSig ts (.keep kb _))) keepB
                    .nil
                    (.cons
                      (rewriteCTFlat pb (inVD + ts.length)
                        (insertFreshWith (fun _ _ od => .var (some od)) inVD outVD ts inVE)
                        inLD inLE (outVD + ts.length) outLD b)
                      .nil))
                (fun p keepT keepF keepDisp _ _ =>
                  mkSplitCurBlocksFlat keepT keepF keepDisp l outVD outLD
                    (rewriteCTFlat pb (inVD + ts.length)
                      (insertFreshWith (fun _ _ od => .var (some od)) inVD outVD ts inVE)
                      inLD inLE (outVD + ts.length) outLD b)
                    (fun m bVal =>
                      let args :=
                        insertTupMem m (.imm bVal) (toOptArgTup (Tup.levels (eraseMem m) outVD))
                      rewriteCTFlat pb (inVD + ts.length) (insertTupEnv inVD inVE args)
                        inLD inLE (outVD + (eraseMem m).length) outLD b)
                    (splitMember? p ts))
            tblocksAppend cur
              (rewriteCTBlocksFlat acts' pbs' inVD inVE inLD inLE outVD outLD bs ls')))
termination_by structural pbs

/-- Single-pass native `TFlat` rewriter matching `CondThreadOpt.rewriteCTAux`, structurally
recursive on `plan`. -/
def rewriteCTFlat {rs : List Ty} (plan : CTPlan)
    (inVD : Nat) (inVE : Trie ((t : Ty) × Arg (CTOptV K) t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × CTLabelFlat rs ts))
    (outVD outLD : Nat) (tf : TFlat rs) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun {dts} op k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          let args' := flattenArgs (resolveEnvArgs inVD inVE op.args ctDflt)
          Option.casesOn (evalThreadLet? op.code args')
            (Option.casesOn (toRealArgs? args') .hlt fun rargs =>
              .let_ ⟨op.code, idxArgs outVD rargs⟩
                (rewriteCTFlat pk (inVD + dts.length)
                  (insertFreshWith (fun _ _ od => .var (some od)) inVD outVD dts inVE)
                  inLD inLE (outVD + dts.length) outLD k))
            (fun out =>
              rewriteCTFlat pk (inVD + dts.length) (insertTupEnv inVD inVE out)
                inLD inLE outVD outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun sym k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          .roAddr sym
            (rewriteCTFlat pk (inVD + 1) (inVE.insert inVD ⟨i64, .var (some outVD)⟩)
              inLD inLE (outVD + 1) outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun sym k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          .fnAddr sym
            (rewriteCTFlat pk (inVD + 1) (inVE.insert inVD ⟨i64, .var (some outVD)⟩)
              inLD inLE (outVD + 1) outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun t a k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          Option.casesOn (toRealArg? (flattenArg (resolveEnvArg inVD inVE a ctDflt))) .hlt fun ra =>
            .load t (idxArg outVD ra)
              (rewriteCTFlat pk (inVD + 1) (inVE.insert inVD ⟨t, .var (some outVD)⟩)
                inLD inLE (outVD + 1) outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun {_} v a k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          Option.casesOn (toRealArg? (flattenArg (resolveEnvArg inVD inVE v ctDflt))) .hlt fun rv =>
            Option.casesOn (toRealArg? (flattenArg (resolveEnvArg inVD inVE a ctDflt))) .hlt
              fun ra =>
                .store (idxArg outVD rv) (idxArg outVD ra)
                  (rewriteCTFlat pk inVD inVE inLD inLE outVD outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun f {_} bs args k h =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          Option.casesOn (toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt))) .hlt
            fun rargs =>
              .call f bs (hint := h) (idxArgs outVD rargs)
                (rewriteCTFlat pk (inVD + bs.length)
                  (insertFreshWith (fun _ _ od => .var (some od)) inVD outVD bs inVE)
                  inLD inLE (outVD + bs.length) outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun tbl {_} bs idx args k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          Option.casesOn (toRealArg? (flattenArg (resolveEnvArg inVD inVE idx ctDflt))) .hlt
            fun ridx =>
              Option.casesOn (toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt))) .hlt
                fun rargs =>
                  .callTable tbl bs (idxArg outVD ridx) (idxArgs outVD rargs)
                    (rewriteCTFlat pk (inVD + bs.length)
                      (insertFreshWith (fun _ _ od => .var (some od)) inVD outVD bs inVE)
                      inLD inLE (outVD + bs.length) outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun fn {_} bs args k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt
        (fun pk =>
          Option.casesOn (toRealArg? (flattenArg (resolveEnvArg inVD inVE fn ctDflt))) .hlt
            fun rfn =>
              Option.casesOn (toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt))) .hlt
                fun rargs =>
                  .callInd (idxArg outVD rfn) bs (idxArgs outVD rargs)
                    (rewriteCTFlat pk (inVD + bs.length)
                      (insertFreshWith (fun _ _ od => .var (some od)) inVD outVD bs inVE)
                      inLD inLE (outVD + bs.length) outLD k))
        (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun size align ts body k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt (fun _ => .hlt)
        (fun pb pk =>
          .stackalloc size align ts
            (rewriteCTFlat pb (inVD + 1) (inVE.insert inVD ⟨i64, .var (some outVD)⟩)
              1 (Trie.empty.insert 0 ⟨ts, CTLabelFlat.noInline (.keep 0)⟩) (outVD + 1) 1 body)
            (rewriteCTFlat pk (inVD + ts.length)
              (insertFreshWith (fun _ _ od => .var (some od)) inVD outVD ts inVE)
              inLD inLE (outVD + ts.length) outLD k))
        (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun c t e =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt (fun _ => .hlt)
        (fun pt pe =>
          Arg.casesOn (flattenArg (resolveEnvArg inVD inVE c ctDflt))
            (fun optV =>
              Option.casesOn optV .hlt fun v =>
                .jnz (idxArg outVD (.var v))
                  (rewriteCTFlat pt inVD inVE inLD inLE outVD outLD t)
                  (rewriteCTFlat pe inVD inVE inLD inLE outVD outLD e))
            (fun b =>
              if b then rewriteCTFlat pt inVD inVE inLD inLE outVD outLD t
              else rewriteCTFlat pe inVD inVE inLD inLE outVD outLD e))
        (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun {ts} j args =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan .hlt (fun _ => .hlt) (fun _ _ => .hlt)
        (fun tryInl =>
          let args' := flattenArgs (resolveEnvArgs inVD inVE args ctDflt)
          Option.casesOn (resolveLabel inLD inLE ts j) .hlt fun jl =>
            jl.emitJump tryInl outVD outLD args')
        (fun _ _ _ => .hlt))
    (fun vs =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan
        (Option.casesOn (toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE vs ctDflt))) .hlt
          fun rvs => .ret (idxArgs outVD rvs))
        (fun _ => .hlt) (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    (fun f {_} args =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan
        (Option.casesOn (toRealArgs? (flattenArgs (resolveEnvArgs inVD inVE args ctDflt))) .hlt
          fun rargs => .exit f (idxArgs outVD rargs))
        (fun _ => .hlt) (fun _ _ => .hlt) (fun _ => .hlt) (fun _ _ _ => .hlt))
    .hlt
    (fun {sig} bodies k =>
      CTPlan.casesOn (motive_1 := fun _ => TFlat rs) plan
        .hlt (fun _ => .hlt) (fun _ _ => .hlt) (fun _ => .hlt)
        (fun acts pbs pk =>
          let outSig := threadSig acts sig
          let lsNoInl := buildTargetsFlat acts sig (Tup.levels outSig outLD)
          let inLD' := inLD + sig.length
          let inLENoInl := insertTupEnv inLD inLE lsNoInl
          let lsBody := attachInlinesFlat inVD inVE inLD' inLENoInl acts pbs bodies lsNoInl
          let inLEBody := insertTupEnv inLD inLE lsBody
          let outLD' := outLD + outSig.length
          .group
            (rewriteCTBlocksFlat acts pbs inVD inVE inLD' inLEBody outVD outLD' bodies lsNoInl)
            (rewriteCTFlat pk inVD inVE inLD' inLEBody outVD outLD' k)))
termination_by structural plan
end

/-- Apply a precomputed `CTPlan` directly to `tf` if `validateCTPlanFlat` passes. -/
def condThreadWithPlanFlat (as : List Ty) {rs : List Ty} (plan : CTPlan)
    (tf : TFlat rs) : TFlat rs :=
  if validateCTPlanFlat plan as.length (initEnv (fun _ _ => .var (some ())) as) 0 .empty tf then
    rewriteCTFlat plan as.length (initEnv (fun x _ => .var (some x)) as) 0 .empty as.length 0 tf
  else
    tf

/-- Single native `TFlat` pass matching `Func.condThreadPassOnce`. -/
def condThreadPassOnceFlat (as : List Ty) (splitOnly : Bool := false) {rs : List Ty}
    (tf : TFlat rs) : TFlat rs × Bool :=
  let (st, _) := collectStats 0 tf
  let plan := buildCTPlan [] tf st splitOnly
  if plan.hasChanges then (boolShortcircuitFlat (condThreadWithPlanFlat as plan tf), true)
  else (boolShortcircuitFlat tf, false)

/-- Two-iteration native `TFlat` constant-arg branch threading and bool-param splitting matching
`reifyFunc (Func.condThreadPass ...)`. -/
def condThreadPassFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  let (tf1, ch1) := condThreadPassOnceFlat as false tf
  if ch1 then (condThreadPassOnceFlat as true tf1).1
  else tf1

/-- `TFlatFn` wrapper for `condThreadPassFlat`. -/
def condThreadPassFlatFn (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, condThreadPassFlat f.as f.body⟩

end OptFlatBranch
end LeanQbe.T
