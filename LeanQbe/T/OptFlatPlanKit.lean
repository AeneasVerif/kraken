module

public import LeanQbe.T.Flat
public import LeanQbe.T.SimplifyGroupPlan

/-!
# Shared `Trie`-Env, `PlanLFlat`, and `BoolL` Validator Kit (`OptFlatPlanKit`)

Consolidates pure executable `Trie` environment helpers, `SweepKL`, `PlanLFlat`, and generic
`BoolL` validators (`validateBoolLFlat`/`validateBoolLPhoas`) for plan-guided CFG splicing
(`SimplifyGroupPlan`/`TailDup`/`JumpThread`). Simulation proofs live in `OptFlatPlanKitLemmas`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T
namespace OptFlatPlanKit

/-! ## 1. Shared `Trie` Environment & Operand/Label Resolution Helpers -/
/-- Insert a tuple of typed payloads into `env` starting at de Bruijn level `depth`. -/
@[expose] def insertTupEnv {α : Type} {W : α → Type} (depth : Nat)
    (env : Trie ((a : α) × W a)) : {ts : List α} → Tup W ts → Trie ((a : α) × W a)
  | [], () => env | a :: _, (w, ws) => insertTupEnv (depth + 1) (env.insert depth ⟨a, w⟩) ws
/-- Initial `Trie` variable environment populated with fresh parameter wrappers for `as`. -/
@[expose] def initEnv {W : Ty → Type} (fresh : ∀ {t : Ty}, K t → Nat → W t) (as : List Ty) :
    Trie ((t : Ty) × W t) := insertTupEnv 0 .empty (tupFreshWith fresh as (Tup.levels as 0) 0)
/-- Lookup a type-tagged payload at de Bruijn index `idx` under `(inDepth, env)`. -/
@[expose] def lookupEnv {W : Ty → Type} (inDepth : Nat) (env : Trie ((t : Ty) × W t))
    (t : Ty) (idx : Nat) : Option (W t) :=
  match env.find? (inDepth - 1 - idx) with | some ⟨t', w⟩ => castTy t' t w | none => none
/-- Insert `ts.length` fresh payloads `mk t (inD + i) (outD + i)` into `env`. -/
@[expose] def insertFreshWith {W : Ty → Type} (mk : (t : Ty) → Nat → Nat → W t) :
    Nat → Nat → List Ty → Trie ((t : Ty) × W t) → Trie ((t : Ty) × W t)
  | _, _, [], env => env
  | inD, outD, t :: ts, env =>
    insertFreshWith mk (inD + 1) (outD + 1) ts (env.insert inD ⟨t, mk t inD outD⟩)
/-- Resolve a `TFlat` operand in `env` with optional fallback `dflt` for out-of-scope indices. -/
@[expose] def resolveEnvArg {W : Ty → Type} (depth : Nat) (env : Trie ((t : Ty) × W t))
    {t : Ty} (a : Arg K t) (dflt : ∀ t, Arg W t := fun _ => .imm default) : Arg W t :=
  match a with
  | .imm c => .imm c
  | .var idx => match lookupEnv depth env t idx with | some w => .var w | none => dflt t
/-- Resolve a tuple of `TFlat` operands in `env` with optional fallback `dflt`. -/
@[expose] def resolveEnvArgs {W : Ty → Type} (depth : Nat) (env : Trie ((t : Ty) × W t))
    {ts : List Ty} (args : Tup (Arg K) ts)
    (dflt : ∀ t, Arg W t := fun _ => .imm default) : Tup (Arg W) ts :=
  match ts, args with
  | [], () => ()
  | _ :: _, (a, as) => (resolveEnvArg depth env a dflt, resolveEnvArgs depth env as dflt)
/-- Resolve a `TFlat` label index `j` at signature `ts` in a level-indexed `Trie` label env. -/
@[expose] def resolveLabel {W : List Ty → Type} (lDepth : Nat)
    (lEnv : Trie ((ts : List Ty) × W ts)) (ts : List Ty) (j : Nat) : Option (W ts) :=
  match lEnv.find? (lDepth - 1 - j) with | some ⟨ts', w⟩ => castListTy ts' ts w | none => none
/-- Convert an output de Bruijn label level `lbl` into a de Bruijn index at label depth `nl`. -/
@[expose] def idxLabel (nl lbl : Nat) : Nat := if lbl < nl then nl - 1 - lbl else nl
/-- Convert a `TFlat` de Bruijn index operand into a de Bruijn level operand at depth `b`. -/
@[expose] def levelArg (b : Nat) {t : Ty} : Arg K t → Arg K t
  | .var idx => .var (b - 1 - idx) | .imm c => .imm c
/-- Convert a tuple of `TFlat` de Bruijn index operands into de Bruijn level operands. -/
@[expose] def levelArgs (b : Nat) : {ts : List Ty} → Tup (Arg K) ts → Tup (Arg K) ts
  | [], () => () | _ :: _, (a, as) => (levelArg b a, levelArgs b as)
/-- Map an operand transform over a tuple of `Arg W` operands to `Arg K`. -/
@[expose] def mapArgTup {W : Ty → Type} (f : ∀ {t : Ty}, Arg W t → Arg K t) :
    {ts : List Ty} → Tup (Arg W) ts → Tup (Arg K) ts
  | [], () => () | _ :: _, (a, as) => (f a, mapArgTup f as)

/-- Output of evaluating one `.jnz` step in a forward `SweepKL` pass. -/
inductive SweepJnz (S : Type) : Type
  | emit (c' : Arg K .bool) (st se : S)
  | takeT (st : S)
  | takeF (se : S)

/-- Output of evaluating one `.let_` step in a forward `SweepKL` pass. -/
inductive LetStep (W : Ty → Type) (S : Type) (ts : List Ty) : Type
  | elim (res : Tup W ts) (s' : S)
  | emit1 (op' : Op K ts) (res : Tup W ts) (s' : S) (outD' : Nat)
  | wrap (mk : {rs : List Ty} → TFlat rs → TFlat rs) (res : Tup W ts) (s' : S) (outD' : Nat)

/-- Generic forward `(W, KL)` `TFlat` pass specification factoring shared recursion. -/
structure SweepKL (W : Ty → Type) (S : Type) where
  dflt : ∀ t, Arg W t := fun _ => .imm default
  argOut : {t : Ty} → Arg W t → Arg K t
  termArgs : S → {ts : List Ty} → Tup (Arg W) ts → Tup (Arg K) ts :=
    fun _ => mapArgTup argOut
  freshLoad : Nat → (t : Ty) → W t
  freshTup : (ts : List Ty) → Nat → Tup W ts
  onLet : S → Nat → {ts : List Ty} → Op W ts → LetStep W S ts
  onJnz : S → Arg W .bool → SweepJnz S

mutual
/-- Execute a `SweepKL` forward optimization pass over `TFlat rs`. -/
@[expose, specialize sp] def SweepKL.run {W : Ty → Type} {S : Type} (sp : SweepKL W S)
    {rs : List Ty} : TFlat rs → Nat → Trie ((t : Ty) × W t) → Nat → S → TFlat rs
  | .let_ (ts := ts) op k, inD, inE, outD, s =>
    let opW : Op W ts := ⟨op.code, resolveEnvArgs inD inE op.args sp.dflt⟩
    match sp.onLet s outD opW with
    | .elim res s' =>
      sp.run k (inD + ts.length) (insertTupEnv inD inE res) outD s'
    | .emit1 op' res s' outD' =>
      .let_ ⟨op'.code, idxArgs outD op'.args⟩
        (sp.run k (inD + ts.length) (insertTupEnv inD inE res) outD' s')
    | .wrap wrapF res s' outD' =>
      wrapF (sp.run k (inD + ts.length) (insertTupEnv inD inE res) outD' s')
  | .roAddr sym k, inD, inE, outD, s =>
    .roAddr sym
      (sp.run k (inD + 1) (inE.insert inD ⟨i64, sp.freshLoad outD i64⟩) (outD + 1) s)
  | .fnAddr sym k, inD, inE, outD, s =>
    .fnAddr sym
      (sp.run k (inD + 1) (inE.insert inD ⟨i64, sp.freshLoad outD i64⟩) (outD + 1) s)
  | .load t a k, inD, inE, outD, s =>
    let a' := sp.argOut (resolveEnvArg inD inE a sp.dflt)
    .load t (idxArg outD a')
      (sp.run k (inD + 1) (inE.insert inD ⟨t, sp.freshLoad outD t⟩) (outD + 1) s)
  | .store v a k, inD, inE, outD, s =>
    let v' := sp.argOut (resolveEnvArg inD inE v sp.dflt)
    let a' := sp.argOut (resolveEnvArg inD inE a sp.dflt)
    .store (idxArg outD v') (idxArg outD a') (sp.run k inD inE outD s)
  | .call f bs (hint := h) args k, inD, inE, outD, s =>
    let args' := mapArgTup sp.argOut (resolveEnvArgs inD inE args sp.dflt)
    .call f bs (hint := h) (idxArgs outD args')
      (sp.run k (inD + bs.length) (insertTupEnv inD inE (sp.freshTup bs outD))
        (outD + bs.length) s)
  | .callTable tbl bs idx args k, inD, inE, outD, s =>
    let idx' := sp.argOut (resolveEnvArg inD inE idx sp.dflt)
    let args' := mapArgTup sp.argOut (resolveEnvArgs inD inE args sp.dflt)
    .callTable tbl bs (idxArg outD idx') (idxArgs outD args')
      (sp.run k (inD + bs.length) (insertTupEnv inD inE (sp.freshTup bs outD))
        (outD + bs.length) s)
  | .callInd fn bs args k, inD, inE, outD, s =>
    let fn' := sp.argOut (resolveEnvArg inD inE fn sp.dflt)
    let args' := mapArgTup sp.argOut (resolveEnvArgs inD inE args sp.dflt)
    .callInd (idxArg outD fn') bs (idxArgs outD args')
      (sp.run k (inD + bs.length) (insertTupEnv inD inE (sp.freshTup bs outD))
        (outD + bs.length) s)
  | .stackalloc size align ts body k, inD, inE, outD, s =>
    .stackalloc size align ts
      (sp.run body (inD + 1) (inE.insert inD ⟨i64, sp.freshLoad outD i64⟩) (outD + 1) s)
      (sp.run k (inD + ts.length) (insertTupEnv inD inE (sp.freshTup ts outD))
        (outD + ts.length) s)
  | .jnz c t e, inD, inE, outD, s =>
    match sp.onJnz s (resolveEnvArg inD inE c sp.dflt) with
    | .takeT st => sp.run t inD inE outD st
    | .takeF se => sp.run e inD inE outD se
    | .emit c' st se =>
      .jnz (idxArg outD c') (sp.run t inD inE outD st) (sp.run e inD inE outD se)
  | .jump j args, inD, inE, outD, s =>
    .jump j (idxArgs outD (sp.termArgs s (resolveEnvArgs inD inE args sp.dflt)))
  | .ret vs, inD, inE, outD, s =>
    .ret (idxArgs outD (sp.termArgs s (resolveEnvArgs inD inE vs sp.dflt)))
  | .exit f args, inD, inE, outD, s =>
    .exit f (idxArgs outD (sp.termArgs s (resolveEnvArgs inD inE args sp.dflt)))
  | .hlt, _, _, _, _ => .hlt
  | .group bodies k, inD, inE, outD, s =>
    .group (sp.runB bodies inD inE outD s) (sp.run k inD inE outD s)

/-- Block-list companion of `SweepKL.run`. -/
@[expose, specialize sp] def SweepKL.runB {W : Ty → Type} {S : Type} (sp : SweepKL W S)
    {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig →
    Nat → Trie ((t : Ty) × W t) → Nat → S → TBlocks rs sig
  | _, .nil, _, _, _, _ => .nil
  | _, .cons (ts := ts) b bs, inD, inE, outD, s =>
    .cons
      (sp.run b (inD + ts.length) (insertTupEnv inD inE (sp.freshTup ts outD))
        (outD + ts.length) s)
      (sp.runB bs inD inE outD s)
end

/-! ## 2. `PlanLFlat` & Generic `BoolL` Plan Validators -/
/-- Output-level-based `TFlat` label payload for zero-shift splicing and duplication. -/
inductive PlanLFlat (rs : List Ty) : List Ty → Type
  | keep {ts : List Ty} (outLbl : Nat) : PlanLFlat rs ts
  | dead {ts : List Ty} : PlanLFlat rs ts
  | splice {ts : List Ty} (body : Nat → Nat → Tup (Arg K) ts → TFlat rs) : PlanLFlat rs ts
/-- Tuple of `.dead` `PlanLFlat` labels matching `sig`. -/
@[expose] def deadTupFlat {rs : List Ty} : (sig : List (List Ty)) → Tup (PlanLFlat rs) sig
  | [] => () | _ :: sig => (.dead, deadTupFlat sig)
/-- Expand kept output label levels `Tup KL (SgpImpl.filterSig ks sig)` to `Tup (PlanLFlat rs)`. -/
@[expose] def expandKeepFlat {rs : List Ty} :
    (ks : List Bool) → (sig : List (List Ty)) → Tup KL (SgpImpl.filterSig ks sig) →
    Tup (PlanLFlat rs) sig
  | _, [], () => () | [], _ :: sig, () => (.dead, deadTupFlat sig)
  | true :: ks, _ :: sig, (j, js) => (.keep j, expandKeepFlat ks sig js)
  | false :: ks, _ :: sig, js => (.dead, expandKeepFlat ks sig js)
mutual
/-- Generic structural plan tree parameterized by `.group` metadata `α`. -/
inductive BoolLPlan (α : Type) : Type
  | leaf | node1 (k : BoolLPlan α) | node2 (t e : BoolLPlan α)
  | group (info : α) (bs : BoolLPlanB α) (k : BoolLPlan α)
/-- Block-list companion of `BoolLPlan`. -/
inductive BoolLPlanB (α : Type) : Type | nil | cons (b : BoolLPlan α) (bs : BoolLPlanB α)
end
/-- One group validation pass: evaluate blocks under `lMask` and check `bMask`-selected blocks. -/
structure BoolLPass : Type where
  lMask : List Bool
  bMask : List Bool
  deriving DecidableEq, Repr
/-- Per-group boolean-label validation spec: block validation passes plus continuation mask. -/
structure GroupBoolSpec : Type where
  passes : List BoolLPass
  kMask : List Bool
  deriving DecidableEq, Repr

mutual
/-- Validate each selected block of `TBlocks rs sig` against `bMask` and `pbs`. -/
@[expose] def validateBoolLBlocksFlat {rs : List Ty} (bMask : List Bool)
    (pbs : BoolLPlanB GroupBoolSpec) (inLD : Nat)
    (inLE : Trie ((ts : List Ty) × SgpImpl.BoolL ts)) :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | [], .nil => match pbs, bMask with | .nil, [] => true | _, _ => false
  | _ :: _, .cons b bs => match pbs, bMask with
    | .cons pb pbs', true :: ms =>
      validateBoolLFlat pb inLD inLE b && validateBoolLBlocksFlat ms pbs' inLD inLE bs
    | .cons _ pbs', false :: ms => validateBoolLBlocksFlat ms pbs' inLD inLE bs
    | _, _ => false

/-- Generic `O(N)` `TFlat` `BoolL` plan validator matching `validateBoolLPhoas`. -/
@[expose] def validateBoolLFlat {rs : List Ty} (plan : BoolLPlan GroupBoolSpec)
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × SgpImpl.BoolL ts)) : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k =>
    match plan with | .node1 pk => validateBoolLFlat pk inLD inLE k | _ => false
  | .stackalloc _ _ ts body k => match plan with
    | .node2 pb pk =>
      validateBoolLFlat pb 1 (Trie.empty.insert 0 ⟨ts, true⟩) body &&
      validateBoolLFlat pk inLD inLE k
    | _ => false
  | .jnz _ t e => match plan with
    | .node2 pt pe =>
      validateBoolLFlat pt inLD inLE t && validateBoolLFlat pe inLD inLE e
    | _ => false
  | .jump (ts := ts) j _ =>
    match plan with | .leaf => (resolveLabel inLD inLE ts j).getD false | _ => false
  | .ret _ | .exit _ _ | .hlt => match plan with | .leaf => true | _ => false
  | .group (sig := sig) bodies k => match plan with
    | .group spec pbs pk =>
      (spec.passes.all fun p => validateBoolLBlocksFlat p.bMask pbs (inLD + sig.length)
        (insertTupEnv inLD inLE (SgpImpl.boolTup p.lMask sig)) bodies) &&
      validateBoolLFlat pk (inLD + sig.length)
        (insertTupEnv inLD inLE (SgpImpl.boolTup spec.kMask sig)) k
    | _ => false
end

mutual
/-- Validate each selected block of `Blocks UnitV BoolL rs sig` against `bMask` and `pbs`. -/
@[expose] def validateBoolLBlocksPhoas {rs : List Ty} (bMask : List Bool)
    (pbs : BoolLPlanB GroupBoolSpec) :
    {sig : List (List Ty)} → Blocks SgpImpl.UnitV SgpImpl.BoolL rs sig → Bool
  | [], .nil => match pbs, bMask with | .nil, [] => true | _, _ => false
  | ts :: _, .cons b bs => match pbs, bMask with
    | .cons pb pbs', true :: ms =>
      validateBoolLPhoas pb (b (Tup.units ts)) && validateBoolLBlocksPhoas ms pbs' bs
    | .cons _ pbs', false :: ms => validateBoolLBlocksPhoas ms pbs' bs
    | _, _ => false

/-- Generic PHOAS `BoolL` plan validator matching `validateBoolLFlat`. -/
@[expose] def validateBoolLPhoas {rs : List Ty} (plan : BoolLPlan GroupBoolSpec) :
    Expr SgpImpl.UnitV SgpImpl.BoolL rs → Bool
  | .let_ (ts := ts) _ k =>
    match plan with | .node1 pk => validateBoolLPhoas pk (k (Tup.units ts)) | _ => false
  | .roAddr _ k => match plan with | .node1 pk => validateBoolLPhoas pk (k ()) | _ => false
  | .fnAddr _ k => match plan with | .node1 pk => validateBoolLPhoas pk (k ()) | _ => false
  | .load _ _ k => match plan with | .node1 pk => validateBoolLPhoas pk (k ()) | _ => false
  | .store _ _ k => match plan with | .node1 pk => validateBoolLPhoas pk k | _ => false
  | .call _ (bs := bs) _ k _ =>
    match plan with | .node1 pk => validateBoolLPhoas pk (k (Tup.units bs)) | _ => false
  | .callTable _ (bs := bs) _ _ k =>
    match plan with | .node1 pk => validateBoolLPhoas pk (k (Tup.units bs)) | _ => false
  | .callInd _ (bs := bs) _ k =>
    match plan with | .node1 pk => validateBoolLPhoas pk (k (Tup.units bs)) | _ => false
  | .stackalloc _ _ (ts := ts) body k => match plan with
    | .node2 pb pk =>
      validateBoolLPhoas pb (body () true) && validateBoolLPhoas pk (k (Tup.units ts))
    | _ => false
  | .jnz _ t e => match plan with
    | .node2 pt pe => validateBoolLPhoas pt t && validateBoolLPhoas pe e | _ => false
  | .jump ok _ => match plan with | .leaf => ok | _ => false
  | .ret _ | .exit _ _ | .hlt => match plan with | .leaf => true | _ => false
  | .group (sig := sig) bodies k => match plan with
    | .group spec pbs pk =>
      (spec.passes.all fun p =>
        validateBoolLBlocksPhoas p.bMask pbs (bodies (SgpImpl.boolTup p.lMask sig))) &&
      validateBoolLPhoas pk (k (SgpImpl.boolTup spec.kMask sig))
    | _ => false
end
/-- Build a fresh tuple `Tup W ts` from `(inD, outD)` matching `insertFreshWith`. -/
@[expose] def mkFreshTup {W : Ty → Type} (mk : (t : Ty) → Nat → Nat → W t) :
    (ts : List Ty) → Nat → Nat → Tup W ts
  | [], _, _ => () | t :: ts, inD, outD => (mk t inD outD, mkFreshTup mk ts (inD + 1) (outD + 1))
end OptFlatPlanKit
end LeanQbe.T
