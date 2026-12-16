module

public import LeanQbe.T.FlatDirect
public import LeanQbe.T.OptFlatPlanKit
public import LeanQbe.T.DceParam
public import LeanQbe.T.IfOpt

/-!
# Native `Trie`-Env First-Order Mid-End CFG Passes (`OptFlatCfg`)

Direct `TFlat rs → TFlat rs` implementations of the CFG/cleanup mid-end passes (`Func.dceWith`,
`Func.dce`, `Func.deadLoadElim`, `Func.dcePWith`, `Func.dceP`, `Func.ifOptWith`, `Func.ifOpt`,
`Func.ifOptBits`) using de Bruijn level `Trie` environments and output level counters:

* `OptFlatCfg.dceWithFlat` / `OptFlatCfg.dceFlat` / `OptFlatCfg.deadLoadElimFlat`: dead-`let_`
  and dead-`.load` elimination (`Dce.lean`).
* `OptFlatCfg.dcePWithFlat` / `OptFlatCfg.dcePFlat`: dead-`let_` and dead-`.group`-parameter
  elimination (`DceParam.lean`).
* `OptFlatCfg.ifOptFlat`: diamond `.jnz` → `.select` if-conversion (`IfOpt.lean`).
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

public section

namespace LeanQbe.T
namespace OptFlatCfg

open OptFlatPlanKit

/-! ## 1. Native `TFlat` Dead-Binding & Dead-Load Elimination (`dceWithFlat`, `deadLoadElimFlat`) -/

mutual
/-- Bottom-up liveness scan directly over `TFlat rs` mirroring `LeanQbe.T.liveVarsWith`. -/
@[expose] def liveVarsFlat (dropLets dropLoads : Bool) {rs : List Ty} (b : Nat)
    (tf : TFlat rs) : Trie Unit × KeepTree :=
  TFlat.casesOn (motive_1 := fun _ => Trie Unit × KeepTree) tf
    (fun {ts} op k =>
      let (s, kt) := liveVarsFlat dropLets dropLoads (b + ts.length) k
      if !dropLets || op.code.isEffectful || anyLive b ts.length s then
        (addArgKeys (levelArgs b op.args) s, .letNode true kt)
      else
        (s, .letNode false kt))
    (fun _ k =>
      let (s, kt) := liveVarsFlat dropLets dropLoads (b + 1) k
      (s, .node1 kt))
    (fun _ k =>
      let (s, kt) := liveVarsFlat dropLets dropLoads (b + 1) k
      (s, .node1 kt))
    (fun _ a k =>
      let (s, kt) := liveVarsFlat dropLets dropLoads (b + 1) k
      if !dropLoads || (s.find? b).isSome then
        (addArgKey (levelArg b a) s, .letNode true kt)
      else
        (s, .letNode false kt))
    (fun {_} v a k =>
      let (s, kt) := liveVarsFlat dropLets dropLoads b k
      (addArgKey (levelArg b v) (addArgKey (levelArg b a) s), .node1 kt))
    (fun _ {_} bs args k _ =>
      let (s, kt) := liveVarsFlat dropLets dropLoads (b + bs.length) k
      (addArgKeys (levelArgs b args) s, .node1 kt))
    (fun _ {_} bs idx args k =>
      let (s, kt) := liveVarsFlat dropLets dropLoads (b + bs.length) k
      (addArgKey (levelArg b idx) (addArgKeys (levelArgs b args) s), .node1 kt))
    (fun fn {_} bs args k =>
      let (s, kt) := liveVarsFlat dropLets dropLoads (b + bs.length) k
      (addArgKey (levelArg b fn) (addArgKeys (levelArgs b args) s), .node1 kt))
    (fun _ _ ts body k =>
      let (sb, ktb) := liveVarsFlat dropLets dropLoads (b + 1) body
      let (sk, ktk) := liveVarsFlat dropLets dropLoads (b + ts.length) k
      (trieUnion sb sk, .node2 ktb ktk))
    (fun c t e =>
      let (st, ktt) := liveVarsFlat dropLets dropLoads b t
      let (se, kte) := liveVarsFlat dropLets dropLoads b e
      (addArgKey (levelArg b c) (trieUnion st se), .node2 ktt kte))
    (fun {_} _ args => (addArgKeys (levelArgs b args) .empty, .leaf))
    (fun vs => (addArgKeys (levelArgs b vs) .empty, .leaf))
    (fun _ {_} args => (addArgKeys (levelArgs b args) .empty, .leaf))
    (.empty, .leaf)
    (fun {_} bodies k =>
      let (sb, kbs) := liveVarsBFlat dropLets dropLoads b bodies
      let (sk, ktk) := liveVarsFlat dropLets dropLoads b k
      (trieUnion sb sk, .groupNode kbs ktk))
termination_by structural tf

/-- Block-list companion of `liveVarsFlat`. -/
@[expose] def liveVarsBFlat (dropLets dropLoads : Bool) {rs : List Ty} (b : Nat)
    {sig : List (List Ty)} (tb : TBlocks rs sig) : Trie Unit × KeepBlocks :=
  TBlocks.casesOn (motive_2 := fun _ _ => Trie Unit × KeepBlocks) tb (.empty, .nil)
    (fun {ts} {_} hd tl =>
      let (sh, kh) := liveVarsFlat dropLets dropLoads (b + ts.length) hd
      let (st, kt) := liveVarsBFlat dropLets dropLoads b tl
      (trieUnion sh st, .cons kh kt))
termination_by structural tb
end

mutual
/-- Top-down `TFlat` DCE sweep guided by `kt : KeepTree` mirroring `LeanQbe.T.dceSweep`. -/
@[expose] def dceSweepFlat {rs : List Ty} (kt : KeepTree) (tf : TFlat rs)
    (inD : Nat) (inE : Trie ((t : Ty) × OptV K t)) (outD : Nat) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun {ts} op k =>
      KeepTree.casesOn (motive_1 := fun _ => TFlat rs) kt
        .hlt (fun _ => .hlt)
        (fun keep kt' =>
          if keep then
            let args' := idxArgs outD (argsSweep (resolveEnvArgs inD inE op.args))
            let wrapped := someTup ts (Tup.levels ts outD)
            .let_ ⟨op.code, args'⟩
              (dceSweepFlat kt' k (inD + ts.length) (insertTupEnv inD inE wrapped)
                (outD + ts.length))
          else
            dceSweepFlat kt' k (inD + ts.length) (insertTupEnv inD inE (noneTup ts)) outD)
        (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun sym k =>
      KeepTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt
        (fun kt' =>
          .roAddr sym (dceSweepFlat kt' k (inD + 1) (inE.insert inD ⟨i64, some outD⟩) (outD + 1)))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun sym k =>
      KeepTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt
        (fun kt' =>
          .fnAddr sym (dceSweepFlat kt' k (inD + 1) (inE.insert inD ⟨i64, some outD⟩) (outD + 1)))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun t a k =>
      KeepTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt (fun _ => .hlt)
        (fun keep kt' =>
          if keep then
            let a' := idxArg outD (argSweep (resolveEnvArg inD inE a))
            .load t a' (dceSweepFlat kt' k (inD + 1) (inE.insert inD ⟨t, some outD⟩) (outD + 1))
          else
            dceSweepFlat kt' k (inD + 1) (inE.insert inD ⟨t, none⟩) outD)
        (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun {_} v a k =>
      KeepTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt
        (fun kt' =>
          let v' := idxArg outD (argSweep (resolveEnvArg inD inE v))
          let a' := idxArg outD (argSweep (resolveEnvArg inD inE a))
          .store v' a' (dceSweepFlat kt' k inD inE outD))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun f {_} bs args k h =>
      KeepTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt
        (fun kt' =>
          let args' := idxArgs outD (argsSweep (resolveEnvArgs inD inE args))
          let wrapped := someTup bs (Tup.levels bs outD)
          .call f bs (hint := h) args'
            (dceSweepFlat kt' k (inD + bs.length) (insertTupEnv inD inE wrapped)
              (outD + bs.length)))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun tbl {_} bs idx args k =>
      KeepTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt
        (fun kt' =>
          let idx' := idxArg outD (argSweep (resolveEnvArg inD inE idx))
          let args' := idxArgs outD (argsSweep (resolveEnvArgs inD inE args))
          let wrapped := someTup bs (Tup.levels bs outD)
          .callTable tbl bs idx' args'
            (dceSweepFlat kt' k (inD + bs.length) (insertTupEnv inD inE wrapped)
              (outD + bs.length)))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun fn {_} bs args k =>
      KeepTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt
        (fun kt' =>
          let fn' := idxArg outD (argSweep (resolveEnvArg inD inE fn))
          let args' := idxArgs outD (argsSweep (resolveEnvArgs inD inE args))
          let wrapped := someTup bs (Tup.levels bs outD)
          .callInd fn' bs args'
            (dceSweepFlat kt' k (inD + bs.length) (insertTupEnv inD inE wrapped)
              (outD + bs.length)))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun size align ts body k =>
      KeepTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt (fun _ => .hlt) (fun _ _ => .hlt)
        (fun ktb ktk =>
          let wrapped := someTup ts (Tup.levels ts outD)
          .stackalloc size align ts
            (dceSweepFlat ktb body (inD + 1) (inE.insert inD ⟨i64, some outD⟩) (outD + 1))
            (dceSweepFlat ktk k (inD + ts.length) (insertTupEnv inD inE wrapped)
              (outD + ts.length)))
        (fun _ _ => .hlt))
    (fun c t e =>
      KeepTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt (fun _ => .hlt) (fun _ _ => .hlt)
        (fun ktt kte =>
          let c' := idxArg outD (argSweep (resolveEnvArg inD inE c))
          .jnz c' (dceSweepFlat ktt t inD inE outD) (dceSweepFlat kte e inD inE outD))
        (fun _ _ => .hlt))
    (fun {_} j args => .jump j (idxArgs outD (argsSweep (resolveEnvArgs inD inE args))))
    (fun vs => .ret (idxArgs outD (argsSweep (resolveEnvArgs inD inE vs))))
    (fun f {_} args => .exit f (idxArgs outD (argsSweep (resolveEnvArgs inD inE args))))
    .hlt
    (fun {_} bodies k =>
      KeepTree.casesOn (motive_1 := fun _ => TFlat rs) kt
        .hlt (fun _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt)
        (fun kbs ktk =>
          .group (dceSweepBFlat kbs bodies inD inE outD) (dceSweepFlat ktk k inD inE outD)))
termination_by structural tf

/-- Block-list companion of `dceSweepFlat`. -/
@[expose] def dceSweepBFlat {rs : List Ty} (kbs : KeepBlocks)
    {sig : List (List Ty)} (tb : TBlocks rs sig)
    (inD : Nat) (inE : Trie ((t : Ty) × OptV K t)) (outD : Nat) : TBlocks rs sig :=
  TBlocks.casesOn (motive_2 := fun s _ => TBlocks rs s) tb .nil
    (fun {ts} {_} b bs =>
      KeepBlocks.casesOn (motive_2 := fun _ => TBlocks rs (ts :: _)) kbs
        (.cons .hlt (dceSweepBFlat .nil bs inD inE outD))
        (fun kh kt =>
          let wrapped := someTup ts (Tup.levels ts outD)
          .cons
            (dceSweepFlat kh b (inD + ts.length) (insertTupEnv inD inE wrapped) (outD + ts.length))
            (dceSweepBFlat kt bs inD inE outD)))
termination_by structural tb
end

/-- Direct `TFlat` configurable dead-binding elimination matching
`reifyFunc (Func.dceWith dropLets dropLoads (denoteFunc tf))`. -/
@[expose] def dceWithFlat (dropLets dropLoads : Bool) (as : List Ty) {rs : List Ty}
    (tf : TFlat rs) : TFlat rs :=
  let kt := (liveVarsFlat dropLets dropLoads as.length tf).2
  dceSweepFlat kt tf as.length (initEnv (fun x _ => some x) as) as.length

/-- Direct `TFlat` dead-`let_` elimination matching `reifyFunc (Func.dce (denoteFunc tf))`. -/
@[expose] def dceFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  dceWithFlat true false as tf

/-- Direct `TFlat` dead-`.load` elimination matching
`reifyFunc (Func.deadLoadElim (denoteFunc tf))`. -/
@[expose] def deadLoadElimFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  dceWithFlat false true as tf

/-- `TFlatFn` wrapper for `dceFlat`. -/
@[expose] def dceFlatFn (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, dceFlat f.as f.body⟩

/-- `TFlatFn` wrapper for `deadLoadElimFlat`. -/
@[expose] def deadLoadElimFlatFn (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, deadLoadElimFlat f.as f.body⟩

/-! ## 2. Native `TFlat` Dead-`.group`-Parameter & Dead-`let_` Elimination (`dcePFlat`) -/

section DceParamFlat
open DceParam

mutual
/-- Bottom-up liveness and mask-plan analysis directly over `TFlat rs` with a guessed `PTree`
plan, mirroring `DceParam.liveVarsP`. -/
@[expose] def liveVarsPFlat (dropLets dropLoads : Bool) {rs : List Ty} (g : PTree)
    (b inLD : Nat) (inLE : Trie ((ts : List Ty) × Mask ts))
    (tf : TFlat rs) : Trie Unit × PTree × Bool :=
  TFlat.casesOn (motive_1 := fun _ => Trie Unit × PTree × Bool) tf
    (fun {ts} op k =>
      let (s, kt, ok) := liveVarsPFlat dropLets dropLoads g.sub1 (b + ts.length) inLD inLE k
      if !dropLets || op.code.isEffectful || anyLive b ts.length s then
        (addArgKeys (levelArgs b op.args) s, .letNode true kt, ok)
      else
        (s, .letNode false kt, ok))
    (fun _ k =>
      let (s, kt, ok) := liveVarsPFlat dropLets dropLoads g.sub1 (b + 1) inLD inLE k
      (s, .node1 kt, ok))
    (fun _ k =>
      let (s, kt, ok) := liveVarsPFlat dropLets dropLoads g.sub1 (b + 1) inLD inLE k
      (s, .node1 kt, ok))
    (fun _ a k =>
      let (s, kt, ok) := liveVarsPFlat dropLets dropLoads g.sub1 (b + 1) inLD inLE k
      if !dropLoads || (s.find? b).isSome then
        (addArgKey (levelArg b a) s, .letNode true kt, ok)
      else
        (s, .letNode false kt, ok))
    (fun {_} v a k =>
      let (s, kt, ok) := liveVarsPFlat dropLets dropLoads g.sub1 b inLD inLE k
      (addArgKey (levelArg b v) (addArgKey (levelArg b a) s), .node1 kt, ok))
    (fun _ {_} bs args k _ =>
      let (s, kt, ok) := liveVarsPFlat dropLets dropLoads g.sub1 (b + bs.length) inLD inLE k
      (addArgKeys (levelArgs b args) s, .node1 kt, ok))
    (fun _ {_} bs idx args k =>
      let (s, kt, ok) := liveVarsPFlat dropLets dropLoads g.sub1 (b + bs.length) inLD inLE k
      (addArgKey (levelArg b idx) (addArgKeys (levelArgs b args) s), .node1 kt, ok))
    (fun fn {_} bs args k =>
      let (s, kt, ok) := liveVarsPFlat dropLets dropLoads g.sub1 (b + bs.length) inLD inLE k
      (addArgKey (levelArg b fn) (addArgKeys (levelArgs b args) s), .node1 kt, ok))
    (fun _ _ ts body k =>
      let (sb, ktb, okb) := liveVarsPFlat dropLets dropLoads g.subT (b + 1) 1
        (Trie.empty.insert 0 ⟨ts, maskOf ts []⟩) body
      let (sk, ktk, okk) := liveVarsPFlat dropLets dropLoads g.subE (b + ts.length) inLD inLE k
      (trieUnion sb sk, .node2 ktb ktk, okb && okk))
    (fun c t e =>
      let (st, ktt, okt) := liveVarsPFlat dropLets dropLoads g.subT b inLD inLE t
      let (se, kte, oke) := liveVarsPFlat dropLets dropLoads g.subE b inLD inLE e
      (addArgKey (levelArg b c) (trieUnion st se), .node2 ktt kte, okt && oke))
    (fun {ts} j args =>
      Option.casesOn (resolveLabel inLD inLE ts j) (.empty, .leaf, true) fun m =>
        (addMasked m (levelArgs b args) .empty, .leaf, true))
    (fun vs => (addArgKeys (levelArgs b vs) .empty, .leaf, true))
    (fun _ {_} args => (addArgKeys (levelArgs b args) .empty, .leaf, true))
    (.empty, .leaf, true)
    (fun {sig} bodies k =>
      let ls := g.subB.masksOf sig
      let inLD' := inLD + sig.length
      let inLE' := insertTupEnv inLD inLE ls
      let (sb, kbs, okb) := liveVarsBPFlat dropLets dropLoads g.subB b inLD' inLE' bodies
      let (sk, ktk, okk) := liveVarsPFlat dropLets dropLoads g.subK b inLD' inLE' k
      (trieUnion sb sk, .groupNode kbs ktk, okb && okk))
termination_by structural tf

/-- Block-list companion of `liveVarsPFlat`. -/
@[expose] def liveVarsBPFlat (dropLets dropLoads : Bool) {rs : List Ty} (g : PBlocks)
    (b inLD : Nat) (inLE : Trie ((ts : List Ty) × Mask ts))
    {sig : List (List Ty)} (tb : TBlocks rs sig) : Trie Unit × PBlocks × Bool :=
  TBlocks.casesOn (motive_2 := fun _ _ => Trie Unit × PBlocks × Bool) tb (.empty, .nil, true)
    (fun {ts} {_} hd tl =>
      let (sh, kh, okh) := liveVarsPFlat dropLets dropLoads g.hd (b + ts.length) inLD inLE hd
      let (st, kt, okt) := liveVarsBPFlat dropLets dropLoads g.tl b inLD inLE tl
      let m := liveMask b ts.length sh
      (trieUnion sh st, .cons m kh kt, maskLe (maskOf ts m) (maskOf ts g.mask) && okh && okt))
termination_by structural tb
end

mutual
/-- Top-down `TFlat` sweep narrowing `.group` signatures and `.jump` operands according to
`kt : PTree`, mirroring `DceParam.dceSweepP`. -/
@[expose] def dceSweepPFlat {rs : List Ty} (kt : PTree) (tf : TFlat rs)
    (inVD : Nat) (inVE : Trie ((t : Ty) × OptV K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × NLabel KL ts))
    (outVD outLD : Nat) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun {ts} op k =>
      PTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt (fun _ => .hlt)
        (fun keep kt' =>
          if keep then
            let args' := idxArgs outVD (argsSweep (resolveEnvArgs inVD inVE op.args))
            let wrapped := someTup ts (Tup.levels ts outVD)
            .let_ ⟨op.code, args'⟩
              (dceSweepPFlat kt' k (inVD + ts.length) (insertTupEnv inVD inVE wrapped)
                inLD inLE (outVD + ts.length) outLD)
          else
            dceSweepPFlat kt' k (inVD + ts.length) (insertTupEnv inVD inVE (noneTup ts))
              inLD inLE outVD outLD)
        (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun sym k =>
      PTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt
        (fun kt' =>
          .roAddr sym
            (dceSweepPFlat kt' k (inVD + 1) (inVE.insert inVD ⟨i64, some outVD⟩)
              inLD inLE (outVD + 1) outLD))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun sym k =>
      PTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt
        (fun kt' =>
          .fnAddr sym
            (dceSweepPFlat kt' k (inVD + 1) (inVE.insert inVD ⟨i64, some outVD⟩)
              inLD inLE (outVD + 1) outLD))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun t a k =>
      PTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt (fun _ => .hlt)
        (fun keep kt' =>
          if keep then
            let a' := idxArg outVD (argSweep (resolveEnvArg inVD inVE a))
            .load t a'
              (dceSweepPFlat kt' k (inVD + 1) (inVE.insert inVD ⟨t, some outVD⟩)
                inLD inLE (outVD + 1) outLD)
          else
            dceSweepPFlat kt' k (inVD + 1) (inVE.insert inVD ⟨t, none⟩) inLD inLE outVD outLD)
        (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun {_} v a k =>
      PTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt
        (fun kt' =>
          let v' := idxArg outVD (argSweep (resolveEnvArg inVD inVE v))
          let a' := idxArg outVD (argSweep (resolveEnvArg inVD inVE a))
          .store v' a' (dceSweepPFlat kt' k inVD inVE inLD inLE outVD outLD))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun f {_} bs args k h =>
      PTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt
        (fun kt' =>
          let args' := idxArgs outVD (argsSweep (resolveEnvArgs inVD inVE args))
          let wrapped := someTup bs (Tup.levels bs outVD)
          .call f bs (hint := h) args'
            (dceSweepPFlat kt' k (inVD + bs.length) (insertTupEnv inVD inVE wrapped)
              inLD inLE (outVD + bs.length) outLD))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun tbl {_} bs idx args k =>
      PTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt
        (fun kt' =>
          let idx' := idxArg outVD (argSweep (resolveEnvArg inVD inVE idx))
          let args' := idxArgs outVD (argsSweep (resolveEnvArgs inVD inVE args))
          let wrapped := someTup bs (Tup.levels bs outVD)
          .callTable tbl bs idx' args'
            (dceSweepPFlat kt' k (inVD + bs.length) (insertTupEnv inVD inVE wrapped)
              inLD inLE (outVD + bs.length) outLD))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun fn {_} bs args k =>
      PTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt
        (fun kt' =>
          let fn' := idxArg outVD (argSweep (resolveEnvArg inVD inVE fn))
          let args' := idxArgs outVD (argsSweep (resolveEnvArgs inVD inVE args))
          let wrapped := someTup bs (Tup.levels bs outVD)
          .callInd fn' bs args'
            (dceSweepPFlat kt' k (inVD + bs.length) (insertTupEnv inVD inVE wrapped)
              inLD inLE (outVD + bs.length) outLD))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt))
    (fun size align ts body k =>
      PTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt (fun _ => .hlt) (fun _ _ => .hlt)
        (fun ktb ktk =>
          let wrapped := someTup ts (Tup.levels ts outVD)
          .stackalloc size align ts
            (dceSweepPFlat ktb body (inVD + 1) (inVE.insert inVD ⟨i64, some outVD⟩)
              1 (Trie.empty.insert 0 ⟨ts, NLabel.keepAll 0⟩) (outVD + 1) 1)
            (dceSweepPFlat ktk k (inVD + ts.length) (insertTupEnv inVD inVE wrapped)
              inLD inLE (outVD + ts.length) outLD))
        (fun _ _ => .hlt))
    (fun c t e =>
      PTree.casesOn (motive_1 := fun _ => TFlat rs) kt .hlt (fun _ => .hlt) (fun _ _ => .hlt)
        (fun ktt kte =>
          let c' := idxArg outVD (argSweep (resolveEnvArg inVD inVE c))
          .jnz c'
            (dceSweepPFlat ktt t inVD inVE inLD inLE outVD outLD)
            (dceSweepPFlat kte e inVD inVE inLD inLE outVD outLD))
        (fun _ _ => .hlt))
    (fun {ts} j args =>
      Option.casesOn (resolveLabel inLD inLE ts j) .hlt fun nl =>
        NLabel.casesOn (motive := fun _ => TFlat rs) nl fun m l =>
          .jump (idxLabel outLD l)
            (idxArgs outVD (tupNarrow ts m (argsSweep (resolveEnvArgs inVD inVE args)))))
    (fun vs => .ret (idxArgs outVD (argsSweep (resolveEnvArgs inVD inVE vs))))
    (fun f {_} args => .exit f (idxArgs outVD (argsSweep (resolveEnvArgs inVD inVE args))))
    .hlt
    (fun {sig} bodies k =>
      PTree.casesOn (motive_1 := fun _ => TFlat rs) kt
        .hlt (fun _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt)
        (fun kbs ktk =>
          let ms := kbs.masksOf sig
          let sig' := narrowSig sig ms
          let wrappedL := wrapLabels sig ms (Tup.levels sig' outLD)
          let inLD' := inLD + sig.length
          let inLE' := insertTupEnv inLD inLE wrappedL
          let outLD' := outLD + sig'.length
          .group (sig := sig')
            (dceSweepBPFlat kbs bodies inVD inVE inLD' inLE' outVD outLD')
            (dceSweepPFlat ktk k inVD inVE inLD' inLE' outVD outLD')))
termination_by structural tf

/-- Block-list companion of `dceSweepPFlat`. -/
@[expose] def dceSweepBPFlat {rs : List Ty} (kbs : PBlocks) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → Trie ((t : Ty) × OptV K t) →
    Nat → Trie ((ts : List Ty) × NLabel KL ts) → Nat → Nat →
    TBlocks rs (narrowSig sig (kbs.masksOf sig))
  | [], .nil, _, _, _, _, _, _ => .nil
  | ts :: _, .cons b bs, inVD, inVE, inLD, inLE, outVD, outLD =>
    let m := maskOf ts kbs.mask
    let widened := tupWiden ts m (Tup.levels (narrow ts m) outVD)
    .cons
      (dceSweepPFlat kbs.hd b (inVD + ts.length) (insertTupEnv inVD inVE widened)
        inLD inLE (outVD + (narrow ts m).length) outLD)
      (dceSweepBPFlat kbs.tl bs inVD inVE inLD inLE outVD outLD)
end

/-- Direct `TFlat` configurable dead-binding and dead-`.group`-parameter elimination matching
`reifyFunc (Func.dcePWith dropLets dropLoads rounds (denoteFunc tf))`. -/
@[expose] def dcePWithFlat (dropLets dropLoads : Bool) (rounds : Nat := 0)
    (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  let g := iterN (fun g => (liveVarsPFlat dropLets dropLoads g as.length 0 .empty tf).2.1)
    rounds .leaf
  let r := liveVarsPFlat dropLets dropLoads g as.length 0 .empty tf
  if r.2.2 then
    dceSweepPFlat r.2.1 tf as.length (initEnv (fun x _ => some x) as) 0 .empty as.length 0
  else
    dceWithFlat dropLets dropLoads as tf

/-- Direct `TFlat` dead-`let_` and dead-`.group`-parameter elimination matching
`reifyFunc (Func.dceP (denoteFunc tf))`. -/
@[expose] def dcePFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  dcePWithFlat true false 0 as tf

/-- `TFlatFn` wrapper for `dcePFlat`. -/
@[expose] def dcePFlatFn (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, dcePFlat f.as f.body⟩

end DceParamFlat

/-! ## 3. Native `TFlat` Diamond `jnz` → `select` If-Conversion (`ifOptFlat`) -/

section IfOptFlat
open IfOptImpl

/-- Direct `TFlat` mirror of `IfOptImpl.findFirstJump`. -/
@[expose] def findFirstJumpFlat {rs : List Ty}
    (fuel inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    (tf : TFlat rs) : Option (TaggedTarget KL) :=
  Nat.casesOn fuel none fun fuel' =>
    TFlat.casesOn (motive_1 := fun _ => Option (TaggedTarget KL)) tf
      (fun {_} _ k => findFirstJumpFlat fuel' inLD inLE k)
      (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
      (fun {_} _ _ _ => none) (fun _ {_} _ _ _ _ => none)
      (fun _ {_} _ _ _ _ => none) (fun _ {_} _ _ _ => none)
      (fun _ _ _ _ _ => none)
      (fun _ t _ => findFirstJumpFlat fuel' inLD inLE t)
      (fun {ts} j _ =>
        Option.casesOn (resolveLabel inLD inLE ts j) none fun jl =>
          JLabel.casesOn (motive := fun _ => Option (TaggedTarget KL)) jl
            (fun _ => none) (fun _ => none) (fun id lbl => some ⟨ts, id, lbl⟩))
      (fun _ => none) (fun _ {_} _ => none) none (fun {_} _ _ => none)
termination_by structural fuel

/-- Direct `TFlat` mirror of `IfOptImpl.findFirstJumpStore`. -/
@[expose] def findFirstJumpStoreFlat {rs : List Ty}
    (fuel inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    (tf : TFlat rs) : Option (TaggedTarget KL) :=
  Nat.casesOn fuel none fun fuel' =>
    TFlat.casesOn (motive_1 := fun _ => Option (TaggedTarget KL)) tf
      (fun {_} _ k => findFirstJumpStoreFlat fuel' inLD inLE k)
      (fun _ _ => none) (fun _ _ => none)
      (fun _ _ k => findFirstJumpStoreFlat fuel' inLD inLE k)
      (fun {_} _ _ k => findFirstJumpStoreFlat fuel' inLD inLE k)
      (fun _ {_} _ _ _ _ => none) (fun _ {_} _ _ _ _ => none)
      (fun _ {_} _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ => none)
      (fun {ts} j _ =>
        Option.casesOn (resolveLabel inLD inLE ts j) none fun jl =>
          JLabel.casesOn (motive := fun _ => Option (TaggedTarget KL)) jl
            (fun _ => none) (fun _ => none) (fun id lbl => some ⟨ts, id, lbl⟩))
      (fun _ => none) (fun _ {_} _ => none) none (fun {_} _ _ => none)
termination_by structural fuel

/-- Direct `TFlat` mirror of `IfOptImpl.checkArm` (structurally recursive on `tf` for kernel
reduction without `WellFounded.fix`). -/
@[expose] def checkArmFlat (tgt : ArmTarget)
    (jnzFuel letFuel inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    {rs : List Ty} (tf : TFlat rs) : Option (ArmPlan × Nat) :=
  TFlat.casesOn (motive_1 := fun _ => Option (ArmPlan × Nat)) tf
    (fun {_} op k =>
      if isSafeOp op.code then
        match letFuel with
        | 0 => none
        | letFuel' + 1 =>
          (checkArmFlat tgt jnzFuel letFuel' inLD inLE k).map fun p => (.let_ p.1, p.2)
      else none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun {_} _ _ _ => none) (fun _ {_} _ _ _ _ => none)
    (fun _ {_} _ _ _ _ => none) (fun _ {_} _ _ _ => none)
    (fun _ _ _ _ _ => none)
    (fun _ t e =>
      match jnzFuel with
      | 0 => none
      | jnzFuel' + 1 => do
        let (pT, rem1) ← checkArmFlat tgt jnzFuel' letFuel inLD inLE t
        let (pE, rem2) ← checkArmFlat tgt jnzFuel' rem1 inLD inLE e
        pure (.jnz pT pE, rem2))
    (fun {ts} j _ =>
      Option.casesOn (resolveLabel inLD inLE ts j) none fun jl =>
        ArmTarget.casesOn tgt
          (fun jId jTs =>
            JLabel.casesOn (motive := fun _ => Option (ArmPlan × Nat)) jl
              (fun _ => none)
              (fun id => if id == jId && Ty.listBeq ts jTs then some (.jump, letFuel) else none)
              (fun _ _ => none))
          (fun jId jTs =>
            JLabel.casesOn (motive := fun _ => Option (ArmPlan × Nat)) jl
              (fun _ => none) (fun _ => none)
              (fun id _ => if id == jId && Ty.listBeq ts jTs then some (.jump, letFuel) else none))
          none)
    (fun _ => ArmTarget.casesOn tgt (fun _ _ => none) (fun _ _ => none) (some (.ret, letFuel)))
    (fun _ {_} _ => none) none (fun {_} _ _ => none)
termination_by structural tf

/-- Direct `TFlat` mirror of `IfOptImpl.checkStoreTail` (structurally recursive on `tf` for kernel
reduction without `WellFounded.fix`). -/
@[expose] def checkStoreTailFlat (tgt : ArmTarget)
    (letFuel inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    {rs : List Ty} (tf : TFlat rs) : Option StoreTail :=
  TFlat.casesOn (motive_1 := fun _ => Option StoreTail) tf
    (fun {_} op k =>
      if isSafeOp op.code then
        match letFuel with
        | 0 => none
        | letFuel' + 1 => (checkStoreTailFlat tgt letFuel' inLD inLE k).map .let_
      else none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun {_} _ _ _ => none) (fun _ {_} _ _ _ _ => none)
    (fun _ {_} _ _ _ _ => none) (fun _ {_} _ _ _ => none)
    (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun {ts} j _ =>
      Option.casesOn (resolveLabel inLD inLE ts j) none fun jl =>
        ArmTarget.casesOn tgt
          (fun jId jTs =>
            JLabel.casesOn (motive := fun _ => Option StoreTail) jl
              (fun _ => none)
              (fun id => if id == jId && Ty.listBeq ts jTs then some .jump else none)
              (fun _ _ => none))
          (fun jId jTs =>
            JLabel.casesOn (motive := fun _ => Option StoreTail) jl
              (fun _ => none) (fun _ => none)
              (fun id _ => if id == jId && Ty.listBeq ts jTs then some .jump else none))
          none)
    (fun _ => ArmTarget.casesOn tgt (fun _ _ => none) (fun _ _ => none) (some .ret))
    (fun _ {_} _ => none) none (fun {_} _ _ => none)
termination_by structural tf

/-- Direct `TFlat` mirror of `IfOptImpl.checkStoreArm` (structurally recursive on `tf` for kernel
reduction without `WellFounded.fix`). -/
@[expose] def checkStoreArmFlat (tgt : ArmTarget) (allowNewLoads : Bool)
    (letFuel loadFuel : Nat) (tbl : SymTbl) (hits : List Nat)
    (inVD : Nat) (inVE : Trie ((t : Ty) × IVal K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    {rs : List Ty} (tf : TFlat rs) : Option (StoreArmPlan × SymTbl) :=
  TFlat.casesOn (motive_1 := fun _ => Option (StoreArmPlan × SymTbl)) tf
    (fun {ts} op k =>
      if isSafeOp op.code then
        match letFuel with
        | 0 => none
        | letFuel' + 1 =>
          let args' := resolveEnvArgs inVD inVE op.args
          let (resKeys, tbl') := tbl.internOp op.code (tupIKeys args')
          let wrapped := dummyKeyIVals (V := K) ts resKeys
          (checkStoreArmFlat tgt allowNewLoads letFuel' loadFuel tbl' hits
            (inVD + ts.length) (insertTupEnv inVD inVE wrapped) inLD inLE k).map
            fun p => ({ p.1 with step := .let_ p.1.step }, p.2)
      else none)
    (fun _ _ => none) (fun _ _ => none)
    (fun t a k =>
      let aKey := ikey (resolveEnvArg inVD inVE a)
      Option.casesOn (findSymLoad tbl.loads t aKey)
        (if allowNewLoads then
          match loadFuel with
          | 0 => none
          | loadFuel' + 1 =>
            let slot := tbl.loads.length
            let vn := tbl.vnNext
            let entry : SymLoadEntry := ⟨slot, t, aKey, vn⟩
            let tbl' : SymTbl := { tbl with vnNext := vn + 1, loads := tbl.loads ++ [entry] }
            let hits' := slot :: hits
            let lv : IVal K t := (.imm default, .var vn)
            (checkStoreArmFlat tgt allowNewLoads letFuel loadFuel' tbl' hits'
              (inVD + 1) (inVE.insert inVD ⟨t, lv⟩) inLD inLE k).map
              fun p => ({ p.1 with step := .loadEmit p.1.step }, p.2)
        else none)
        (fun entry =>
          let hits' := if hits.contains entry.slot then hits else entry.slot :: hits
          let lv : IVal K t := (.imm default, .var entry.vn)
          (checkStoreArmFlat tgt allowNewLoads letFuel loadFuel tbl hits'
            (inVD + 1) (inVE.insert inVD ⟨t, lv⟩) inLD inLE k).map
            fun p => ({ p.1 with step := .loadReuse entry.slot p.1.step }, p.2)))
    (fun {st} _ a tail =>
      let aKey := ikey (resolveEnvArg inVD inVE a)
      (checkStoreTailFlat tgt letFuel inLD inLE tail).map fun tailPlan =>
        ({ step := .store tailPlan, storeTy := st, storeAddr := aKey, hitSlots := hits }, tbl))
    (fun _ {_} _ _ _ _ => none) (fun _ {_} _ _ _ _ => none)
    (fun _ {_} _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun {_} _ _ => none) (fun _ => none) (fun _ {_} _ => none) none (fun {_} _ _ => none)
termination_by structural tf

/-- Bi-environment direct `TFlat` mirror of `IfOptImpl.checkStoreArms`. -/
@[expose] def checkStoreArmsBiFlat (bitsOnly : Bool) (tgt : ArmTarget)
    (inVDT : Nat) (inVET : Trie ((t : Ty) × IVal K t))
    (inVDE : Nat) (inVEE : Trie ((t : Ty) × IVal K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    (outVD : Nat) {rs : List Ty} (t e : TFlat rs) : Option StoreDiamondPlan := do
  let tbl0 : SymTbl := ⟨outVD, [], []⟩
  let (apT, tbl1) ← checkStoreArmFlat tgt true 12 2 tbl0 [] inVDT inVET inLD inLE t
  guard (isSelectTyWith bitsOnly apT.storeTy)
  let (apE, _) ← checkStoreArmFlat tgt false 12 0 tbl1 [] inVDE inVEE inLD inLE e
  match tyDecEq apT.storeTy apE.storeTy with
  | isFalse _ => none
  | isTrue _ =>
    guard (fKeyBeq apT.storeAddr apE.storeAddr)
    let numLoads := tbl1.loads.length
    guard ((List.range numLoads).all fun s => apE.hitSlots.contains s)
    pure ⟨apT.step, apE.step, apT.storeTy, numLoads⟩

/-- Direct `TFlat` mirror of `IfOptImpl.checkStoreArms`. -/
@[expose] def checkStoreArmsFlat (bitsOnly : Bool) (tgt : ArmTarget)
    (inVD : Nat) (inVE : Trie ((t : Ty) × IVal K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    (outVD : Nat) {rs : List Ty} (t e : TFlat rs) : Option StoreDiamondPlan :=
  checkStoreArmsBiFlat bitsOnly tgt inVD inVE inVD inVE inLD inLE outVD t e

/-- Direct `TFlat` mirror of `IfOptImpl.checkDiamondWith`. -/
@[expose] def checkDiamondFlat (bitsOnly : Bool) (jId : Nat) (jTs : List Ty)
    (inVD : Nat) (inVE : Trie ((t : Ty) × IVal K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    (outVD : Nat) {rs : List Ty} (tf : TFlat rs) : Option DiamondPlan :=
  TFlat.casesOn (motive_1 := fun _ => Option DiamondPlan) tf
    (fun {ts} _ k =>
      let wrapped := dummyIVals (V := K) ts outVD
      (checkDiamondFlat bitsOnly jId jTs (inVD + ts.length) (insertTupEnv inVD inVE wrapped)
        inLD inLE (outVD + ts.length) k).map .let_)
    (fun _ _ => none) (fun _ _ => none)
    (fun t _ k =>
      let inVE' := inVE.insert inVD ⟨t, (.imm default, .var outVD)⟩
      (checkDiamondFlat bitsOnly jId jTs (inVD + 1) inVE' inLD inLE (outVD + 1) k).map .load)
    (fun {_} _ _ k =>
      (checkDiamondFlat bitsOnly jId jTs inVD inVE inLD inLE outVD k).map .store)
    (fun _ {_} bs _ k _ =>
      let wrapped := dummyIVals (V := K) bs outVD
      (checkDiamondFlat bitsOnly jId jTs (inVD + bs.length) (insertTupEnv inVD inVE wrapped)
        inLD inLE (outVD + bs.length) k).map .call)
    (fun _ {_} _ _ _ _ => none) (fun _ {_} _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ t e =>
      if isSelectSigWith bitsOnly jTs then
        let fallback (_ : Unit) :=
          (checkStoreArmsFlat bitsOnly (.loc jId jTs) inVD inVE inLD inLE outVD t e).map .jnzStore
        Option.casesOn (checkArmFlat (.loc jId jTs) 2 4 inLD inLE t) (fallback ()) fun rT =>
          Option.casesOn (checkArmFlat (.loc jId jTs) 2 4 inLD inLE e) (fallback ()) fun rE =>
            some (.jnz rT.1 rE.1)
      else none)
    (fun {_} _ _ => none) (fun _ => none) (fun _ {_} _ => none) none (fun {_} _ _ => none)
termination_by structural tf

/-- Direct `TFlat` mirror of `IfOptImpl.mkPairIValArg`. -/
@[expose] def mkPairIValArgFlat {rs : List Ty} {a b : Ty}
    (outVD : Nat) (x : Arg (IVal K) a) (y : Arg (IVal K) b)
    (cont : Nat → Arg (IVal K) (.pair a b) → TFlat rs) : TFlat rs :=
  let vx := iout x
  let vy := iout y
  let emit (_ : Unit) :=
    .let_ ⟨.mkpair a b, (idxArg outVD vx, idxArg outVD vy, ())⟩
      (cont (outVD + 1) (.var (.var outVD, .var outVD)))
  Arg.casesOn vx (fun _ => emit ()) fun cx =>
    Arg.casesOn vy (fun _ => emit ()) fun cy => cont outVD (.imm (cx, cy))

/-- Direct `TFlat` mirror of `IfOptImpl.splitPairIVal`. -/
@[expose] def splitPairIValFlat {rs : List Ty} {a b : Ty}
    (outVD : Nat) (p : Arg (IVal K) (.pair a b))
    (cont : Nat → Arg (IVal K) a → Arg (IVal K) b → TFlat rs) : TFlat rs :=
  Arg.casesOn (iout p)
    (fun v =>
      .let_ ⟨.unpair a b, (idxArg outVD (.var v), ())⟩
        (cont (outVD + 2)
          (.var (.var outVD, .var outVD))
          (.var (.var (outVD + 1), .var (outVD + 1)))))
    (fun c => cont outVD (.imm c.1) (.imm c.2))

/-- Direct `TFlat` mirror of `IfOptImpl.emitSelectTyIVal`. -/
@[expose] def emitSelectTyIValFlat {rs : List Ty} (c : Arg K .bool)
    (t : Ty) (outVD : Nat) (aT aE : Arg (IVal K) t)
    (cont : Nat → Arg (IVal K) t → TFlat rs) : TFlat rs :=
  Ty.casesOn
    (motive := fun u =>
      Arg (IVal K) u → Arg (IVal K) u → (Nat → Arg (IVal K) u → TFlat rs) → TFlat rs)
    t
    (fun aT aE cont =>
      if fKeyBeq (ikey aT) (ikey aE) then cont outVD aT
      else
        .let_ ⟨.select .bool, (idxArg outVD c, idxArg outVD (iout aT), idxArg outVD (iout aE), ())⟩
          (cont (outVD + 1) (.var (.var outVD, .var outVD))))
    (fun n aT aE cont =>
      if fKeyBeq (ikey aT) (ikey aE) then cont outVD aT
      else
        .let_ ⟨.select (.bits n),
            (idxArg outVD c, idxArg outVD (iout aT), idxArg outVD (iout aE), ())⟩
          (cont (outVD + 1) (.var (.var outVD, .var outVD))))
    (fun _ aT _ cont => cont outVD aT)
    (fun a b aT aE cont =>
      if fKeyBeq (ikey aT) (ikey aE) then cont outVD aT
      else
        splitPairIValFlat outVD aT fun od₁ aT₁ aT₂ =>
        splitPairIValFlat od₁ aE fun od₂ aE₁ aE₂ =>
        emitSelectTyIValFlat c a od₂ aT₁ aE₁ fun od₃ r₁ =>
        emitSelectTyIValFlat c b od₃ aT₂ aE₂ fun od₄ r₂ =>
        mkPairIValArgFlat od₄ r₁ r₂ cont)
    aT aE cont
termination_by structural t

/-- Direct `TFlat` mirror of `IfOptImpl.emitSelectTupIVal`. -/
@[expose] def emitSelectTupIValFlat {rs : List Ty} (c : Arg K .bool)
    (ts : List Ty) (outVD : Nat) (asT asE : Tup (Arg (IVal K)) ts)
    (cont : Nat → Tup (Arg (IVal K)) ts → TFlat rs) : TFlat rs :=
  List.casesOn
    (motive := fun s =>
      Tup (Arg (IVal K)) s → Tup (Arg (IVal K)) s →
        (Nat → Tup (Arg (IVal K)) s → TFlat rs) → TFlat rs)
    ts
    (fun _ _ cont => cont outVD ())
    (fun t ts' asT asE cont =>
      emitSelectTyIValFlat c t outVD asT.1 asE.1 fun od' r =>
      emitSelectTupIValFlat c ts' od' asT.2 asE.2 fun od'' rs' =>
      cont od'' (r, rs'))
    asT asE cont
termination_by structural ts

/-- Direct `TFlat` mirror of `IfOptImpl.emitSelectTy`. -/
@[expose] def emitSelectTyFlat {rs : List Ty} (c : Arg K .bool) (t : Ty) (outVD : Nat)
    (aT aE : Arg (IVal K) t) (cont : Nat → Arg K t → TFlat rs) : TFlat rs :=
  emitSelectTyIValFlat c t outVD aT aE fun od' r => cont od' (iout r)

/-- Direct `TFlat` mirror of `IfOptImpl.emitSelectTup`. -/
@[expose] def emitSelectTupFlat {rs : List Ty} (c : Arg K .bool) (ts : List Ty) (outVD : Nat)
    (asT asE : Tup (Arg (IVal K)) ts)
    (cont : Nat → Tup (Arg K) ts → TFlat rs) : TFlat rs :=
  emitSelectTupIValFlat c ts outVD asT asE fun od' sel => cont od' (tupIOut sel)

/-- Direct `TFlat` mirror of `IfOptImpl.hoistArm`. -/
@[expose] def hoistArmFlat {rs : List Ty} (jTs : List Ty) (plan : ArmPlan) (tf : TFlat rs)
    (inVD : Nat) (inVE : Trie ((t : Ty) × IVal K t)) (outVD : Nat)
    (cont : Nat → Tup (Arg (IVal K)) jTs → TFlat rs) : TFlat rs :=
  ArmPlan.casesOn plan
    (TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
      (fun {_} _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun {_} _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
      (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun {ts} _ args =>
        let args' := resolveEnvArgs inVD inVE args
        match listTyDecEq ts jTs with
        | isTrue h => cont outVD (h ▸ args')
        | isFalse _ => .hlt)
      (fun _ => .hlt) (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
    (TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
      (fun {_} _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun {_} _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
      (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun {_} _ _ => .hlt)
      (fun vs =>
        let vs' := resolveEnvArgs inVD inVE vs
        match listTyDecEq rs jTs with
        | isTrue h => cont outVD (h ▸ vs')
        | isFalse _ => .hlt)
      (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
    (fun rest =>
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        (fun {ts} op k =>
          let args' := resolveEnvArgs inVD inVE op.args
          let wrapped := freshIVals ts (Tup.levels ts outVD) outVD
          .let_ ⟨op.code, idxArgs outVD (tupIOut args')⟩
            (hoistArmFlat jTs rest k (inVD + ts.length) (insertTupEnv inVD inVE wrapped)
              (outVD + ts.length) cont))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
        (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ => .hlt) (fun _ => .hlt) (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
    (fun pT pE =>
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        (fun {_} _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
        (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt)
        (fun c t e =>
          let c' := iout (resolveEnvArg inVD inVE c)
          hoistArmFlat jTs pT t inVD inVE outVD fun od₁ argsT =>
          hoistArmFlat jTs pE e inVD inVE od₁ fun od₂ argsE =>
          emitSelectTupIValFlat c' jTs od₂ argsT argsE cont)
        (fun {_} _ _ => .hlt) (fun _ => .hlt) (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
termination_by structural plan

/-- Bi-environment direct `TFlat` mirror of `IfOptImpl.hoistJnzArms`. -/
@[expose] def hoistJnzArmsBiFlat {rs : List Ty} (jTs : List Ty)
    (pT pE : ArmPlan) (c : Arg K .bool) (t e : TFlat rs)
    (inVDT : Nat) (inVET : Trie ((t : Ty) × IVal K t))
    (inVDE : Nat) (inVEE : Trie ((t : Ty) × IVal K t)) (outVD : Nat)
    (fin : Nat → Tup (Arg K) jTs → TFlat rs) : TFlat rs :=
  hoistArmFlat jTs pT t inVDT inVET outVD fun od₁ argsT =>
  hoistArmFlat jTs pE e inVDE inVEE od₁ fun od₂ argsE =>
  emitSelectTupFlat c jTs od₂ argsT argsE fin

/-- Direct `TFlat` mirror of `IfOptImpl.hoistJnzArms`. -/
@[expose] def hoistJnzArmsFlat {rs : List Ty} (jTs : List Ty)
    (pT pE : ArmPlan) (c : Arg K .bool) (t e : TFlat rs)
    (inVD : Nat) (inVE : Trie ((t : Ty) × IVal K t)) (outVD : Nat)
    (fin : Nat → Tup (Arg K) jTs → TFlat rs) : TFlat rs :=
  hoistJnzArmsBiFlat jTs pT pE c t e inVD inVE inVD inVE outVD fin

/-- Direct `TFlat` mirror of `IfOptImpl.hoistStoreTail`. -/
@[expose] def hoistStoreTailFlat {rs : List Ty} (jTs : List Ty) (plan : StoreTail) (tf : TFlat rs)
    (inVD : Nat) (inVE : Trie ((t : Ty) × IVal K t)) (outVD : Nat)
    (cont : Nat → Tup (Arg (IVal K)) jTs → TFlat rs) : TFlat rs :=
  StoreTail.casesOn plan
    (TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
      (fun {_} _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun {_} _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
      (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun {ts} _ args =>
        let args' := resolveEnvArgs inVD inVE args
        match listTyDecEq ts jTs with
        | isTrue h => cont outVD (h ▸ args')
        | isFalse _ => .hlt)
      (fun _ => .hlt) (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
    (TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
      (fun {_} _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun {_} _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
      (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
      (fun {_} _ _ => .hlt)
      (fun vs =>
        let vs' := resolveEnvArgs inVD inVE vs
        match listTyDecEq rs jTs with
        | isTrue h => cont outVD (h ▸ vs')
        | isFalse _ => .hlt)
      (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
    (fun rest =>
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        (fun {ts} op k =>
          let args' := resolveEnvArgs inVD inVE op.args
          let wrapped := freshIVals ts (Tup.levels ts outVD) outVD
          .let_ ⟨op.code, idxArgs outVD (tupIOut args')⟩
            (hoistStoreTailFlat jTs rest k (inVD + ts.length) (insertTupEnv inVD inVE wrapped)
              (outVD + ts.length) cont))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
        (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ => .hlt) (fun _ => .hlt) (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
termination_by structural plan

/-- Direct `TFlat` mirror of `IfOptImpl.hoistStoreStep`. -/
@[expose] def hoistStoreStepFlat {rs : List Ty} (jTs : List Ty) (st : Ty)
    (plan : StoreStep) (tf : TFlat rs) (inVD : Nat) (inVE : Trie ((t : Ty) × IVal K t))
    (outVD : Nat) (loads : List ((t : Ty) × IVal K t))
    (cont : Nat → List ((t : Ty) × IVal K t) → Arg (IVal K) st → Arg (IVal K) i64 →
      Tup (Arg (IVal K)) jTs → TFlat rs) :
    TFlat rs :=
  StoreStep.casesOn plan
    (fun rest =>
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        (fun {ts} op k =>
          let args' := resolveEnvArgs inVD inVE op.args
          let wrapped := freshIVals ts (Tup.levels ts outVD) outVD
          .let_ ⟨op.code, idxArgs outVD (tupIOut args')⟩
            (hoistStoreStepFlat jTs st rest k (inVD + ts.length) (insertTupEnv inVD inVE wrapped)
              (outVD + ts.length) loads cont))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
        (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ => .hlt) (fun _ => .hlt) (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
    (fun rest =>
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        (fun {_} _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt)
        (fun t a k =>
          let a' := iout (resolveEnvArg inVD inVE a)
          let iv : IVal K t := (.var outVD, .var outVD)
          let inVE' := inVE.insert inVD ⟨t, iv⟩
          .load t (idxArg outVD a')
            (hoistStoreStepFlat jTs st rest k (inVD + 1) inVE' (outVD + 1)
              (loads ++ [⟨t, iv⟩]) cont))
        (fun {_} _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
        (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ => .hlt) (fun _ => .hlt) (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
    (fun slot rest =>
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        (fun {_} _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt)
        (fun t _ k =>
          Option.casesOn loads[slot]? .hlt fun p =>
            match tyDecEq p.1 t with
            | isTrue h =>
              let inVE' := inVE.insert inVD ⟨t, h ▸ p.2⟩
              hoistStoreStepFlat jTs st rest k (inVD + 1) inVE' outVD loads cont
            | isFalse _ => .hlt)
        (fun {_} _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
        (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ => .hlt) (fun _ => .hlt) (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
    (fun tail =>
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        (fun {_} _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {st'} v a k =>
          let v' := resolveEnvArg inVD inVE v
          let a' := resolveEnvArg inVD inVE a
          match tyDecEq st' st with
          | isTrue h =>
            hoistStoreTailFlat jTs tail k inVD inVE outVD fun od' exitArgs =>
              cont od' loads (h ▸ v') a' exitArgs
          | isFalse _ => .hlt)
        (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
        (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ => .hlt) (fun _ => .hlt) (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
termination_by structural plan

/-- Bi-environment direct `TFlat` mirror of `IfOptImpl.hoistStoreArms`. -/
@[expose] def hoistStoreArmsBiFlat {rs : List Ty} (jTs : List Ty)
    (sp : StoreDiamondPlan) (c : Arg K .bool) (t e : TFlat rs)
    (inVDT : Nat) (inVET : Trie ((t : Ty) × IVal K t))
    (inVDE : Nat) (inVEE : Trie ((t : Ty) × IVal K t)) (outVD : Nat)
    (fin : Nat → Tup (Arg K) jTs → TFlat rs) : TFlat rs :=
  hoistStoreStepFlat jTs sp.storeTy sp.armT t inVDT inVET outVD [] fun od₁ loads₁ vT aT argsT =>
  hoistStoreStepFlat jTs sp.storeTy sp.armE e inVDE inVEE od₁ loads₁ fun od₂ _ vE _ argsE =>
  emitSelectTyFlat c sp.storeTy od₂ vT vE fun od₃ selVal =>
  .store (idxArg od₃ selVal) (idxArg od₃ (iout aT))
    (emitSelectTupFlat c jTs od₃ argsT argsE fin)

/-- Direct `TFlat` mirror of `IfOptImpl.hoistStoreArms`. -/
@[expose] def hoistStoreArmsFlat {rs : List Ty} (jTs : List Ty)
    (sp : StoreDiamondPlan) (c : Arg K .bool) (t e : TFlat rs)
    (inVD : Nat) (inVE : Trie ((t : Ty) × IVal K t)) (outVD : Nat)
    (fin : Nat → Tup (Arg K) jTs → TFlat rs) : TFlat rs :=
  hoistStoreArmsBiFlat jTs sp c t e inVD inVE inVD inVE outVD fin

/-- Direct `TFlat` mirror of `IfOptImpl.hoistDiamond`. -/
@[expose] def hoistDiamondFlat {rs : List Ty} {jTs : List Ty} (jLbl : KL jTs)
    (plan : DiamondPlan) (tf : TFlat rs) (inVD : Nat) (inVE : Trie ((t : Ty) × IVal K t))
    (outVD outLD : Nat) : TFlat rs :=
  DiamondPlan.casesOn plan
    (fun pT pE =>
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        (fun {_} _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
        (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt)
        (fun c t e =>
          let c' := iout (resolveEnvArg inVD inVE c)
          hoistJnzArmsFlat jTs pT pE c' t e inVD inVE outVD fun od' selArgs =>
            .jump (idxLabel outLD jLbl) (idxArgs od' selArgs))
        (fun {_} _ _ => .hlt) (fun _ => .hlt) (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
    (fun sp =>
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        (fun {_} _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
        (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt)
        (fun c t e =>
          let c' := iout (resolveEnvArg inVD inVE c)
          hoistStoreArmsFlat jTs sp c' t e inVD inVE outVD fun od' selArgs =>
            .jump (idxLabel outLD jLbl) (idxArgs od' selArgs))
        (fun {_} _ _ => .hlt) (fun _ => .hlt) (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
    (fun rest =>
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        (fun {ts} op k =>
          let args' := resolveEnvArgs inVD inVE op.args
          let wrapped := freshIVals ts (Tup.levels ts outVD) outVD
          .let_ ⟨op.code, idxArgs outVD (tupIOut args')⟩
            (hoistDiamondFlat jLbl rest k (inVD + ts.length) (insertTupEnv inVD inVE wrapped)
              (outVD + ts.length) outLD))
        (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
        (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ => .hlt) (fun _ => .hlt) (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
    (fun rest =>
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        (fun {_} _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt)
        (fun t a k =>
          let a' := iout (resolveEnvArg inVD inVE a)
          let inVE' := inVE.insert inVD ⟨t, (.var outVD, .var outVD)⟩
          .load t (idxArg outVD a')
            (hoistDiamondFlat jLbl rest k (inVD + 1) inVE' (outVD + 1) outLD))
        (fun {_} _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
        (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ => .hlt) (fun _ => .hlt) (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
    (fun rest =>
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        (fun {_} _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} v a k =>
          let v' := iout (resolveEnvArg inVD inVE v)
          let a' := iout (resolveEnvArg inVD inVE a)
          .store (idxArg outVD v') (idxArg outVD a')
            (hoistDiamondFlat jLbl rest k inVD inVE outVD outLD))
        (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ _ => .hlt)
        (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ => .hlt) (fun _ => .hlt) (fun _ {_} _ => .hlt) .hlt (fun {_} _ _ => .hlt))
    (fun rest =>
      TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
        (fun {_} _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ => .hlt) (fun _ _ _ => .hlt)
        (fun {_} _ _ _ => .hlt)
        (fun f {_} bs args k h =>
          let args' := resolveEnvArgs inVD inVE args
          let wrapped := freshIVals bs (Tup.levels bs outVD) outVD
          .call f bs (hint := h) (idxArgs outVD (tupIOut args'))
            (hoistDiamondFlat jLbl rest k (inVD + bs.length) (insertTupEnv inVD inVE wrapped)
              (outVD + bs.length) outLD))
        (fun _ {_} _ _ _ _ => .hlt) (fun _ {_} _ _ _ => .hlt) (fun _ _ _ _ _ => .hlt)
        (fun _ _ _ => .hlt) (fun {_} _ _ => .hlt) (fun _ => .hlt) (fun _ {_} _ => .hlt) .hlt
        (fun {_} _ _ => .hlt))
termination_by structural plan

set_option backward.match.sparseCases true in
/-- Bi-environment direct `TFlat` mirror of `IfOptImpl.tryPureJnzDiamond`. -/
@[expose] def tryPureJnzDiamondBiFlat {rs : List Ty} (bitsOnly : Bool)
    (c : Arg K .bool) (t e : TFlat rs)
    (inVDT : Nat) (inVET : Trie ((t : Ty) × IVal K t))
    (inVDE : Nat) (inVEE : Trie ((t : Ty) × IVal K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    (outVD outLD : Nat) : Option (TFlat rs) :=
  Option.casesOn (findFirstJumpFlat 8 inLD inLE t)
    (if isSelectSigWith bitsOnly rs then
      match checkArmFlat .ret 2 4 inLD inLE t,
            checkArmFlat .ret 2 4 inLD inLE e with
      | some (pT, _), some (pE, _) =>
        some (hoistJnzArmsBiFlat rs pT pE c t e inVDT inVET inVDE inVEE outVD fun od' selArgs =>
          .ret (idxArgs od' selArgs))
      | _, _ => none
    else none)
    (fun ⟨jTs, jId, jLbl⟩ =>
      if isSelectSigWith bitsOnly jTs then
        match checkArmFlat (.tag jId jTs) 2 4 inLD inLE t,
              checkArmFlat (.tag jId jTs) 2 4 inLD inLE e with
        | some (pT, _), some (pE, _) =>
          some (hoistJnzArmsBiFlat jTs pT pE c t e inVDT inVET inVDE inVEE outVD fun od' selArgs =>
            .jump (idxLabel outLD jLbl) (idxArgs od' selArgs))
        | _, _ => none
      else none)

/-- Direct `TFlat` mirror of `IfOptImpl.tryPureJnzDiamond`. -/
@[expose] def tryPureJnzDiamondFlat {rs : List Ty} (bitsOnly : Bool)
    (c : Arg K .bool) (t e : TFlat rs)
    (inVD : Nat) (inVE : Trie ((t : Ty) × IVal K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    (outVD outLD : Nat) : Option (TFlat rs) :=
  tryPureJnzDiamondBiFlat bitsOnly c t e inVD inVE inVD inVE inLD inLE outVD outLD

/-- Bi-environment direct `TFlat` mirror of `IfOptImpl.tryStoreJnzDiamond`. -/
@[expose] def tryStoreJnzDiamondBiFlat {rs : List Ty} (bitsOnly : Bool)
    (c : Arg K .bool) (t e : TFlat rs)
    (inVDT : Nat) (inVET : Trie ((t : Ty) × IVal K t))
    (inVDE : Nat) (inVEE : Trie ((t : Ty) × IVal K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    (outVD outLD : Nat) : Option (TFlat rs) :=
  Option.casesOn (findFirstJumpStoreFlat 16 inLD inLE t)
    (if isSelectSigWith bitsOnly rs then
      (checkStoreArmsBiFlat bitsOnly .ret
          inVDT inVET inVDE inVEE inLD inLE outVD t e).map fun sp =>
        hoistStoreArmsBiFlat rs sp c t e inVDT inVET inVDE inVEE outVD fun od' selArgs =>
          .ret (idxArgs od' selArgs)
    else none)
    (fun ⟨jTs, jId, jLbl⟩ =>
      if isSelectSigWith bitsOnly jTs then
        (checkStoreArmsBiFlat bitsOnly (.tag jId jTs)
            inVDT inVET inVDE inVEE inLD inLE outVD t e).map fun sp =>
          hoistStoreArmsBiFlat jTs sp c t e inVDT inVET inVDE inVEE outVD fun od' selArgs =>
            .jump (idxLabel outLD jLbl) (idxArgs od' selArgs)
      else none)

/-- Direct `TFlat` mirror of `IfOptImpl.tryStoreJnzDiamond`. -/
@[expose] def tryStoreJnzDiamondFlat {rs : List Ty} (bitsOnly : Bool)
    (c : Arg K .bool) (t e : TFlat rs)
    (inVD : Nat) (inVE : Trie ((t : Ty) × IVal K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    (outVD outLD : Nat) : Option (TFlat rs) :=
  tryStoreJnzDiamondBiFlat bitsOnly c t e inVD inVE inVD inVE inLD inLE outVD outLD

/-- Bi-environment direct `TFlat` mirror of `IfOptImpl.tryJnzDiamond`. -/
@[expose] def tryJnzDiamondBiFlat {rs : List Ty} (bitsOnly : Bool)
    (c : Arg K .bool) (t e : TFlat rs)
    (inVDT : Nat) (inVET : Trie ((t : Ty) × IVal K t))
    (inVDE : Nat) (inVEE : Trie ((t : Ty) × IVal K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    (outVD outLD : Nat) : Option (TFlat rs) :=
  Option.casesOn
    (tryPureJnzDiamondBiFlat bitsOnly c t e inVDT inVET inVDE inVEE inLD inLE outVD outLD)
    (tryStoreJnzDiamondBiFlat bitsOnly c t e inVDT inVET inVDE inVEE inLD inLE outVD outLD)
    some

/-- Direct `TFlat` mirror of `IfOptImpl.tryJnzDiamond`. -/
@[expose] def tryJnzDiamondFlat {rs : List Ty} (bitsOnly : Bool)
    (c : Arg K .bool) (t e : TFlat rs)
    (inVD : Nat) (inVE : Trie ((t : Ty) × IVal K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    (outVD outLD : Nat) : Option (TFlat rs) :=
  tryJnzDiamondBiFlat bitsOnly c t e inVD inVE inVD inVE inLD inLE outVD outLD

/-- Direct `TFlat` mirror of `IfOptImpl.isJumpTag0`. -/
@[expose] def isJumpTag0Flat (bId inLD : Nat)
    (inLE : Trie ((ts : List Ty) × JLabel KL ts)) {rs : List Ty} (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun {_} _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
    (fun {_} _ _ _ => false) (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ _ => false)
    (fun _ {_} _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
    (fun {ts} j _ =>
      List.casesOn ts
        (Option.casesOn (resolveLabel inLD inLE [] j) false fun jl =>
          JLabel.casesOn (motive := fun _ => Bool) jl
            (fun _ => false) (fun _ => false) (fun id _ => id == bId))
        (fun _ _ => false))
    (fun _ => false) (fun _ {_} _ => false) false (fun {_} _ _ => false)

/-- Direct `TFlat` mirror of `IfOptImpl.noTagJump`. -/
@[expose] def noTagJumpFlat (fuel bId inLD : Nat)
    (inLE : Trie ((ts : List Ty) × JLabel KL ts)) {rs : List Ty} (tf : TFlat rs) : Bool :=
  Nat.casesOn fuel false fun fuel' =>
    TFlat.casesOn (motive_1 := fun _ => Bool) tf
      (fun {_} _ k => noTagJumpFlat fuel' bId inLD inLE k)
      (fun _ k => noTagJumpFlat fuel' bId inLD inLE k)
      (fun _ k => noTagJumpFlat fuel' bId inLD inLE k)
      (fun _ _ k => noTagJumpFlat fuel' bId inLD inLE k)
      (fun {_} _ _ k => noTagJumpFlat fuel' bId inLD inLE k)
      (fun _ {_} _ _ k _ => noTagJumpFlat fuel' bId inLD inLE k)
      (fun _ {_} _ _ _ k => noTagJumpFlat fuel' bId inLD inLE k)
      (fun _ {_} _ _ k => noTagJumpFlat fuel' bId inLD inLE k)
      (fun _ _ _ _ _ => false)
      (fun _ t e => noTagJumpFlat fuel' bId inLD inLE t && noTagJumpFlat fuel' bId inLD inLE e)
      (fun {ts} j _ =>
        Option.casesOn (resolveLabel inLD inLE ts j) true fun jl =>
          JLabel.casesOn (motive := fun _ => Bool) jl
            (fun _ => true) (fun _ => true) (fun id _ => id != bId))
      (fun _ => true) (fun _ {_} _ => true) true (fun {_} _ _ => false)
termination_by structural fuel

/-- Direct `TFlat` mirror of `IfOptImpl.noGroupExpr`. -/
@[expose] def noGroupFlat (fuel : Nat) {rs : List Ty} (tf : TFlat rs) : Bool :=
  Nat.casesOn fuel false fun fuel' =>
    TFlat.casesOn (motive_1 := fun _ => Bool) tf
      (fun {_} _ k => noGroupFlat fuel' k)
      (fun _ k => noGroupFlat fuel' k)
      (fun _ k => noGroupFlat fuel' k)
      (fun _ _ k => noGroupFlat fuel' k)
      (fun {_} _ _ k => noGroupFlat fuel' k)
      (fun _ {_} _ _ k _ => noGroupFlat fuel' k)
      (fun _ {_} _ _ _ k => noGroupFlat fuel' k)
      (fun _ {_} _ _ k => noGroupFlat fuel' k)
      (fun _ _ _ _ _ => false)
      (fun _ t e => noGroupFlat fuel' t && noGroupFlat fuel' e)
      (fun {_} _ _ => true) (fun _ => true) (fun _ {_} _ => true) true (fun {_} _ _ => false)
termination_by structural fuel

/-- Direct `TFlat` mirror of `IfOptImpl.tryShortJnz`. -/
@[expose] def tryShortJnzFlat {rs : List Ty}
    (bId : Nat) (b0 : TFlat rs) (inVD0 : Nat) (inVE0 : Trie ((t : Ty) × IVal K t))
    (c : Arg K .bool) (t e : TFlat rs)
    (inVD : Nat) (inVE : Trie ((t : Ty) × IVal K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    (outVD outLD : Nat) : Option (TFlat rs) :=
  if noTagJumpFlat 32 bId inLD inLE t && noTagJumpFlat 32 bId inLD inLE e then
    tryJnzDiamondFlat true c t e inVD inVE inLD inLE outVD outLD
  else if isJumpTag0Flat bId inLD inLE e && noTagJumpFlat 32 bId inLD inLE t then
    tryJnzDiamondBiFlat true c t b0 inVD inVE inVD0 inVE0 inLD inLE outVD outLD
  else if isJumpTag0Flat bId inLD inLE t && noTagJumpFlat 32 bId inLD inLE e then
    tryJnzDiamondBiFlat true c b0 e inVD0 inVE0 inVD inVE inLD inLE outVD outLD
  else none

/-- Direct `TFlat` mirror of `IfOptImpl.hasShortCand`. -/
@[expose] def hasShortCandFlat {rs : List Ty}
    (bId : Nat) (b0 : TFlat rs) (inVD0 : Nat) (inVE0 : Trie ((t : Ty) × IVal K t))
    (fuel inVD : Nat) (inVE : Trie ((t : Ty) × IVal K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    (outVD : Nat) (tf : TFlat rs) : Bool :=
  Nat.casesOn fuel false fun fuel' =>
    TFlat.casesOn (motive_1 := fun _ => Bool) tf
      (fun {ts} _ k =>
        let wrapped := dummyIVals (V := K) ts outVD
        hasShortCandFlat bId b0 inVD0 inVE0 fuel'
          (inVD + ts.length) (insertTupEnv inVD inVE wrapped) inLD inLE (outVD + ts.length) k)
      (fun _ _ => false) (fun _ _ => false)
      (fun t _ k =>
        let inVE' := inVE.insert inVD ⟨t, (.imm default, .var outVD)⟩
        hasShortCandFlat bId b0 inVD0 inVE0 fuel' (inVD + 1) inVE' inLD inLE (outVD + 1) k)
      (fun {_} _ _ k => hasShortCandFlat bId b0 inVD0 inVE0 fuel' inVD inVE inLD inLE outVD k)
      (fun _ {_} bs _ k _ =>
        let wrapped := dummyIVals (V := K) bs outVD
        hasShortCandFlat bId b0 inVD0 inVE0 fuel'
          (inVD + bs.length) (insertTupEnv inVD inVE wrapped) inLD inLE (outVD + bs.length) k)
      (fun _ {_} bs _ _ k =>
        let wrapped := dummyIVals (V := K) bs outVD
        hasShortCandFlat bId b0 inVD0 inVE0 fuel'
          (inVD + bs.length) (insertTupEnv inVD inVE wrapped) inLD inLE (outVD + bs.length) k)
      (fun _ {_} bs _ k =>
        let wrapped := dummyIVals (V := K) bs outVD
        hasShortCandFlat bId b0 inVD0 inVE0 fuel'
          (inVD + bs.length) (insertTupEnv inVD inVE wrapped) inLD inLE (outVD + bs.length) k)
      (fun _ _ _ _ _ => false)
      (fun c t e =>
        let c' := iout (resolveEnvArg inVD inVE c)
        if noTagJumpFlat 32 bId inLD inLE t && noTagJumpFlat 32 bId inLD inLE e then
          if (tryJnzDiamondFlat true c' t e inVD inVE inLD inLE outVD 0).isSome then false
          else
            hasShortCandFlat bId b0 inVD0 inVE0 fuel' inVD inVE inLD inLE outVD t ||
            hasShortCandFlat bId b0 inVD0 inVE0 fuel' inVD inVE inLD inLE outVD e
        else if isJumpTag0Flat bId inLD inLE e && noTagJumpFlat 32 bId inLD inLE t then
          (tryJnzDiamondBiFlat true c' t b0 inVD inVE inVD0 inVE0 inLD inLE outVD 0).isSome ||
          hasShortCandFlat bId b0 inVD0 inVE0 fuel' inVD inVE inLD inLE outVD t
        else if isJumpTag0Flat bId inLD inLE t && noTagJumpFlat 32 bId inLD inLE e then
          (tryJnzDiamondBiFlat true c' b0 e inVD0 inVE0 inVD inVE inLD inLE outVD 0).isSome ||
          hasShortCandFlat bId b0 inVD0 inVE0 fuel' inVD inVE inLD inLE outVD e
        else
          hasShortCandFlat bId b0 inVD0 inVE0 fuel' inVD inVE inLD inLE outVD t ||
          hasShortCandFlat bId b0 inVD0 inVE0 fuel' inVD inVE inLD inLE outVD e)
      (fun {_} _ _ => false) (fun _ => false) (fun _ {_} _ => false) false (fun {_} _ _ => false)
termination_by structural fuel

/-- Direct `TFlat` mirror of `IfOptImpl.canShortGroup`. -/
@[expose] def canShortGroupFlat {rs : List Ty}
    (bId : Nat) (b0 : TFlat rs) (inVD0 : Nat) (inVE0 : Trie ((t : Ty) × IVal K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    (outVD : Nat) (k : TFlat rs) : Bool :=
  noTagJumpFlat 32 bId inLD inLE b0 && noGroupFlat 32 k &&
    hasShortCandFlat bId b0 inVD0 inVE0 32 inVD0 inVE0 inLD inLE outVD k

/-- Direct `TFlat` mirror of `IfOptImpl.ifOptShort`. -/
@[expose] def ifOptShortFlat {rs : List Ty}
    (bId : Nat) (b0 : TFlat rs) (inVD0 : Nat) (inVE0 : Trie ((t : Ty) × IVal K t))
    (fuel : Nat) (tf : TFlat rs) (inVD : Nat) (inVE : Trie ((t : Ty) × IVal K t))
    (inLD : Nat) (inLE : Trie ((ts : List Ty) × JLabel KL ts))
    (outVD outLD : Nat) : TFlat rs :=
  Nat.casesOn fuel .hlt fun fuel' =>
    TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
      (fun {ts} op k =>
        let args' := resolveEnvArgs inVD inVE op.args
        let wrapped := freshIVals ts (Tup.levels ts outVD) outVD
        .let_ ⟨op.code, idxArgs outVD (tupIOut args')⟩
          (ifOptShortFlat bId b0 inVD0 inVE0 fuel' k
            (inVD + ts.length) (insertTupEnv inVD inVE wrapped)
            inLD inLE (outVD + ts.length) outLD))
      (fun sym k =>
        let inVE' := inVE.insert inVD ⟨i64, (.var outVD, .var outVD)⟩
        .roAddr sym
          (ifOptShortFlat bId b0 inVD0 inVE0 fuel' k (inVD + 1) inVE' inLD inLE (outVD + 1) outLD))
      (fun sym k =>
        let inVE' := inVE.insert inVD ⟨i64, (.var outVD, .var outVD)⟩
        .fnAddr sym
          (ifOptShortFlat bId b0 inVD0 inVE0 fuel' k (inVD + 1) inVE' inLD inLE (outVD + 1) outLD))
      (fun t a k =>
        let a' := iout (resolveEnvArg inVD inVE a)
        let inVE' := inVE.insert inVD ⟨t, (.var outVD, .var outVD)⟩
        .load t (idxArg outVD a')
          (ifOptShortFlat bId b0 inVD0 inVE0 fuel' k (inVD + 1) inVE' inLD inLE (outVD + 1) outLD))
      (fun {_} v a k =>
        let v' := iout (resolveEnvArg inVD inVE v)
        let a' := iout (resolveEnvArg inVD inVE a)
        .store (idxArg outVD v') (idxArg outVD a')
          (ifOptShortFlat bId b0 inVD0 inVE0 fuel' k inVD inVE inLD inLE outVD outLD))
      (fun f {_} bs args k h =>
        let args' := resolveEnvArgs inVD inVE args
        let wrapped := freshIVals bs (Tup.levels bs outVD) outVD
        .call f bs (hint := h) (idxArgs outVD (tupIOut args'))
          (ifOptShortFlat bId b0 inVD0 inVE0 fuel' k
            (inVD + bs.length) (insertTupEnv inVD inVE wrapped)
            inLD inLE (outVD + bs.length) outLD))
      (fun tbl {_} bs idx args k =>
        let idx' := iout (resolveEnvArg inVD inVE idx)
        let args' := resolveEnvArgs inVD inVE args
        let wrapped := freshIVals bs (Tup.levels bs outVD) outVD
        .callTable tbl bs (idxArg outVD idx') (idxArgs outVD (tupIOut args'))
          (ifOptShortFlat bId b0 inVD0 inVE0 fuel' k
            (inVD + bs.length) (insertTupEnv inVD inVE wrapped)
            inLD inLE (outVD + bs.length) outLD))
      (fun fn {_} bs args k =>
        let fn' := iout (resolveEnvArg inVD inVE fn)
        let args' := resolveEnvArgs inVD inVE args
        let wrapped := freshIVals bs (Tup.levels bs outVD) outVD
        .callInd (idxArg outVD fn') bs (idxArgs outVD (tupIOut args'))
          (ifOptShortFlat bId b0 inVD0 inVE0 fuel' k
            (inVD + bs.length) (insertTupEnv inVD inVE wrapped)
            inLD inLE (outVD + bs.length) outLD))
      (fun _ _ _ _ _ => .hlt)
      (fun c t e =>
        let c' := iout (resolveEnvArg inVD inVE c)
        Option.casesOn
          (tryShortJnzFlat bId b0 inVD0 inVE0 c' t e inVD inVE inLD inLE outVD outLD)
          (.jnz (idxArg outVD c')
            (ifOptShortFlat bId b0 inVD0 inVE0 fuel' t inVD inVE inLD inLE outVD outLD)
            (ifOptShortFlat bId b0 inVD0 inVE0 fuel' e inVD inVE inLD inLE outVD outLD))
          id)
      (fun {ts} j args =>
        Option.casesOn (resolveLabel inLD inLE ts j) .hlt fun jl =>
          Option.casesOn (unwrapJLabel jl) .hlt fun l =>
            .jump (idxLabel outLD l) (idxArgs outVD (tupIOut (resolveEnvArgs inVD inVE args))))
      (fun vs => .ret (idxArgs outVD (tupIOut (resolveEnvArgs inVD inVE vs))))
      (fun f {_} args => .exit f (idxArgs outVD (tupIOut (resolveEnvArgs inVD inVE args))))
      .hlt
      (fun {_} _ _ => .hlt)
termination_by structural fuel

mutual
/-- Recursive `TFlat` mirror of `LeanQbe.T.ifOptWith`. -/
@[expose] def ifOptWithFlat {rs : List Ty} (bitsOnly : Bool) (depth : Nat) :
    TFlat rs → Nat → Trie ((t : Ty) × IVal K t) →
    Nat → Trie ((ts : List Ty) × JLabel KL ts) → Nat → Nat → TFlat rs
  | .let_ (ts := ts) op k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let args' := resolveEnvArgs inVD inVE op.args
    let wrapped := freshIVals ts (Tup.levels ts outVD) outVD
    .let_ ⟨op.code, idxArgs outVD (tupIOut args')⟩
      (ifOptWithFlat bitsOnly depth k (inVD + ts.length) (insertTupEnv inVD inVE wrapped)
        inLD inLE (outVD + ts.length) outLD)
  | .roAddr sym k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let inVE' := inVE.insert inVD ⟨i64, (.var outVD, .var outVD)⟩
    .roAddr sym
      (ifOptWithFlat bitsOnly depth k (inVD + 1) inVE' inLD inLE (outVD + 1) outLD)
  | .fnAddr sym k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let inVE' := inVE.insert inVD ⟨i64, (.var outVD, .var outVD)⟩
    .fnAddr sym
      (ifOptWithFlat bitsOnly depth k (inVD + 1) inVE' inLD inLE (outVD + 1) outLD)
  | .load t a k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let a' := iout (resolveEnvArg inVD inVE a)
    let inVE' := inVE.insert inVD ⟨t, (.var outVD, .var outVD)⟩
    .load t (idxArg outVD a')
      (ifOptWithFlat bitsOnly depth k (inVD + 1) inVE' inLD inLE (outVD + 1) outLD)
  | .store v a k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let v' := iout (resolveEnvArg inVD inVE v)
    let a' := iout (resolveEnvArg inVD inVE a)
    .store (idxArg outVD v') (idxArg outVD a')
      (ifOptWithFlat bitsOnly depth k inVD inVE inLD inLE outVD outLD)
  | .call f bs (hint := h) args k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let args' := resolveEnvArgs inVD inVE args
    let wrapped := freshIVals bs (Tup.levels bs outVD) outVD
    .call f bs (hint := h) (idxArgs outVD (tupIOut args'))
      (ifOptWithFlat bitsOnly depth k (inVD + bs.length) (insertTupEnv inVD inVE wrapped)
        inLD inLE (outVD + bs.length) outLD)
  | .callTable tbl bs idx args k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let idx' := iout (resolveEnvArg inVD inVE idx)
    let args' := resolveEnvArgs inVD inVE args
    let wrapped := freshIVals bs (Tup.levels bs outVD) outVD
    .callTable tbl bs (idxArg outVD idx') (idxArgs outVD (tupIOut args'))
      (ifOptWithFlat bitsOnly depth k (inVD + bs.length) (insertTupEnv inVD inVE wrapped)
        inLD inLE (outVD + bs.length) outLD)
  | .callInd fn bs args k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let fn' := iout (resolveEnvArg inVD inVE fn)
    let args' := resolveEnvArgs inVD inVE args
    let wrapped := freshIVals bs (Tup.levels bs outVD) outVD
    .callInd (idxArg outVD fn') bs (idxArgs outVD (tupIOut args'))
      (ifOptWithFlat bitsOnly depth k (inVD + bs.length) (insertTupEnv inVD inVE wrapped)
        inLD inLE (outVD + bs.length) outLD)
  | .stackalloc size align ts body k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let wrapped := freshIVals ts (Tup.levels ts outVD) outVD
    .stackalloc size align ts
      (ifOptWithFlat bitsOnly depth body (inVD + 1)
        (inVE.insert inVD ⟨i64, (.var outVD, .var outVD)⟩)
        1 (Trie.empty.insert 0 ⟨ts, .outer 0⟩) (outVD + 1) 1)
      (ifOptWithFlat bitsOnly depth k (inVD + ts.length) (insertTupEnv inVD inVE wrapped)
        inLD inLE (outVD + ts.length) outLD)
  | .jnz c t e, inVD, inVE, inLD, inLE, outVD, outLD =>
    let c' := iout (resolveEnvArg inVD inVE c)
    let fallback (_ : Unit) :=
      .jnz (idxArg outVD c')
        (ifOptWithFlat bitsOnly depth t inVD inVE inLD inLE outVD outLD)
        (ifOptWithFlat bitsOnly depth e inVD inVE inLD inLE outVD outLD)
    if bitsOnly then
      Option.casesOn (tryJnzDiamondFlat bitsOnly c' t e inVD inVE inLD inLE outVD outLD)
        (fallback ()) id
    else fallback ()
  | .jump (ts := ts) j args, inVD, inVE, inLD, inLE, outVD, outLD =>
    Option.casesOn (resolveLabel inLD inLE ts j) .hlt fun jl =>
      Option.casesOn (unwrapJLabel jl) .hlt fun l =>
        .jump (idxLabel outLD l) (idxArgs outVD (tupIOut (resolveEnvArgs inVD inVE args)))
  | .ret vs, inVD, inVE, _, _, outVD, _ =>
    .ret (idxArgs outVD (tupIOut (resolveEnvArgs inVD inVE vs)))
  | .exit f args, inVD, inVE, _, _, outVD, _ =>
    .exit f (idxArgs outVD (tupIOut (resolveEnvArgs inVD inVE args)))
  | .hlt, _, _, _, _, _, _ => .hlt
  | .group (sig := sig) bodies k, inVD, inVE, inLD, inLE, outVD, outLD =>
    let inLD' := inLD + sig.length
    let outLD' := outLD + sig.length
    if bitsOnly then
      match sig, bodies with
      | [], bodies =>
        .group (sig := [])
          (ifOptBWithFlat true depth bodies inVD inVE inLD inLE outVD outLD)
          (ifOptWithFlat true depth k inVD inVE inLD inLE outVD outLD)
      | [ts], bodies =>
        let inLE' := inLE.insert inLD ⟨ts, .tag depth outLD⟩
        .group (sig := [ts])
          (ifOptBWithFlat true (depth + 1) bodies inVD inVE (inLD + 1) inLE' outVD (outLD + 1))
          (match ts, bodies with
           | [], .cons b0 .nil =>
             if canShortGroupFlat depth b0 inVD inVE (inLD + 1) inLE' outVD k then
               ifOptShortFlat depth b0 inVD inVE 32 k inVD inVE (inLD + 1) inLE' outVD (outLD + 1)
             else
               ifOptWithFlat true (depth + 1) k inVD inVE (inLD + 1) inLE' outVD (outLD + 1)
           | _ :: _, _ =>
             ifOptWithFlat true (depth + 1) k inVD inVE (inLD + 1) inLE' outVD (outLD + 1))
      | ts₁ :: ts₂ :: rest, bodies =>
        let sig' := ts₁ :: ts₂ :: rest
        let outJs' := Tup.levels sig' outLD
        let tagged := tagLabels depth outJs'
        let inLE' := insertTupEnv inLD inLE tagged
        let inLD'' := inLD + sig'.length
        let outLD'' := outLD + sig'.length
        .group (sig := sig')
          (ifOptBWithFlat true (depth + rest.length + 2) bodies
            inVD inVE inLD'' inLE' outVD outLD'')
          (ifOptWithFlat true (depth + rest.length + 2) k
            inVD inVE inLD'' inLE' outVD outLD'')
    else
      match sig, bodies with
      | [], bodies =>
        .group (sig := [])
          (ifOptBWithFlat false depth bodies inVD inVE inLD inLE outVD outLD)
          (ifOptWithFlat false depth k inVD inVE inLD inLE outVD outLD)
      | [ts], bodies =>
        let plan? := checkDiamondFlat false depth ts inVD inVE (inLD + 1)
          (inLE.insert inLD ⟨ts, .loc depth⟩) outVD k
        let inLE' := inLE.insert inLD ⟨ts, .outer outLD⟩
        .group (sig := [ts])
          (ifOptBWithFlat false (depth + 1) bodies inVD inVE inLD' inLE' outVD outLD')
          (Option.casesOn plan?
            (ifOptWithFlat false (depth + 1) k inVD inVE inLD' inLE' outVD outLD')
            (fun plan => hoistDiamondFlat (jTs := ts) outLD plan k inVD inVE outVD outLD'))
      | ts₁ :: ts₂ :: rest, bodies =>
        let sig' := ts₁ :: ts₂ :: rest
        let outJs' := Tup.levels sig' outLD
        let outer := outJs'.map fun _ l => JLabel.outer l
        let inLE' := insertTupEnv inLD inLE outer
        let inLD'' := inLD + sig'.length
        let outLD'' := outLD + sig'.length
        .group (sig := sig')
          (ifOptBWithFlat false (depth + rest.length + 2) bodies
            inVD inVE inLD'' inLE' outVD outLD'')
          (ifOptWithFlat false (depth + rest.length + 2) k
            inVD inVE inLD'' inLE' outVD outLD'')

/-- Block-list companion of `ifOptWithFlat`. -/
@[expose] def ifOptBWithFlat {rs : List Ty} (bitsOnly : Bool) (depth : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → Nat → Trie ((t : Ty) × IVal K t) →
    Nat → Trie ((ts : List Ty) × JLabel KL ts) → Nat → Nat → TBlocks rs sig
  | _, .nil, _, _, _, _, _, _ => .nil
  | _, .cons (ts := ts) b bs, inVD, inVE, inLD, inLE, outVD, outLD =>
    let wrapped := freshIVals ts (Tup.levels ts outVD) outVD
    .cons
      (ifOptWithFlat bitsOnly depth b (inVD + ts.length) (insertTupEnv inVD inVE wrapped)
        inLD inLE (outVD + ts.length) outLD)
      (ifOptBWithFlat bitsOnly depth bs inVD inVE inLD inLE outVD outLD)
end

/-- True iff `a : Arg K t` at de Bruijn depth `curD` refers to binder level `cid`. -/
@[expose] def flatArgIsLevel (cid curD : Nat) {t : Ty} (a : Arg K t) : Bool :=
  Arg.casesOn a
    (fun idx =>
      Arg.casesOn (levelArg curD (.var idx : Arg K t))
        (fun lvl => lvl == cid) (fun _ => false))
    (fun _ => false)

/-- True iff any argument in `args` at depth `curD` refers to binder level `cid`. -/
@[expose] def flatArgsHasLevel (cid curD : Nat) {ts : List Ty} (xs : Tup (Arg K) ts) : Bool :=
  List.casesOn (motive := fun s => Tup (Arg K) s → Bool) ts (fun _ => false)
    (fun _ _ xs => flatArgIsLevel cid curD xs.1 || flatArgsHasLevel cid curD xs.2) xs
termination_by structural ts

/-- Non-recursive `.let_` step for `shouldDeferCmpFlat`. -/
@[expose] def shouldDeferCmpFlatStep (cid : Nat) (sawClobber : Bool) (curD : Nat) {rs : List Ty}
    (rec : Bool → Nat → TFlat rs → Bool)
    {sig ts : List Ty} (code : OpCode sig ts) (args : Tup (Arg K) sig) (k : TFlat rs) : Bool :=
  let fallback (_ : Unit) : Bool :=
    if flatArgsHasLevel cid curD args then false
    else rec (sawClobber || isCmpClobberOp code) (curD + ts.length) k
  let d1 {α : Type} {a : α → List Ty} : (x : α) → Tup (Arg K) (a x) → Bool :=
    fun _ _ => fallback ()
  let d2 {α β : Type} {a : α → β → List Ty} : (x : α) → (y : β) → Tup (Arg K) (a x y) → Bool :=
    fun _ _ _ => fallback ()
  let d3 {α β γ : Type} {a : α → β → γ → List Ty} :
      (x : α) → (y : β) → (z : γ) → Tup (Arg K) (a x y z) → Bool := fun _ _ _ _ => fallback ()
  let d0 {a : List Ty} : Tup (Arg K) a → Bool := fun _ => fallback ()
  OpCode.casesOn (motive := fun s _ _ => Tup (Arg K) s → Bool) code
    d1 d1 d1 d1 d1 d1 d1 d1 d1 d2 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1
    (fun _ _ _ _ _ => fallback ())
    (fun _ xs =>
      let cond := xs.1
      let aT := xs.2.1
      let aE := xs.2.2.1
      if flatArgIsLevel cid curD cond && !flatArgIsLevel cid curD aT &&
          !flatArgIsLevel cid curD aE then
        sawClobber
      else if flatArgIsLevel cid curD cond || flatArgIsLevel cid curD aT ||
          flatArgIsLevel cid curD aE then
        false
      else
        rec true (curD + 1) k)
    (fun _ _ _ _ => fallback ())
    d2 d2 d2 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1
    d2 d2 (fun _ _ _ _ => fallback ()) d2 d1 d2 d2 d0 d0 d0
    d2 d1 d2 d3 d3 d2 d2 d1 d1 d1 d1 d1 d1 d1 d1
    (fun _ _ _ _ _ => fallback ()) d2 d2 d2 d2 d2 d2 d1 d1
    args

/-- Direct `TFlat` mirror of `IfOptImpl.shouldDeferCmp`. -/
@[expose] def shouldDeferCmpFlat (cid fuel : Nat) (sawClobber : Bool) (curD : Nat)
    {rs : List Ty} (tf : TFlat rs) : Bool :=
  Nat.casesOn fuel false fun fuel' =>
    TFlat.casesOn (motive_1 := fun _ => Bool) tf
      (fun {_} op k =>
        shouldDeferCmpFlatStep cid sawClobber curD
          (fun s c k' => shouldDeferCmpFlat cid fuel' s c k') op.code op.args k)
      (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false)
      (fun {_} _ _ _ => false) (fun _ {_} _ _ _ _ => false) (fun _ {_} _ _ _ _ => false)
      (fun _ {_} _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ => false)
      (fun {_} _ _ => false) (fun _ => false) (fun _ {_} _ => false) false (fun {_} _ _ => false)
termination_by structural fuel

/-- Direct `TFlat` mirror of `IfOptImpl.matArg`. -/
@[expose] def matArgFlat {rs : List Ty} (outVD : Nat) (mat : List (Nat × Nat))
    {t : Ty} (x : Arg (SVal K) t)
    (cont : Nat → List (Nat × Nat) → Arg K t → TFlat rs) : TFlat rs :=
  Arg.casesOn x
    (fun sv =>
      SVal.casesOn
        (motive := fun u _ => (Nat → List (Nat × Nat) → Arg K u → TFlat rs) → TFlat rs) sv
        (fun a _ cont => cont outVD mat a)
        (fun d cont =>
          Option.casesOn (lookupMat (V := K) d.id mat)
            (.let_ ⟨.cmp d.co (.bits d.n) .bool rfl,
                (idxArg outVD d.lhs, idxArg outVD d.rhs, ())⟩
              (cont (outVD + 1) ((d.id, outVD) :: mat) (.var outVD)))
            (fun lvl => cont outVD mat (.var lvl)))
        cont)
    (fun c => cont outVD mat (.imm c))

/-- Direct `TFlat` mirror of `IfOptImpl.matArgs`. -/
@[expose] def matArgsFlat {rs : List Ty} (outVD : Nat) (mat : List (Nat × Nat))
    {ts : List Ty} (xs : Tup (Arg (SVal K)) ts)
    (cont : Nat → List (Nat × Nat) → Tup (Arg K) ts → TFlat rs) : TFlat rs :=
  List.casesOn
    (motive := fun s =>
      Tup (Arg (SVal K)) s → (Nat → List (Nat × Nat) → Tup (Arg K) s → TFlat rs) → TFlat rs)
    ts
    (fun _ cont => cont outVD mat ())
    (fun _ _ xs cont =>
      matArgFlat outVD mat xs.1 fun od' mat' a' =>
      matArgsFlat od' mat' xs.2 fun od'' mat'' as' =>
      cont od'' mat'' (a', as'))
    xs cont
termination_by structural ts

mutual
/-- Recursive `TFlat` mirror of `LeanQbe.T.cmpSink`. -/
@[expose] def cmpSinkWithFlat {rs : List Ty} (tf : TFlat rs)
    (inVD : Nat) (inVE : Trie ((t : Ty) × SVal K t)) (outVD : Nat)
    (mat : List (Nat × Nat)) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun {ts} op k =>
      let defaultArm (_ : Unit) : TFlat rs :=
        let args' := resolveEnvArgs inVD inVE op.args
        matArgsFlat outVD mat args' fun od' mat' margs =>
          let wrapped := freshSVals ts (Tup.levels ts od') inVD
          .let_ ⟨op.code, idxArgs od' margs⟩
            (cmpSinkWithFlat k (inVD + ts.length) (insertTupEnv inVD inVE wrapped)
              (od' + ts.length) mat')
      let d1 {α : Type} {a : α → List Ty} : (x : α) → Tup (Arg K) (a x) → TFlat rs :=
        fun _ _ => defaultArm ()
      let d2 {α β : Type} {a : α → β → List Ty} :
          (x : α) → (y : β) → Tup (Arg K) (a x y) → TFlat rs := fun _ _ _ => defaultArm ()
      let d3 {α β γ : Type} {a : α → β → γ → List Ty} :
          (x : α) → (y : β) → (z : γ) → Tup (Arg K) (a x y z) → TFlat rs :=
        fun _ _ _ _ => defaultArm ()
      let d0 {a : List Ty} : Tup (Arg K) a → TFlat rs := fun _ => defaultArm ()
      let ⟨code, args⟩ := op
      OpCode.casesOn (motive := fun s _ _ => Tup (Arg K) s → TFlat rs) code
        d1 d1 d1 d1 d1 d1 d1 d1 d1 d2 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1
        (fun co t m _ xs =>
          Ty.casesOn (motive := fun u => Tup (Arg K) [u, u] → TFlat rs) t
            (fun _ => defaultArm ())
            (fun n xs =>
              Ty.casesOn m
                (let a' := soutBits (resolveEnvArg inVD inVE xs.1)
                 let b' := soutBits (resolveEnvArg inVD inVE xs.2.1)
                 if shouldDeferCmpFlat inVD 16 false (inVD + 1) k then
                   let d : DeferCmp K := ⟨inVD, n, co, a', b'⟩
                   cmpSinkWithFlat k (inVD + 1) (inVE.insert inVD ⟨.bool, .defer d⟩) outVD mat
                 else
                   let inVE' := inVE.insert inVD ⟨.bool, .val (.var outVD) inVD⟩
                   .let_ ⟨.cmp co (.bits n) .bool rfl, (idxArg outVD a', idxArg outVD b', ())⟩
                     (cmpSinkWithFlat k (inVD + 1) inVE' (outVD + 1) mat))
                (fun _ => defaultArm ()) (fun _ => defaultArm ()) (fun _ _ => defaultArm ()))
            (fun _ _ => defaultArm ()) (fun _ _ _ => defaultArm ()) xs)
        d1 (fun _ _ _ _ => defaultArm ())
        d2 d2 d2 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1
        d2 d2 (fun _ _ _ _ => defaultArm ()) d2 d1 d2 d2 d0 d0 d0
        d2 d1 d2 d3 d3 d2 d2 d1 d1 d1 d1 d1 d1 d1 d1
        (fun _ _ _ _ _ => defaultArm ()) d2 d2 d2 d2 d2 d2 d1 d1
        args)
    (fun sym k =>
      let inVE' := inVE.insert inVD ⟨i64, .val (.var outVD) inVD⟩
      .roAddr sym (cmpSinkWithFlat k (inVD + 1) inVE' (outVD + 1) mat))
    (fun sym k =>
      let inVE' := inVE.insert inVD ⟨i64, .val (.var outVD) inVD⟩
      .fnAddr sym (cmpSinkWithFlat k (inVD + 1) inVE' (outVD + 1) mat))
    (fun t a k =>
      matArgFlat outVD mat (resolveEnvArg inVD inVE a) fun od' mat' a' =>
        let inVE' := inVE.insert inVD ⟨t, .val (.var od') inVD⟩
        .load t (idxArg od' a') (cmpSinkWithFlat k (inVD + 1) inVE' (od' + 1) mat'))
    (fun {_} v a k =>
      matArgFlat outVD mat (resolveEnvArg inVD inVE v) fun od₁ mat₁ v' =>
      matArgFlat od₁ mat₁ (resolveEnvArg inVD inVE a) fun od₂ mat₂ a' =>
        .store (idxArg od₂ v') (idxArg od₂ a') (cmpSinkWithFlat k inVD inVE od₂ mat₂))
    (fun f {_} bs args k h =>
      matArgsFlat outVD mat (resolveEnvArgs inVD inVE args) fun od' mat' args' =>
        let wrapped := freshSVals bs (Tup.levels bs od') inVD
        .call f bs (hint := h) (idxArgs od' args')
          (cmpSinkWithFlat k (inVD + bs.length) (insertTupEnv inVD inVE wrapped)
            (od' + bs.length) mat'))
    (fun tbl {_} bs idx args k =>
      matArgFlat outVD mat (resolveEnvArg inVD inVE idx) fun od₁ mat₁ idx' =>
      matArgsFlat od₁ mat₁ (resolveEnvArgs inVD inVE args) fun od' mat' args' =>
        let wrapped := freshSVals bs (Tup.levels bs od') inVD
        .callTable tbl bs (idxArg od' idx') (idxArgs od' args')
          (cmpSinkWithFlat k (inVD + bs.length) (insertTupEnv inVD inVE wrapped)
            (od' + bs.length) mat'))
    (fun fn {_} bs args k =>
      matArgFlat outVD mat (resolveEnvArg inVD inVE fn) fun od₁ mat₁ fn' =>
      matArgsFlat od₁ mat₁ (resolveEnvArgs inVD inVE args) fun od' mat' args' =>
        let wrapped := freshSVals bs (Tup.levels bs od') inVD
        .callInd (idxArg od' fn') bs (idxArgs od' args')
          (cmpSinkWithFlat k (inVD + bs.length) (insertTupEnv inVD inVE wrapped)
            (od' + bs.length) mat'))
    (fun size align ts body k =>
      let wrapped := freshSVals ts (Tup.levels ts outVD) inVD
      .stackalloc size align ts
        (cmpSinkWithFlat body (inVD + 1) (inVE.insert inVD ⟨i64, .val (.var outVD) inVD⟩)
          (outVD + 1) mat)
        (cmpSinkWithFlat k (inVD + ts.length) (insertTupEnv inVD inVE wrapped)
          (outVD + ts.length) mat))
    (fun c t e =>
      matArgFlat outVD mat (resolveEnvArg inVD inVE c) fun od' mat' c' =>
        .jnz (idxArg od' c')
          (cmpSinkWithFlat t inVD inVE od' mat')
          (cmpSinkWithFlat e inVD inVE od' mat'))
    (fun {_} j args =>
      matArgsFlat outVD mat (resolveEnvArgs inVD inVE args) fun od' _ args' =>
        .jump j (idxArgs od' args'))
    (fun vs =>
      matArgsFlat outVD mat (resolveEnvArgs inVD inVE vs) fun od' _ vs' =>
        .ret (idxArgs od' vs'))
    (fun f {_} args =>
      matArgsFlat outVD mat (resolveEnvArgs inVD inVE args) fun od' _ args' =>
        .exit f (idxArgs od' args'))
    .hlt
    (fun {_} bodies k =>
      .group (cmpSinkBWithFlat bodies inVD inVE outVD mat)
        (cmpSinkWithFlat k inVD inVE outVD mat))
termination_by structural tf

/-- Block-list companion of `cmpSinkWithFlat`. -/
@[expose] def cmpSinkBWithFlat {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig)
    (inVD : Nat) (inVE : Trie ((t : Ty) × SVal K t)) (outVD : Nat)
    (mat : List (Nat × Nat)) : TBlocks rs sig :=
  TBlocks.casesOn (motive_2 := fun s _ => TBlocks rs s) tb .nil
    (fun {ts} {_} b bs =>
      let wrapped := freshSVals ts (Tup.levels ts outVD) inVD
      .cons
        (cmpSinkWithFlat b (inVD + ts.length) (insertTupEnv inVD inVE wrapped)
          (outVD + ts.length) mat)
        (cmpSinkBWithFlat bs inVD inVE outVD mat))
termination_by structural tb
end

/-- Direct `TFlat` pure `.bits` compare sinking matching
`reifyFunc (Func.cmpSink (denoteFunc tf))`. -/
@[expose] def cmpSinkFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  cmpSinkWithFlat tf as.length (initEnv (fun x next => .val (.var x) next) as) as.length []

/-- Direct `TFlat` core if-conversion matching
`reifyFunc (Func.ifOptCore bitsOnly (denoteFunc tf))`. -/
@[expose]
def ifOptCoreFlat (bitsOnly : Bool) (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  ifOptWithFlat bitsOnly 0 tf as.length (initEnv (fun x next => (.var x, .var next)) as)
    0 .empty as.length 0

/-- Direct `TFlat` diamond `jnz` → `select` if-conversion matching
`if bitsOnly then reifyFunc (Func.ifOptBits (denoteFunc tf))`
`else reifyFunc (Func.ifOpt (denoteFunc tf))`. -/
@[expose]
def ifOptFlat (bitsOnly : Bool) (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  if bitsOnly then
    let tf1 := ifOptCoreFlat true as tf
    let tf2 := ifOptCoreFlat true as tf1
    let tf3 := ifOptCoreFlat true as tf2
    cmpSinkFlat as tf3
  else ifOptCoreFlat false as tf

/-- `TFlatFn` wrapper for `ifOptFlat`. -/
@[expose] def ifOptFlatFn (bitsOnly : Bool) (f : TFlatFn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, ifOptFlat bitsOnly f.as f.body⟩

end IfOptFlat

end OptFlatCfg
end LeanQbe.T
