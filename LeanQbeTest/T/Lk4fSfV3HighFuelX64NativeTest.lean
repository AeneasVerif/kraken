/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean.Util.Path
import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.PrintC
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.BVProgInitBridge
import LeanQbe.T.Examples.Kissat.Spec.Core
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
import LeanQbe.Claims.Core.Bitblast
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
import LeanQbeTest.T.Lk4fSfV3HighFuelX64Img
meta import Lean
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Native.RealizeRo
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
meta import LeanQbe.T.Examples.Bitblast.Proofs.BVProgInitBridge
meta import LeanQbe.T.Examples.Kissat.Spec.Core
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
meta import LeanQbe.Claims.Core.Bitblast
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64Emit
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64Img
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Native x86-64 CPU Execution & Benchmark of Certified `1,534`-Fn V3-HighFuel 6-Solver Image
(`Lk4fSfV3HighFuelX64NativeTest`)

Strictly X64-isolated (`checkEnvNoArm`), `0` `public import`s, `<= std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`: takes the **EXACT** `Amd64.Native.byteSemRoRel8M`-certified
`1,534`-fn `KernelV3HighFuel` + 6-solver `RoCodeImage` (`lkSfV3HighFuelMultiBinX64CodeComp`),
maps its machine-code bytes directly into `W^X` executable x86-64 memory (`mmap` RW -> apply
`12` `.data.rel.ro` relocations -> `mprotect` RX on `[0, codeSize)` and RO on `[codeSize, len)`),
spawns a `32 MiB`-stack `pthread` with a `256 MiB` arena slab, and executes NATIVELY on the
x86-64 CPU with hard-fail assertions (`rc = 0, leaked = 0`) on:
1. **`Bitblast.unsat_of_verifyBVExprWith`** (`8,215` decls, `1,401,217` exprs, `15.05 MB`) at
   `(rec_depth = 165, fuel = 1,481,047)` vs `PrintC -O2`'s `178.5 s` (`MR 153`);
2. **`Bitblast.parse_wordsToBytesLE`** (`1,514` decls, `1.15 MB`) at `(rec_depth = 128,
   fuel = 262,144)` vs `PrintC -O2`;
3. **`String.Internal.append`** (`254`d real safe opaque), **`Lean.Syntax`** (`257`d real
   `Array`-nested), **`LeanQbe.T.RKind`** (`13`d real `List`-nested), and
   **`packWordsLE_add_shiftLeft_eq_encodeBytes`** (`1,448`d);
4. **`bs_kissat`** (`rc = 0, hits = 1, leaked = 0`) + **`9` `bv_decide_qbe` UNSAT circuits** +
   **`9`-circuit bundle** (`rc = 0, hits = 9, leaked = 0`) + **`2` SAT rejections** (`rc = 3`);
5. **ALL `11/11` adversarial safe-opaque / nested-inductive / `.mdata` exploits** (`hits = 0,
   leaked = 0`, exact expected error codes).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3HighFuelX64NativeTest

open Lean
open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Native.NatBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
open LeanQbeTest.T.Lk4fSfV3HighFuelX64Emit
open LeanQbeTest.T.Lk4fSfV3HighFuelX64Img

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV3HighFuelX64NativeTest"

private theorem v3hf_nat_eq_refl_succ :
    ∀ n : Nat, Eq (Nat.succ n) (Nat.succ n) := fun n => Eq.refl (Nat.succ n)

meta section

/-! ## 1. Shared-Cache `Lean.Environment → LKSF v2` Exporter & 11 Adversarial Payloads -/

private def lkSfV1Magic : Nat := 0x46534B4C
private def lkSfV2Magic : Nat := 0x32534B4C

private def pushU8 (bs : ByteArray) (v : Nat) : ByteArray := bs.push (UInt8.ofNat (v &&& 0xFF))

private def pushU32LE (bs : ByteArray) (v : Nat) : ByteArray :=
  pushU8 (pushU8 (pushU8 (pushU8 bs v) (v >>> 8)) (v >>> 16)) (v >>> 24)

private def pushU64LE (bs : ByteArray) (v : Nat) : ByteArray :=
  pushU32LE (pushU32LE bs (v &&& 0xFFFFFFFF)) (v >>> 32)

private def pushStrBytes (bs : ByteArray) (s : String) : ByteArray :=
  let utf := s.toUTF8
  (pushU32LE bs utf.size) ++ utf

private def pushIdxList (bs : ByteArray) (xs : List Nat) : ByteArray :=
  xs.foldl pushU32LE (pushU32LE bs xs.length)

private def natToLimbs64 (n : Nat) : List Nat :=
  let rec go (k : Nat) (acc : List Nat) : List Nat :=
    if h : k = 0 then acc.reverse
    else go (k / 0x10000000000000000) ((k % 0x10000000000000000) :: acc)
  termination_by k
  decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
  if n == 0 then [] else go n []

private def encodeBinderInfo : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

private def encodeIndFlags (iv : InductiveVal) : Nat :=
  (if iv.isImpredicative then 1 else 0) ||| (if iv.isK then 2 else 0) |||
  (if iv.hasProjections then 4 else 0) ||| (if iv.hasEta then 8 else 0) |||
  (if iv.hasLargeElim then 16 else 0)

private inductive EncExprKey where
  | bvar (i : Nat) | sort (u : Nat) | const (nm : Nat) (ls : List Nat)
  | app (f a : Nat) | lam (nm ty bd bi : Nat) | forallE (nm ty bd bi : Nat)
  | letE (nm ty val bd nd : Nat) | nat64 (v : Nat) | natBig (v : Nat)
  | strLit (s : String) | proj (nm fidx s : Nat) | mdata (e : Nat)
  deriving BEq, Hashable

private structure LksfEncSt where
  nameMap : Std.HashMap Name Nat := {}
  names : Array ByteArray := #[]
  levelMap : Std.HashMap Level Nat := {}
  levels : Array ByteArray := #[]
  exprMap : Std.HashMap EncExprKey Nat := {}
  exprMemo : Std.HashMap ExprStructEq Nat := {}
  exprs : Array ByteArray := #[]

private abbrev LksfEncM := StateT LksfEncSt (Except String)

private partial def internName (n : Name) : LksfEncM Nat := do
  if let some idx := (← get).nameMap[n]? then return idx
  let bs ← match n with
    | .anonymous => pure (pushU8 ByteArray.empty 0)
    | .str p s =>
      let pi ← internName p
      pure (pushStrBytes (pushU32LE (pushU8 ByteArray.empty 1) pi) s)
    | .num p k =>
      let pi ← internName p
      pure (pushU64LE (pushU32LE (pushU8 ByteArray.empty 2) pi) k)
  let st ← get
  let idx := st.names.size
  set { st with nameMap := st.nameMap.insert n idx, names := st.names.push bs }
  return idx

private partial def internLevel (l : Level) : LksfEncM Nat := do
  if let some idx := (← get).levelMap[l]? then return idx
  let bs ← match l with
    | .zero => pure (pushU8 ByteArray.empty 0)
    | .succ p =>
      let pi ← internLevel p
      pure (pushU32LE (pushU8 ByteArray.empty 1) pi)
    | .max a b =>
      let ai ← internLevel a; let bi ← internLevel b
      pure (pushU32LE (pushU32LE (pushU8 ByteArray.empty 2) ai) bi)
    | .imax a b =>
      let ai ← internLevel a; let bi ← internLevel b
      pure (pushU32LE (pushU32LE (pushU8 ByteArray.empty 3) ai) bi)
    | .param nm =>
      let ni ← internName nm
      pure (pushU32LE (pushU8 ByteArray.empty 4) ni)
    | .mvar _ => throw "LKSF encoder encountered Level.mvar"
  let st ← get
  let idx := st.levels.size
  set { st with levelMap := st.levelMap.insert l idx, levels := st.levels.push bs }
  return idx

private def internExprKey (k : EncExprKey) (bytes : ByteArray) : LksfEncM Nat := do
  if let some idx := (← get).exprMap[k]? then return idx
  let st ← get
  let idx := st.exprs.size
  set { st with exprMap := st.exprMap.insert k idx, exprs := st.exprs.push bytes }
  return idx

private partial def internExpr (stripMData : Bool) (e : Expr) : LksfEncM Nat := do
  let se : ExprStructEq := ⟨e⟩
  if let some idx := (← get).exprMemo[se]? then return idx
  let idx ← match e with
    | .bvar i => internExprKey (.bvar i) (pushU64LE (pushU8 ByteArray.empty 0) i)
    | .sort u =>
      let ui ← internLevel u
      internExprKey (.sort ui) (pushU32LE (pushU8 ByteArray.empty 3) ui)
    | .const nm ls =>
      let ni ← internName nm; let lis ← ls.mapM internLevel
      internExprKey (.const ni lis) (pushIdxList (pushU32LE (pushU8 ByteArray.empty 4) ni) lis)
    | .app f a =>
      let fi ← internExpr stripMData f; let ai ← internExpr stripMData a
      internExprKey (.app fi ai) (pushU32LE (pushU32LE (pushU8 ByteArray.empty 5) fi) ai)
    | .lam nm ty bd bi =>
      let ni ← internName nm; let ti ← internExpr stripMData ty
      let bdi ← internExpr stripMData bd; let biN := encodeBinderInfo bi
      let bs := pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU8 ByteArray.empty 6) ni) ti) bdi) biN
      internExprKey (.lam ni ti bdi biN) bs
    | .forallE nm ty bd bi =>
      let ni ← internName nm; let ti ← internExpr stripMData ty
      let bdi ← internExpr stripMData bd; let biN := encodeBinderInfo bi
      let bs := pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU8 ByteArray.empty 7) ni) ti) bdi) biN
      internExprKey (.forallE ni ti bdi biN) bs
    | .letE nm ty val bd nd =>
      let ni ← internName nm; let ti ← internExpr stripMData ty
      let vi ← internExpr stripMData val; let bdi ← internExpr stripMData bd
      let ndN := if nd then 1 else 0
      let bs := pushU8
        (pushU32LE (pushU32LE (pushU32LE (pushU32LE (pushU8 ByteArray.empty 8) ni) ti) vi) bdi) ndN
      internExprKey (.letE ni ti vi bdi ndN) bs
    | .lit (.natVal v) =>
      if v < 2 ^ 64 then
        internExprKey (.nat64 v) (pushU64LE (pushU8 ByteArray.empty 9) v)
      else
        let ls := natToLimbs64 v
        internExprKey (.natBig v)
          (ls.foldl pushU64LE (pushU32LE (pushU8 ByteArray.empty 12) ls.length))
    | .lit (.strVal s) => internExprKey (.strLit s) (pushStrBytes (pushU8 ByteArray.empty 10) s)
    | .proj nm fidx s =>
      let ni ← internName nm; let si ← internExpr stripMData s
      internExprKey (.proj ni fidx si)
        (pushU32LE (pushU64LE (pushU32LE (pushU8 ByteArray.empty 11) ni) fidx) si)
    | .mdata _ inner =>
      if stripMData then internExpr stripMData inner
      else
        let ei ← internExpr stripMData inner
        internExprKey (.mdata ei) (pushU32LE (pushU8 ByteArray.empty 13) ei)
    | .fvar _ => throw "LKSF encoder encountered Expr.fvar"
    | .mvar _ => throw "LKSF encoder encountered Expr.mvar"
  modify fun st => { st with exprMemo := st.exprMemo.insert se idx }
  return idx

private inductive DeclUnit where
  | axU (name : Name) (lparams : List Name) (type : Expr) (isUnsafe : Bool)
  | defnU (v : DefinitionVal) | thmU (v : TheoremVal) | opaqueU (v : OpaqueVal)
  | quotU | mutualDefU (vs : List DefinitionVal)
  | inductU (lparams : List Name) (numParams : Nat) (isUnsafe : Bool)
      (types : List (InductiveVal × List ConstructorVal))

private def collectExprsDeps (es : List Expr) : Array Name := Id.run do
  let mut seen : Std.HashSet ExprStructEq := {}
  let mut consts : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  let mut work : Array Expr := es.toArray
  while h : work.size > 0 do
    let e := work[work.size - 1]
    work := work.pop
    let se : ExprStructEq := ⟨e⟩
    if seen.contains se then continue
    seen := seen.insert se
    match e with
    | .const nm _ =>
      if !consts.contains nm then consts := consts.insert nm; out := out.push nm
    | .app f a => work := work.push a; work := work.push f
    | .lam _ ty bd _ | .forallE _ ty bd _ => work := work.push bd; work := work.push ty
    | .letE _ ty val bd _ => work := work.push bd; work := work.push val; work := work.push ty
    | .proj nm _ s =>
      if !consts.contains nm then consts := consts.insert nm; out := out.push nm
      work := work.push s
    | .mdata _ inner => work := work.push inner
    | .lit (.natVal _) =>
      if !consts.contains ``Nat then consts := consts.insert ``Nat; out := out.push ``Nat
    | .lit (.strVal _) =>
      if !consts.contains ``String then consts := consts.insert ``String; out := out.push ``String
    | _ => pure ()
  return out

private partial def canonicalUnitKey (env : Environment) (nm : Name) :
    Except String (Name × DeclUnit) := do
  let some ci := env.find? nm | throw s!"Missing constant in Environment: {nm}"
  match ci with
  | .defnInfo v =>
    if v.all.length > 1 && v.safety != .safe then
      let vs ← v.all.mapM fun n => do
        let some (.defnInfo dv) := env.find? n | throw s!"Missing mutual def {n}"
        pure dv
      return (v.all.headD v.name, .mutualDefU vs)
    else return (v.name, .defnU v)
  | .thmInfo v => return (v.name, .thmU v)
  | .opaqueInfo v => return (v.name, .opaqueU v)
  | .quotInfo _ => return (`Quot, .quotU)
  | .ctorInfo v => canonicalUnitKey env v.induct
  | .recInfo v =>
    let some rep := v.all.head? | throw s!"Empty recInfo.all for {nm}"
    canonicalUnitKey env rep
  | .inductInfo iv =>
    let ts ← iv.all.mapM fun indNm => do
      let some (.inductInfo iv') := env.find? indNm | throw s!"Missing ind {indNm}"
      let cs ← iv'.ctors.mapM fun cNm => do
        let some (.ctorInfo cv) := env.find? cNm | throw s!"Missing ctor {cNm}"
        pure cv
      pure (iv', cs)
    return (iv.all.headD iv.name, .inductU iv.levelParams iv.numParams iv.isUnsafe ts)
  | other => return (other.name, .axU other.name other.levelParams other.type other.isUnsafe)

private def unitDeps (u : DeclUnit) : Array Name :=
  match u with
  | .axU _ _ ty _ => collectExprsDeps [ty]
  | .defnU v => collectExprsDeps [v.type, v.value]
  | .thmU v => collectExprsDeps [v.type, v.value]
  | .opaqueU v => collectExprsDeps [v.type, v.value]
  | .quotU => #[``Eq]
  | .mutualDefU vs =>
    let selfSet : Std.HashSet Name := vs.foldl (fun s v => s.insert v.name) {}
    let es := vs.foldl (fun a v => v.type :: v.value :: a) []
    (collectExprsDeps es).filter (!selfSet.contains ·)
  | .inductU _ _ _ ts =>
    let selfSet : Std.HashSet Name := ts.foldl (fun s (iv, cs) =>
      cs.foldl (fun s c => s.insert c.name) (s.insert iv.name)) {}
    let es := ts.foldl (fun a (iv, cs) => cs.foldl (fun a c => c.type :: a) (iv.type :: a)) []
    (collectExprsDeps es).filter (!selfSet.contains ·)

private abbrev DepsCache := Std.HashMap Name (Name × DeclUnit × Array Name)

private structure ClosureSt where
  color : Std.HashMap Name UInt8 := {}
  order : Array DeclUnit := #[]
  cache : DepsCache := {}

private partial def walkClosure (env : Environment) (nm : Name) :
    StateT ClosureSt (Except String) Unit := do
  if (← get).color.contains nm then return ()
  let (key, unit, deps) ←
    match (← get).cache[nm]? with
    | some entry => pure entry
    | none =>
      let (k, u) ← liftM (canonicalUnitKey env nm)
      let ds :=
        match (← get).cache[k]? with
        | some (_, _, ds0) => ds0
        | none => unitDeps u
      let entry := (k, u, ds)
      modify fun st => { st with cache := (st.cache.insert nm entry).insert k entry }
      pure entry
  if (← get).color.contains key then return ()
  modify fun st => { st with color := st.color.insert key 1 }
  for dep in deps do walkClosure env dep
  modify fun st => { st with color := st.color.insert key 2, order := st.order.push unit }

private def collectClosureCached (env : Environment) (cache : DepsCache) (targets : List Name) :
    Except String (Array DeclUnit × DepsCache) := do
  let (_, st) ← (targets.forM (walkClosure env)).run { cache }
  return (st.order, st.cache)

private def collectClosure (env : Environment) (targets : List Name) :
    Except String (Array DeclUnit) :=
  (collectClosureCached env {} targets).map Prod.fst

private def encodeCVal (name : Name) (lparams : List Name) (type : Expr) (stripMData : Bool) :
    LksfEncM ByteArray := do
  let ni ← internName name; let lpis ← lparams.mapM internName
  let ti ← internExpr stripMData type
  return pushU32LE (pushIdxList (pushU32LE ByteArray.empty ni) lpis) ti

private def encodeHints : ReducibilityHints → Nat × Nat
  | .opaque => (0, 0) | .abbrev => (1, 0) | .regular h => (2, h.toNat)

private def encodeSafety : DefinitionSafety → Nat
  | .unsafe => 0 | .safe => 1 | .partial => 2

private def encodeDeclUnit (v2 : Bool) (stripMData : Bool) (u : DeclUnit) :
    LksfEncM ByteArray := do
  match u with
  | .axU nm lps ty iu =>
    let cv ← encodeCVal nm lps ty stripMData
    return pushU8 ((pushU8 ByteArray.empty 0) ++ cv) (if iu then 1 else 0)
  | .defnU v =>
    let cv ← encodeCVal v.name v.levelParams v.type stripMData
    let vi ← internExpr stripMData v.value
    let (hk, hh) := encodeHints v.hints
    let bs := pushU32LE ((pushU8 ByteArray.empty 1) ++ cv) vi
    return pushU8 (pushU32LE (pushU8 bs hk) hh) (encodeSafety v.safety)
  | .thmU v =>
    let cv ← encodeCVal v.name v.levelParams v.type stripMData
    let vi ← internExpr stripMData v.value
    return pushU32LE ((pushU8 ByteArray.empty 2) ++ cv) vi
  | .opaqueU v =>
    let cv ← encodeCVal v.name v.levelParams v.type stripMData
    let vi ← internExpr stripMData v.value
    return pushU8 (pushU32LE ((pushU8 ByteArray.empty 3) ++ cv) vi) (if v.isUnsafe then 1 else 0)
  | .quotU => return pushU8 ByteArray.empty 4
  | .mutualDefU vs =>
    let mut bs := pushU32LE (pushU8 ByteArray.empty 5) vs.length
    for v in vs do
      let cv ← encodeCVal v.name v.levelParams v.type stripMData
      let vi ← internExpr stripMData v.value
      let (hk, hh) := encodeHints v.hints
      bs := pushU8 (pushU32LE (pushU8 (pushU32LE (bs ++ cv) vi) hk) hh) (encodeSafety v.safety)
    return bs
  | .inductU lparams numParams isUnsafe ts =>
    let lpis ← lparams.mapM internName
    let mut bs := pushU32LE
      (pushU8 (pushU64LE (pushIdxList (pushU8 ByteArray.empty 6) lpis) numParams)
        (if isUnsafe then 1 else 0))
      ts.length
    for (iv, cs) in ts do
      let ni ← internName iv.name; let ti ← internExpr stripMData iv.type
      bs := pushU32LE (pushU32LE bs ni) ti
      if v2 then bs := pushU8 bs (encodeIndFlags iv)
      bs := pushU32LE bs cs.length
      for c in cs do
        let cni ← internName c.name; let cti ← internExpr stripMData c.type
        bs := pushU32LE (pushU32LE bs cni) cti
    return bs

private def encodeUnitsToLksf (units : Array DeclUnit) (v2 : Bool := true)
    (stripMData : Bool := true) : Except String (ByteArray × LksfEncSt) := do
  let (declBytes, st) ← (units.mapM (encodeDeclUnit v2 stripMData)).run {}
  let mut out := ByteArray.emptyWithCapacity 65536
  out := pushU32LE out (if v2 then lkSfV2Magic else lkSfV1Magic)
  out := pushU32LE out st.names.size
  out := pushU32LE out st.levels.size
  out := pushU32LE out st.exprs.size
  out := pushU32LE out declBytes.size
  for nb in st.names do out := out ++ nb
  for lb in st.levels do out := out ++ lb
  for eb in st.exprs do out := out ++ eb
  for db in declBytes do out := out ++ db
  return (out, st)

private def loadPrivateEnv (mods : Array Name) : IO Environment := do
  let sp ← searchPathRef.get
  if sp.isEmpty then initSearchPath (← findSysroot)
  let imps := mods.map fun m =>
    { module := m, importAll := true, isExported := true, isMeta := false }
  return (← importModules imps {} (level := .private)).setExporting false

private def mkOpaqueDecl (nm : Name) (ty val : Expr) (isUnsafe : Bool) : DeclUnit :=
  .opaqueU { name := nm, levelParams := [], type := ty, value := val
           , isUnsafe := isUnsafe, all := [nm] }

private def mkTestInduct (nm : Name) (lps : List Name) (np : Nat) (ty : Expr)
    (ctors : List (Name × Expr)) (isRec := false) (isNested := false)
    (isK := false) (hasLargeElim := true) : DeclUnit :=
  let iv : InductiveVal :=
    { name := nm, levelParams := lps, type := ty, numParams := np, numIndices := 0
    , all := [nm], ctors := ctors.map Prod.fst, numNested := if isNested then 1 else 0
    , isRec := isRec, isUnsafe := false
    , isImpredicative := false, isK := isK, hasProjections := false
    , hasEta := false, hasLargeElim := hasLargeElim }
  let cvs : List ConstructorVal := ctors.mapIdx fun idx (cnm, cty) =>
    { name := cnm, levelParams := lps, type := cty, induct := nm, cidx := idx
    , numParams := np, numFields := 0, isUnsafe := false }
  .inductU lps np false [(iv, cvs)]

private def buildAdversarialPayloads (env privEnv : Environment) :
    IO (List (String × ByteArray × Nat)) := do
  let pTrue := Expr.const `True []
  let pTrueIntro := Expr.const `True.intro []
  let pFalse := Expr.const `False []
  let uTrue ← IO.ofExcept (collectClosure privEnv [``True])
  let uTrueFalse ← IO.ofExcept (collectClosure privEnv [``True, ``False])
  let uNatEq ← IO.ofExcept (collectClosure privEnv [``Nat, ``Eq])
  let uFalse ← IO.ofExcept (collectClosure privEnv [``False])
  let (bsUnsafeOpq, _) ← IO.ofExcept (encodeUnitsToLksf
    (uTrue.push (mkOpaqueDecl `badUnsafeOpq pTrue pTrueIntro true)))
  let (bsIllTypedOpq, _) ← IO.ofExcept (encodeUnitsToLksf
    (uTrueFalse.push (mkOpaqueDecl `badIllTypedOpq pFalse pTrueIntro false)))
  let (bsQuotOpq, _) ← IO.ofExcept (encodeUnitsToLksf
    (uTrue.push (mkOpaqueDecl `Quot.mk pTrue pTrueIntro false)))
  let (bsEqOpq, _) ← IO.ofExcept (encodeUnitsToLksf
    (uTrue.push (mkOpaqueDecl `Eq pTrue pTrueIntro false)))
  let (bsIffOpq, _) ← IO.ofExcept (encodeUnitsToLksf
    (uTrue.push (mkOpaqueDecl `Iff pTrue pTrueIntro false)))
  let (bsNeOpq, _) ← IO.ofExcept (encodeUnitsToLksf
    (uTrue.push (mkOpaqueDecl `Nonempty pTrue pTrueIntro false)))
  let (bsFalseOpq, _) ← IO.ofExcept (encodeUnitsToLksf
    (uTrue.push (mkOpaqueDecl `False pTrue pTrueIntro false)))
  let myZeroOpq := mkOpaqueDecl `myZero (.const `Nat []) (.const `Nat.zero []) false
  let badUnfoldThm : DeclUnit := .thmU
    { name := `badUnfold, levelParams := []
    , type := .app (.app (.app (.const `Eq [.succ .zero]) (.const `Nat []))
        (.const `myZero [])) (.const `Nat.zero [])
    , value := .app (.app (.const `Eq.refl [.succ .zero]) (.const `Nat [])) (.const `Nat.zero [])
    , all := [`badUnfold] }
  let (bsBadUnfold, _) ← IO.ofExcept (encodeUnitsToLksf ((uNatEq.push myZeroOpq).push badUnfoldThm))
  let dBadNeg := mkTestInduct `BadNeg [] 0 (.sort (.succ .zero))
    [(`BadNeg.mk, .forallE `f (.forallE `x (.const `BadNeg []) pFalse .default)
      (.const `BadNeg []) .default)] true false
  let (bsBadNeg, _) ← IO.ofExcept (encodeUnitsToLksf (uFalse.push dBadNeg))
  let dFakeList := mkTestInduct `List [`u] 1
    (.forallE `α (.sort (.succ (.param `u))) (.sort (.succ (.param `u))) .default)
    [(`List.nil, .forallE `α (.sort (.succ (.param `u)))
      (.app (.const `List [.param `u]) (.bvar 0)) .default)] false false
  let dSpoofBoom := mkTestInduct `Boom [] 0 (.sort (.succ .zero))
    [(`Boom.mk, .forallE `xs (.app (.const `List [.zero]) (.const `Boom []))
      (.const `Boom []) .default)] true true
  let (bsSpoofList, _) ← IO.ofExcept (encodeUnitsToLksf #[dFakeList, dSpoofBoom])
  let v1Units ← IO.ofExcept (collectClosure env [``v3hf_nat_eq_refl_succ])
  let mUnits := v1Units.map fun u =>
    match u with | .thmU tv => .thmU { tv with value := .mdata {} tv.value } | o => o
  let (bsMdRaw, _) ← IO.ofExcept (encodeUnitsToLksf mUnits true false)
  return
    [ ("unsafe_opaque_rejected", bsUnsafeOpq, 13)
    , ("ill_typed_opaque_rejected", bsIllTypedOpq, 3)
    , ("quot_shadow_opaque_rejected", bsQuotOpq, 13)
    , ("eq_shadow_opaque_rejected", bsEqOpq, 13)
    , ("iff_shadow_opaque_rejected", bsIffOpq, 13)
    , ("nonempty_shadow_opaque_rejected", bsNeOpq, 13)
    , ("false_shadow_opaque_rejected", bsFalseOpq, 13)
    , ("opaque_non_unfolding_rejected", bsBadUnfold, 3)
    , ("neg_self_induct_rejected", bsBadNeg, 13)
    , ("spoofed_list_nested_rejected", bsSpoofList, 13)
    , ("raw_mdata_rejected", bsMdRaw, 13) ]

/-! ## 2. Real Multi-Gate BitVec Circuits (`bv_decide_qbe`) & Universal 5-Arg `nb5` Encoder -/

private def w0 : BVExpr 1 := .const 0#1
private def wAnd (x y : BVExpr 1) : BVExpr 1 := .bin x .and y
private def wOr (x y : BVExpr 1) : BVExpr 1 := .bin x .or y
private def wXor (x y : BVExpr 1) : BVExpr 1 := .bin x .xor y

private def extractBits {w : Nat} (e : BVExpr w) : Array (BVExpr 1) :=
  Array.ofFn fun (i : Fin w) => .extract i.val 1 e

private def joinBitsAux (bits : Array (BVExpr 1)) (lo len : Nat) : BVExpr len :=
  match len with
  | 0 => .const 0#0
  | 1 => bits.getD lo w0
  | n + 2 =>
    let half := (n + 2) / 2
    .append (joinBitsAux bits (lo + half) (n + 2 - half))
      (joinBitsAux bits lo half) (by omega)
termination_by len

private def fullAdder (a b cin : BVExpr 1) : BVExpr 1 × BVExpr 1 :=
  let p := wXor a b
  (wXor p cin, wOr (wAnd a b) (wAnd p cin))

private def bvRcaAdd {w : Nat} (a b : BVExpr w) : BVExpr w := Id.run do
  let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let (s, c') := fullAdder (xs.getD i w0) (ys.getD i w0) c
    out := out.push s; c := c'
  return joinBitsAux out 0 w

private def bvRcaAddBug {w : Nat} (a b : BVExpr w) (bugBit : Nat := 3) : BVExpr w := Id.run do
  let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let (s, c') := fullAdder (xs.getD i w0) (ys.getD i w0) (if i == bugBit then w0 else c)
    out := out.push s; c := c'
  return joinBitsAux out 0 w

private def bvClaAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w := Id.run do
  let blk := max 1 blk
  let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w
  let nBlocks := (w + blk - 1) / blk
  for blkIdx in [:nBlocks] do
    let off := blkIdx * blk; let len := min blk (w - off)
    let mut ps := Array.emptyWithCapacity len; let mut gs := Array.emptyWithCapacity len
    for j in [:len] do
      let xi := xs.getD (off + j) w0; let yi := ys.getD (off + j) w0
      ps := ps.push (wXor xi yi); gs := gs.push (wAnd xi yi)
    let mut cs := Array.emptyWithCapacity (len + 1)
    cs := cs.push c
    for j in [:len] do
      let mut term := c
      for k in [:j + 1] do term := wAnd (ps.getD (j - k) w0) term
      let mut curG := gs.getD j w0
      for m in [:j] do
        let mut acc := gs.getD m w0
        for k in [m + 1 : j + 1] do acc := wAnd (ps.getD k w0) acc
        curG := wOr curG acc
      cs := cs.push (wOr curG term)
    for j in [:len] do out := out.push (wXor (ps.getD j w0) (cs.getD j w0))
    c := cs.getD len w0
  return joinBitsAux out 0 w

private def bvNotEq {w : Nat} (lhs rhs : BVExpr w) : BVLogicalExpr :=
  .not (.literal (.bin lhs .eq rhs))

private def bvSub {w : Nat} (a b : BVExpr w) : BVExpr w :=
  .bin a .add (.bin (.un .not b) .add (.const (BitVec.ofNat w 1)))

private def realBvCases : List (String × Nat × Bool × BVLogicalExpr) :=
  let x16 : BVExpr 16 := .var 0; let y16 : BVExpr 16 := .var 1; let z16 : BVExpr 16 := .var 2
  let x8 : BVExpr 8 := .var 0; let y8 : BVExpr 8 := .var 1
  let x6 : BVExpr 6 := .var 0; let y6 : BVExpr 6 := .var 1; let z6 : BVExpr 6 := .var 2
  let x4 : BVExpr 4 := .var 0; let y4 : BVExpr 4 := .var 1
  [ ("unit_a1_xor_and_or_16", 16, true, bvNotEq
      (.bin (.bin (.bin x16 .and y16) .or (.bin x16 .and (.un .not y16))) .xor z16)
      (.bin x16 .xor z16))
  , ("unit_a2_add_xor_carry_8", 8, true, bvNotEq
      (.bin (.bin x8 .xor y8) .add (.shiftLeft (.bin x8 .and y8) (.const 1#8)))
      (.bin x8 .add y8))
  , ("unit_a3_or_sub_and_8", 8, true, bvNotEq
      (bvSub (.bin x8 .or y8) (.bin x8 .and y8)) (.bin x8 .xor y8))
  , ("bv_add_comm_8", 8, true, bvNotEq (.bin x8 .add y8) (.bin y8 .add x8))
  , ("bv_add_assoc_6", 6, true, bvNotEq
      (.bin (.bin x6 .add y6) .add z6) (.bin x6 .add (.bin y6 .add z6)))
  , ("bv_mul_comm_4", 4, true, bvNotEq (.bin x4 .mul y4) (.bin y4 .mul x4))
  , ("adder_rca_eq_add_8", 8, true, bvNotEq (bvRcaAdd x8 y8) (.bin x8 .add y8))
  , ("adder_cla_eq_rca_4", 4, true, bvNotEq (bvClaAdd x4 y4 4) (bvRcaAdd x4 y4))
  , ("unit_d6_lt_xor_4", 4, true,
      let h0 := BVLogicalExpr.literal (@BVPred.bin 4 x4 .ult (.const 2#4))
      let h1 := BVLogicalExpr.literal (@BVPred.bin 4 y4 .ult (.const 2#4))
      let hne := BVLogicalExpr.not (.literal (@BVPred.bin 4 x4 .eq y4))
      let goal := bvNotEq (.bin x4 .xor y4) (.const 1#4)
      .gate .and (.gate .and h0 h1) (.gate .and hne goal))
  , ("sat_rca_bug_8", 8, false, bvNotEq (bvRcaAddBug x8 y8 3) (.bin x8 .add y8))
  , ("sat_add_neq_xor_8", 8, false, bvNotEq (.bin x8 .add y8) (.bin x8 .xor y8))
  ]

private def nb5UnivNames (extraThms : List String) : List SfNameEnc :=
  [ .anon, .str 0 "False", .str 0 "Nat", .str 2 "zero", .str 2 "succ"
  , .str 0 "String", .str 5 "mk", .str 0 "UInt64", .str 0 "ByteArray", .str 8 "mk"
  , .str 0 "Eq", .str 10 "refl", .str 0 "NativeBinWp", .str 12 "mk_any"
  , .str 0 "evalNativeBinRc", .str 0 "a", .str 0 "b", .str 0 "sym"
  , .str 0 "b0", .str 0 "b1", .str 0 "w", .str 0 "h", .str 0 "u", .str 0 "α"
  ] ++ extraThms.map (.str 0)

private def nb5UnivLevels : List SfLevelEnc := [.zero, .succ 0, .param 22]

private def nb5UnivPreludeExprs : List KwExprEnc :=
  [ .base (.sort 0), .base (.sort 1), .base (.const 2 []), .base (.forallE 15 2 2)
  , .base (.const 5 []), .base (.forallE 15 2 4), .base (.const 7 []), .base (.const 8 [])
  , .base (.forallE 15 2 7), .base (.const 9 []), .base (.bvar 0), .base (.bvar 1)
  , .base (.bvar 2), .base (.bvar 3), .base (.sort 2), .base (.forallE 16 11 0)
  , .base (.forallE 15 10 15), .base (.forallE 23 14 16), .base (.const 10 [2])
  , .base (.app 18 11), .base (.app 19 10), .base (.app 20 10), .base (.forallE 15 10 21)
  , .base (.forallE 23 14 22), .base (.forallE 20 6 0), .base (.forallE 19 7 24)
  , .base (.forallE 18 7 25), .base (.forallE 17 4 26), .base (.const 12 [])
  , .base (.app 28 13), .base (.app 29 12), .base (.app 30 11), .base (.app 31 10)
  , .base (.forallE 20 6 32), .base (.forallE 19 7 33), .base (.forallE 18 7 34)
  , .base (.forallE 17 4 35)
  , .base (.forallE 21 32 6), .base (.forallE 20 6 37), .base (.forallE 19 7 38)
  , .base (.forallE 18 7 39), .base (.forallE 17 4 40)
  , .base (.litNat 0), .base (.lam 21 32 42), .base (.lam 20 6 43)
  , .base (.lam 19 7 44), .base (.lam 18 7 45), .base (.lam 17 4 46)
  , .base (.const 14 []), .base (.const 13 []), .litStr "bv_solve_bytes_buf"
  , .base (.const 10 [1]), .base (.const 11 [1]) ]

private def nb5UnivPreludeDecls : List SfDeclEnc :=
  [ .inductDecl [] 0 0 [(1, 0, [])]
  , .inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])]
  , .inductDecl [] 0 0 [(5, 1, [(6, 5)])]
  , .defnDecl 7 [] 1 2 2 1 1
  , .inductDecl [] 0 0 [(8, 1, [(9, 8)])]
  , .inductDecl [22] 2 0 [(10, 17, [(11, 23)])]
  , .inductDecl [] 0 0 [(12, 27, [(13, 36)])]
  , .defnDecl 14 [] 41 47 2 2 1 ]

private def mkNb5UnivPinsBlob : List UInt8 :=
  let pins : List SfPinEnc :=
    [ .induct 2 [] 1 0 0 [2] [3, 4] 0 1, .ctor 3 [] 2 2 0 0 0 0, .ctor 4 [] 3 2 1 0 1 0
    , .induct 5 [] 1 0 0 [5] [6] 0 0, .ctor 6 [] 5 5 0 0 1 0, .defn 7 [] 1 2 2 1 1
    , .induct 8 [] 1 0 0 [8] [9] 0 0, .ctor 9 [] 8 8 0 0 1 0
    , .induct 12 [] 27 0 4 [12] [13] 0 0, .ctor 13 [] 36 12 0 0 4 0
    , .defn 14 [] 41 47 2 2 1 ]
  kwEncLkmvBlob (nb5UnivNames []) nb5UnivLevels nb5UnivPreludeExprs
    { evalWpName := 14, csHead := 28, pins := pins }

private def kwEncExprFull : KwExprEnc → List UInt8
  | .base (.litNatBig n) =>
    let ls := natToLimbs64 n
    sfPu8 12 ++ sfPu32 ls.length ++ ls.flatMap sfPu64
  | other => kwEncExpr other

private def kwEncLksfStreamFull (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List KwExprEnc) (decls : List SfDeclEnc) : List UInt8 :=
  sfPu32 lkSfMagic ++ sfPu32 names.length ++ sfPu32 levels.length ++
  sfPu32 exprs.length ++ sfPu32 decls.length ++
  names.flatMap sfEncName ++ levels.flatMap sfEncLevel ++
  exprs.flatMap kwEncExprFull ++ decls.flatMap sfEncDecl

private def mkNb5UnivLksfMulti
    (claims : List (String × List UInt8 × List UInt8 × Nat × Nat)) : List UInt8 := Id.run do
  let names := nb5UnivNames (claims.map (·.1))
  let mut exprs := nb5UnivPreludeExprs
  let mut decls := nb5UnivPreludeDecls
  let mut thmIdx := 24
  for (_, progBs, cfgBs, workCap, claimRet) in claims do
    let b0Nat := encodeBytes progBs
    let b1Nat := encodeBytes cfgBs
    let base := exprs.length
    let addEs : List KwExprEnc :=
      [ .base (.litNatBig b0Nat), .base (.app 9 (base + 0))
      , .base (.litNatBig b1Nat), .base (.app 9 (base + 2))
      , .base (.litNat workCap)
      , .base (.app 49 50), .base (.app (base + 5) (base + 1))
      , .base (.app (base + 6) (base + 3)), .base (.app (base + 7) (base + 4))
      , .base (.app 48 50), .base (.app (base + 9) (base + 1))
      , .base (.app (base + 10) (base + 3)), .base (.app (base + 11) (base + 4))
      , .base (.app (base + 12) (base + 8))
      , .base (.litNat claimRet)
      , .base (.app 51 6), .base (.app (base + 15) (base + 13))
      , .base (.app (base + 16) (base + 14))
      , .base (.app 52 6), .base (.app (base + 18) (base + 14)) ]
    exprs := exprs ++ addEs
    decls := decls ++ [.thmDecl thmIdx [] (base + 17) (base + 19)]
    thmIdx := thmIdx + 1
  return kwEncLksfStreamFull names nb5UnivLevels exprs decls

/-! ## 3. Native x86-64 `W^X` `mmap`/`mprotect` (`32 MiB` Stack, `256 MiB` Slab) + `PrintC -O2` -/

private def mkNativeX64RunnerC : String :=
  String.intercalate "\n"
    [ "#define _GNU_SOURCE"
    , "#include <inttypes.h>"
    , "#include <pthread.h>"
    , "#include <stdint.h>"
    , "#include <stdio.h>"
    , "#include <stdlib.h>"
    , "#include <string.h>"
    , "#include <sys/mman.h>"
    , "#include <time.h>"
    , "typedef uint64_t (*sf_v3hf_budget_fn)("
    , "    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);"
    , "typedef uint64_t (*sf_v3hf_arena_fn)("
    , "    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);"
    , "static uint64_t ns_now(void) {"
    , "  struct timespec ts;"
    , "  clock_gettime(CLOCK_MONOTONIC, &ts);"
    , "  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;"
    , "}"
    , "static uint8_t *read_all(const char *path, size_t *out_len) {"
    , "  FILE *f = fopen(path, \"rb\");"
    , "  if (!f) { fprintf(stderr, \"open failed: %s\\n\", path); exit(2); }"
    , "  if (fseek(f, 0, SEEK_END) != 0) exit(3);"
    , "  long sz = ftell(f);"
    , "  if (sz < 0) exit(4);"
    , "  rewind(f);"
    , "  uint8_t *buf = (uint8_t *)malloc((size_t)sz + 1);"
    , "  if (!buf) exit(5);"
    , "  if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) exit(6);"
    , "  fclose(f);"
    , "  *out_len = (size_t)sz;"
    , "  return buf;"
    , "}"
    , "typedef struct {"
    , "  uint8_t *base; uint64_t budget_off; uint64_t arena_off;"
    , "  const char *manifest_path; const char *mv_path;"
    , "} BenchCtx;"
    , "static void *bench_worker(void *arg) {"
    , "  BenchCtx *ctx = (BenchCtx *)arg;"
    , "  sf_v3hf_budget_fn fn_budget = (sf_v3hf_budget_fn)(void *)(ctx->base + ctx->budget_off);"
    , "  sf_v3hf_arena_fn fn_arena = (sf_v3hf_arena_fn)(void *)(ctx->base + ctx->arena_off);"
    , "  const size_t max_slab = 256ULL * 1024ULL * 1024ULL;"
    , "  uint8_t *slab = (uint8_t *)mmap(NULL, max_slab, PROT_READ | PROT_WRITE,"
    , "                                  MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);"
    , "  if (slab == MAP_FAILED) { perror(\"mmap slab\"); exit(20); }"
    , "  size_t mv_len = 0;"
    , "  uint8_t *mv_buf = read_all(ctx->mv_path, &mv_len);"
    , "  FILE *mf = fopen(ctx->manifest_path, \"r\");"
    , "  if (!mf) { perror(\"open manifest\"); exit(21); }"
    , "  char line[1024];"
    , "  while (fgets(line, sizeof(line), mf)) {"
    , "    char name[128], mode[32], fpath[512];"
    , "    uint64_t budget_packed = 0, slab_mb = 64;"
    , "    int expect_rc = 0, expect_hits = 0, iters = 1;"
    , "    if (sscanf(line, \"%127s %31s %\" SCNu64 \" %\" SCNu64 \" %d %d %d %511s\","
    , "               name, mode, &slab_mb, &budget_packed, &expect_rc, &expect_hits,"
    , "               &iters, fpath) != 8) continue;"
    , "    size_t slab_len = (size_t)slab_mb * 1024ULL * 1024ULL;"
    , "    if (slab_len > max_slab) slab_len = max_slab;"
    , "    size_t flen = 0;"
    , "    uint8_t *fbuf = read_all(fpath, &flen);"
    , "    uint64_t rc = 0, hits = 0, leaked = 0, min_ns = UINT64_MAX, sum_ns = 0;"
    , "    for (int it = 0; it < iters; it++) {"
    , "      memset(slab, 0, slab_len);"
    , "      uint64_t out_hits = 0, t0 = ns_now();"
    , "      if (strcmp(mode, \"budget\") == 0) {"
    , "        rc = fn_budget((uint64_t)(uintptr_t)slab, (uint64_t)slab_len,"
    , "                       (uint64_t)(uintptr_t)fbuf, (uint64_t)flen,"
    , "                       (uint64_t)(uintptr_t)&out_hits, budget_packed);"
    , "      } else {"
    , "        rc = fn_arena((uint64_t)(uintptr_t)slab, (uint64_t)slab_len,"
    , "                      (uint64_t)(uintptr_t)fbuf, (uint64_t)flen,"
    , "                      (uint64_t)(uintptr_t)mv_buf, (uint64_t)(uintptr_t)&out_hits);"
    , "      }"
    , "      uint64_t dt = ns_now() - t0;"
    , "      uint64_t live = 0;"
    , "      memcpy(&live, slab + 1576, 8);"
    , "      hits = out_hits; leaked = live;"
    , "      if (dt < min_ns) min_ns = dt;"
    , "      sum_ns += dt;"
    , "      if (leaked != 0ULL) {"
    , "        fprintf(stderr, \"LEAK %s: rc=%\" PRIu64 \" leaked=%\" PRIu64 \"\\n\","
    , "                name, rc, leaked); exit(30);"
    , "      }"
    , "      if (expect_rc >= 0 && rc != (uint64_t)expect_rc) {"
    , "        fprintf(stderr, \"RC %s: expected %d got %\" PRIu64 \"\\n\", name, expect_rc, rc);"
    , "        exit(31);"
    , "      }"
    , "      if (expect_rc < 0 && rc == 0ULL) {"
    , "        fprintf(stderr, \"SECURITY %s: expected reject got rc=0\\n\", name); exit(32);"
    , "      }"
    , "      if (expect_hits >= 0 && hits != (uint64_t)expect_hits) {"
    , "        fprintf(stderr, \"HITS %s: expected %d got %\" PRIu64 \"\\n\","
    , "                name, expect_hits, hits); exit(33);"
    , "      }"
    , "    }"
    , "    printf(\"RESULT %s %s %\" PRIu64 \" %\" PRIu64 \" %\" PRIu64"
    , "           \" %\" PRIu64 \" %\" PRIu64 \"\\n\","
    , "           name, mode, rc, hits, leaked, min_ns, sum_ns / (uint64_t)iters);"
    , "    fflush(stdout);"
    , "    free(fbuf);"
    , "  }"
    , "  fclose(mf); free(mv_buf); munmap(slab, max_slab);"
    , "  return NULL;"
    , "}"
    , "int main(int argc, char **argv) {"
    , "  if (argc != 8) { fprintf(stderr, \"usage\\n\"); return 1; }"
    , "  const char *img_path = argv[1];"
    , "  const char *reloc_path = argv[2];"
    , "  uint64_t code_size = strtoull(argv[3], NULL, 10);"
    , "  uint64_t ro_off = strtoull(argv[4], NULL, 10);"
    , "  uint64_t budget_off = strtoull(argv[5], NULL, 10);"
    , "  uint64_t arena_off = strtoull(argv[6], NULL, 10);"
    , "  const char *manifest_path = argv[7];"
    , "  char mv_path[512];"
    , "  snprintf(mv_path, sizeof(mv_path), \"%s.mv\", manifest_path);"
    , "  size_t img_len = 0;"
    , "  uint8_t *raw = read_all(img_path, &img_len);"
    , "  size_t map_len = (img_len + 4095ULL) & ~4095ULL;"
    , "  uint8_t *base = (uint8_t *)mmap(NULL, map_len, PROT_READ | PROT_WRITE,"
    , "                                  MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);"
    , "  if (base == MAP_FAILED) { perror(\"mmap img\"); return 10; }"
    , "  memcpy(base, raw, img_len); free(raw);"
    , "  FILE *rf = fopen(reloc_path, \"r\");"
    , "  if (!rf) { perror(\"open relocs\"); return 11; }"
    , "  uint64_t patch_off = 0, target_off = 0; int64_t addend = 0; int n_relocs = 0;"
    , "  while (fscanf(rf, \"%\" SCNu64 \" %\" SCNu64 \" %\" SCNd64,"
    , "                &patch_off, &target_off, &addend) == 3) {"
    , "    if (patch_off < ro_off || patch_off + 8 > img_len) return 12;"
    , "    uint64_t cur = 0;"
    , "    memcpy(&cur, base + patch_off, 8);"
    , "    if (cur != 0ULL) { fprintf(stderr, \"non-zero reloc slot\\n\"); return 13; }"
    , "    uint64_t addr = (uint64_t)(uintptr_t)base + target_off + (uint64_t)addend;"
    , "    memcpy(base + patch_off, &addr, 8);"
    , "    n_relocs++;"
    , "  }"
    , "  fclose(rf);"
    , "  size_t rx_len = (code_size + 4095ULL) & ~4095ULL;"
    , "  if (rx_len > map_len) rx_len = map_len;"
    , "  if (mprotect(base, rx_len, PROT_READ | PROT_EXEC) != 0) {"
    , "    perror(\"mprotect RX\"); return 14;"
    , "  }"
    , "  if (rx_len < map_len) {"
    , "    if (mprotect(base + rx_len, map_len - rx_len, PROT_READ) != 0) {"
    , "      perror(\"mprotect RO\"); return 15;"
    , "    }"
    , "  }"
    , "  pthread_t th; pthread_attr_t attr;"
    , "  pthread_attr_init(&attr);"
    , "  if (pthread_attr_setstacksize(&attr, 32ULL * 1024ULL * 1024ULL) != 0) {"
    , "    perror(\"pthread_attr_setstacksize\"); return 16;"
    , "  }"
    , "  BenchCtx ctx = { base, budget_off, arena_off, manifest_path, mv_path };"
    , "  if (pthread_create(&th, &attr, bench_worker, &ctx) != 0) {"
    , "    perror(\"pthread_create\"); return 17;"
    , "  }"
    , "  pthread_join(th, NULL); pthread_attr_destroy(&attr);"
    , "  munmap(base, map_len);"
    , "  printf(\"NATIVE_X64_V3HF_ALL_OK relocs=%d\\n\", n_relocs);"
    , "  return 0;"
    , "}" ] ++ "\n"

private def mkPrintCRunnerC : String :=
  String.intercalate "\n"
    [ "#define _GNU_SOURCE"
    , "#include <inttypes.h>"
    , "#include <stdint.h>"
    , "#include <stdio.h>"
    , "#include <stdlib.h>"
    , "#include <string.h>"
    , "#include <sys/mman.h>"
    , "#include <time.h>"
    , "extern uint64_t lk_sf_v3hf_check_single_file_std3_budget("
    , "    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);"
    , "static uint64_t ns_now(void) {"
    , "  struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);"
    , "  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;"
    , "}"
    , "static uint8_t *read_all(const char *path, size_t *out_len) {"
    , "  FILE *f = fopen(path, \"rb\"); if (!f) exit(2);"
    , "  fseek(f, 0, SEEK_END); long sz = ftell(f); rewind(f);"
    , "  uint8_t *buf = (uint8_t *)malloc((size_t)sz + 1);"
    , "  if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) exit(3);"
    , "  fclose(f); *out_len = (size_t)sz; return buf;"
    , "}"
    , "int main(int argc, char **argv) {"
    , "  if (argc != 2) return 1;"
    , "  const size_t max_slab = 128ULL * 1024ULL * 1024ULL;"
    , "  uint8_t *slab = (uint8_t *)mmap(NULL, max_slab, PROT_READ | PROT_WRITE,"
    , "                                  MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);"
    , "  if (slab == MAP_FAILED) return 4;"
    , "  FILE *mf = fopen(argv[1], \"r\"); if (!mf) return 5;"
    , "  char line[1024];"
    , "  while (fgets(line, sizeof(line), mf)) {"
    , "    char name[128], fpath[512]; uint64_t slab_mb = 64, budget = 0; int iters = 1;"
    , "    if (sscanf(line, \"%127s %\" SCNu64 \" %\" SCNu64 \" %d %511s\","
    , "               name, &slab_mb, &budget, &iters, fpath) != 5) continue;"
    , "    size_t slab_len = (size_t)slab_mb * 1024ULL * 1024ULL;"
    , "    if (slab_len > max_slab) slab_len = max_slab;"
    , "    size_t flen = 0; uint8_t *fbuf = read_all(fpath, &flen);"
    , "    uint64_t min_ns = UINT64_MAX;"
    , "    for (int it = 0; it < iters; it++) {"
    , "      memset(slab, 0, slab_len); uint64_t hits = 0, t0 = ns_now();"
    , "      uint64_t rc = lk_sf_v3hf_check_single_file_std3_budget("
    , "          (uint64_t)(uintptr_t)slab, (uint64_t)slab_len,"
    , "          (uint64_t)(uintptr_t)fbuf, (uint64_t)flen,"
    , "          (uint64_t)(uintptr_t)&hits, budget);"
    , "      uint64_t dt = ns_now() - t0;"
    , "      if (rc != 0ULL) { fprintf(stderr, \"PRINTC FAIL %s rc=%\" PRIu64 \"\\n\", name, rc);"
    , "                        return 6; }"
    , "      if (dt < min_ns) min_ns = dt;"
    , "    }"
    , "    printf(\"PRINTC %s %\" PRIu64 \"\\n\", name, min_ns); free(fbuf);"
    , "  }"
    , "  fclose(mf); munmap(slab, max_slab); return 0;"
    , "}" ] ++ "\n"

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit={out.exitCode}): {out.stderr}\n{out.stdout}")
  return out.stdout

private def resolveCc : IO String := do
  for c in ["cc", "gcc", "clang"] do
    let r ← IO.Process.output { cmd := "which", args := #[c] }
    if r.exitCode == 0 then return r.stdout.trimAscii.toString
  throw (IO.userError "No C compiler (cc/gcc/clang) found")

private def fmtMs (ns : Nat) : String :=
  if ns < 1000000 then s!"{ns / 1000}.{((ns % 1000) / 100)}us"
  else s!"{ns / 1000000}.{((ns % 1000000) / 100000)}ms"

private def v3hfPrintCMod : LeanQbe.T.Module :=
  let roEntry : NativeBinTableEntry :=
    { roNameSym := "lk_sf_v3hf_ro_bv_solve"
    , triggerName := "bv_solve_bytes_buf"
    , fnSym := "bv_solve_bytes_buf"
    , maxWorkCap := 16777216 }
  let base := lkSfV3HighFuelFullModWithRodata "lk_sf_native_bin_table" [roEntry]
  { base with fns := base.fns ++ bvSolveBufUnit.mod.fns }

/-! ## 4. End-to-End Native Execution (`8,215`-Decl Bitblast + Closures + Solvers + Exploits) -/

#eval show CoreM Unit from do
  let env ← getEnv
  -- 1. Assemble and validate the EXACT `byteSemRoRel8M`-certified `1,534`-fn `RoCodeImage`
  let tAsm0 ← IO.monoMsNow
  let img ← match assembleX64RoCodeImage {} lkSfV3HighFuelMultiBinRoExports
      lkSfV3HighFuelMultiBinX64CodeComp lkSfV3HighFuelMultiBinRoDefs with
    | Except.error e => throwError "assembleX64RoCodeImage failed: {e}"
    | Except.ok i => pure i
  let tAsm1 ← IO.monoMsNow
  match img.toCodeImage.checkValid lkSfV3HighFuelMultiBinRoExports with
  | Except.error e => throwError "CodeImage.checkValid failed: {e}"
  | Except.ok _ => pure ()
  if !img.nxValid lkSfV3HighFuelMultiBinRoExports then throwError "nxValid failed"
  if !img.relocsValid true then throwError "relocsValid true failed"
  if !checkRoImgConformsAt img lkSfV3HighFuelMultiBinRoDefs then
    throwError "checkRoImgConformsAt failed"
  if !checkCodeOffsetsPosGen img lkSfV3HighFuelAllFnAddrSyms then
    throwError "checkCodeOffsetsPosGen failed on 21 fnAddr syms"
  if !checkCodeOffsetsPosGen img lkSfV2MultiBinExtraCodeSyms then
    throwError "checkCodeOffsetsPosGen failed on extra code syms"
  if img.roRelocs.length != 12 then
    throwError "expected 12 .data.rel.ro relocs, got {img.roRelocs.length}"
  let some budgetOff := img.entry? "lk_sf_v3hf_check_single_file_std3_budget"
    | throwError "missing lk_sf_v3hf_check_single_file_std3_budget"
  let some arenaOff := img.entry? "lk_sf_v3hf_check_arena_native"
    | throwError "missing lk_sf_v3hf_check_arena_native"
  let mut relocLines : List String := []
  for r in img.roRelocs do
    let tOff ← if r.isCode then
        match img.entry? r.target with
        | some o => pure o
        | none => throwError "missing code reloc target {r.target}"
      else
        match img.roEntry? r.target with
        | some o => pure o
        | none => throwError "missing rodata reloc target {r.target}"
    relocLines := relocLines ++ [s!"{img.rodataOff + r.offset} {tOff} {r.addend.toInt}"]
  IO.println "=== LK4F SF-V3-HIGHFUEL 6-SOLVER NATIVE X86-64 EXECUTION & BENCHMARK ==="
  IO.println s!"  Image certified (byteSemRoRel8M): fns=1534 exports=92 text={img.text.size}B \
    code={img.codeSize}B rodataOff={img.rodataOff}B roRelocs={img.roRelocs.length} \
    asm={tAsm1 - tAsm0}ms"
  -- 2. Serialize all 6 real Lean 4.38.0 closures (incl. 8,215-decl `unsat_of_verifyBVExprWith`!)
  let privEnv ← loadPrivateEnv
    #[ `LeanQbe.Claims.Core.Bitblast
     , `LeanQbe.T.Examples.Native.NativeBvSolveProc
     , `LeanQbe.T.Examples.Native.BvSolveInKernelBridge
     , `LeanQbe.T.Det.RelocBase
     , `LeanQbe.T.Flat ]
  let packBudget (rd fl : Nat) : Nat := (rd <<< 32) ||| fl
  -- `(label, target, slabMb, rd, fl, iters, runPrintC)`
  let closureSpecs : List (String × Name × Nat × Nat × Nat × Nat × Bool) :=
    [ ("LeanQbe.T.RKind", `LeanQbe.T.RKind, 64, 128, 65536, 3, true)
    , ("String.Internal.append", `String.Internal.append, 64, 128, 65536, 3, true)
    , ("Lean.Syntax", `Lean.Syntax, 64, 128, 65536, 3, true)
    , ("packWordsLE_add_shiftLeft_eq_encodeBytes",
        `LeanQbe.T.Examples.Native.BvSolveInKernelBridge.packWordsLE_add_shiftLeft_eq_encodeBytes,
        128, 128, 262144, 2, true)
    , ("Bitblast.parse_wordsToBytesLE",
        `LeanQbe.Claims.Core.Bitblast.parse_wordsToBytesLE, 128, 128, 262144, 2, true)
    , ("Bitblast.unsat_of_verifyBVExprWith",
        `LeanQbe.Claims.Core.Bitblast.unsat_of_verifyBVExprWith, 256, 165, 1481047, 1, false) ]
  let mut cache : DepsCache := {}
  let mut closures : Array (String × Nat × Nat × Nat × Nat × Nat × Bool × ByteArray) := #[]
  for (lbl, tgt, slabMb, rd, fl, iters, runPC) in closureSpecs do
    let (units, cache') ← IO.ofExcept (collectClosureCached privEnv cache [tgt])
    cache := cache'
    let (bs, encSt) ← IO.ofExcept (encodeUnitsToLksf units true true)
    if lbl == "Bitblast.unsat_of_verifyBVExprWith" && units.size != 8215 then
      throwError "expected 8215 decls for unsat_of_verifyBVExprWith, got {units.size}"
    if lbl == "Bitblast.parse_wordsToBytesLE" && units.size != 1514 then
      throwError "expected 1514 decls for parse_wordsToBytesLE, got {units.size}"
    closures := closures.push
      (lbl, units.size, encSt.exprs.size, slabMb, packBudget rd fl, iters, runPC, bs)
  -- 3. Prepare 9 UNSAT + 2 SAT real `bv_decide_qbe` circuits & 9-circuit bundle
  let cfgBs := kissatFuelBytes
  let workCap : Nat := 262144
  let mvNb5 := mkNb5UnivPinsBlob
  let mut circuitCases : List (String × Nat × Int × Nat × ByteArray) := []
  let mut unsatClaims : List (String × List UInt8 × List UInt8 × Nat × Nat) := []
  for (cname, _, expectUnsat, expr) in realBvCases do
    let some ws := BVProg.encode expr | throwError "BVProg.encode failed: {cname}"
    let progBs := BVProg.wordsToBytesLE ws
    let lksf := mkNb5UnivLksfMulti [(s!"thm_{cname}", progBs, cfgBs, workCap, 20)]
    let expRc : Nat := if expectUnsat then 0 else 3
    circuitCases := circuitCases ++ [(s!"bv_{cname}", expRc, 1, 3, ⟨lksf.toArray⟩)]
    if expectUnsat then
      unsatClaims := unsatClaims ++ [(s!"thm_{cname}", progBs, cfgBs, workCap, 20)]
  let lksfBundle := mkNb5UnivLksfMulti unsatClaims
  circuitCases := circuitCases ++ [("bv_bundle_9_unsat", 0, 9, 3, ⟨lksfBundle.toArray⟩)]
  -- 4. Prepare ALL 11 adversarial safe-opaque / nested-inductive / `.mdata` exploits
  let exploitCases ← buildAdversarialPayloads env privEnv
  if exploitCases.length != 11 then
    throwError "expected 11 adversarial exploits, got {exploitCases.length}"
  -- 5. Execute ALL cases NATIVELY on x86-64 CPU (`W^X` `mmap`/`mprotect`, `32 MiB` stack,
  --    `256 MiB` arena slab)
  let archOut ← runCmdChecked "uname" #["-m"]
  if archOut.trimAscii != "x86_64" then
    throwError "expected x86_64 host, got {archOut.trimAscii}"
  let pid ← IO.Process.getPID
  let dir : System.FilePath := s!"/tmp/lk4f_sf_v3hf_x64_native_{pid}"
  IO.FS.createDirAll dir
  let mut nativeResults : Std.HashMap String (String × Nat × Nat × Nat × Nat × Nat) := {}
  let mut printCResults : Std.HashMap String Nat := {}
  try
    let imgPath := dir / "image.bin"
    let relocPath := dir / "relocs.txt"
    let manifestPath := dir / "manifest.txt"
    let mvPath := dir / "manifest.txt.mv"
    let cPath := dir / "native_runner.c"
    let binPath := dir / "native_runner"
    IO.FS.writeBinFile imgPath img.text
    IO.FS.writeFile relocPath (String.intercalate "\n" relocLines ++ "\n")
    IO.FS.writeBinFile mvPath ⟨mvNb5.toArray⟩
    let mut manifestLines : List String := []
    let mut printCLines : List String := []
    for (lbl, _, _, slabMb, bud, iters, runPC, bs) in closures do
      let fp := dir / s!"cl_{lbl}.lks2"
      IO.FS.writeBinFile fp bs
      manifestLines := manifestLines ++
        [s!"cl_{lbl} budget {slabMb} {bud} 0 0 {iters} {fp}"]
      if runPC then
        printCLines := printCLines ++ [s!"cl_{lbl} {slabMb} {bud} {iters} {fp}"]
    let bsKissatPath := dir / "bs_kissat.lksf"
    IO.FS.writeBinFile bsKissatPath ⟨bs_kissat.toArray⟩
    manifestLines := manifestLines ++ [s!"bs_kissat budget 64 0 0 1 10 {bsKissatPath}"]
    for (nm, expRc, expHits, iters, bs) in circuitCases do
      let fp := dir / s!"{nm}.lksf"
      IO.FS.writeBinFile fp bs
      manifestLines := manifestLines ++
        [s!"{nm} arena 64 0 {expRc} {expHits} {iters} {fp}"]
    for (nm, bs, expRc) in exploitCases do
      let fp := dir / s!"{nm}.lks2"
      IO.FS.writeBinFile fp bs
      manifestLines := manifestLines ++
        [s!"{nm} budget 64 0 {expRc} 0 3 {fp}"]
    IO.FS.writeFile manifestPath (String.intercalate "\n" manifestLines ++ "\n")
    IO.FS.writeFile cPath mkNativeX64RunnerC
    let cc ← resolveCc
    let _ ← runCmdChecked cc #["-O2", "-pthread", cPath.toString, "-o", binPath.toString]
    let runOut ← runCmdChecked binPath.toString
      #[ imgPath.toString, relocPath.toString, toString img.codeSize, toString img.rodataOff
       , toString budgetOff, toString arenaOff, manifestPath.toString ]
    if (runOut.splitOn "NATIVE_X64_V3HF_ALL_OK relocs=12").length < 2 then
      throwError "native x86-64 runner missing OK marker:\n{runOut}"
    for line in runOut.splitOn "\n" do
      let parts := line.trimAscii.toString.splitOn " "
      if parts.head? == some "RESULT" && parts.length == 8 then
        nativeResults := nativeResults.insert parts[1]!
          ( parts[2]!, parts[3]!.toNat!, parts[4]!.toNat!, parts[5]!.toNat!
          , parts[6]!.toNat!, parts[7]!.toNat! )
    -- 6. Build & run `PrintC -O2` baseline on the 5 sub-second/2s closures
    let pcManifest := dir / "printc_manifest.txt"
    let pcModC := dir / "v3hf_mod.c"
    let pcRunC := dir / "printc_runner.c"
    let pcBin := dir / "printc_runner"
    let pcModSrc ← match LeanQbe.T.PrintC.ppTModule v3hfPrintCMod with
      | .ok s => pure s
      | .error e => throwError "PrintC.ppTModule failed: {e}"
    IO.FS.writeFile pcManifest (String.intercalate "\n" printCLines ++ "\n")
    IO.FS.writeFile pcModC pcModSrc
    IO.FS.writeFile pcRunC mkPrintCRunnerC
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-w", "-I", "LeanQbe/T/Runtime"
       , pcModC.toString, pcRunC.toString, "-o", pcBin.toString ]
    let pcOut ← runCmdChecked pcBin.toString #[pcManifest.toString]
    for line in pcOut.splitOn "\n" do
      let parts := line.trimAscii.toString.splitOn " "
      if parts.head? == some "PRINTC" && parts.length == 3 then
        printCResults := printCResults.insert parts[1]! parts[2]!.toNat!
    -- 7. Report FULL Native x86-64 Benchmark Table & Hard-Fail Checks
    IO.println "--- SUITE 1: 6 REAL LEAN 4.38.0 CLOSURES (NATIVE X86-64 vs PrintC -O2) ---"
    for (lbl, nDecls, nExprs, _, _, _, runPC, bs) in closures do
      let key := s!"cl_{lbl}"
      let some (_, rc, _, leaked, minNs, avgNs) := nativeResults[key]?
        | throwError "missing native result for {key}"
      let pcStr := if runPC then
          fmtMs (printCResults[key]?.getD 0)
        else "178.5s(MR153)"
      IO.println s!"  [PASS] {lbl} ({nDecls}d, {nExprs}e, {bs.size}B): \
        rc={rc} leaked={leaked} x64_native={fmtMs minNs}(avg={fmtMs avgNs}) printC_O2={pcStr}"
    IO.println "--- SUITE 2: bs_kissat + 9 bv_decide_qbe UNSAT + BUNDLE + 2 SAT ---"
    let some (_, kRc, kHits, kLk, kMin, kAvg) := nativeResults["bs_kissat"]?
      | throwError "missing bs_kissat"
    IO.println s!"  [KISSAT] bs_kissat: rc={kRc} hits={kHits} leaked={kLk} \
      x64_native={fmtMs kMin}(avg={fmtMs kAvg})"
    for (nm, expRc, _, _, _) in circuitCases do
      let some (_, rc, hits, leaked, minNs, avgNs) := nativeResults[nm]?
        | throwError "missing {nm}"
      if rc != expRc then
        throwError "{nm}: expected rc={expRc}, got rc={rc}"
      IO.println s!"  [CIRCUIT] {nm}: rc={rc} hits={hits} leaked={leaked} \
        x64_native={fmtMs minNs}(avg={fmtMs avgNs})"
    IO.println "--- SUITE 3: ALL 11/11 ADVERSARIAL EXPLOITS (REJECTED NATIVELY) ---"
    for (nm, _, expRc) in exploitCases do
      let some (_, rc, hits, leaked, minNs, _) := nativeResults[nm]?
        | throwError "missing {nm}"
      if rc != expRc || hits != 0 || leaked != 0 then
        throwError "{nm}: expected rc={expRc} hits=0 leaked=0, got rc={rc} hits={hits} l={leaked}"
      IO.println s!"  [EXPLOIT REJECTED] {nm}: rc={rc} hits={hits} leaked={leaked} \
        x64_native={fmtMs minNs}"
    IO.println "SF_E6_V3_HIGHFUEL_X64_NATIVE_ALL_PASSED"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end

end LeanQbeTest.T.Lk4fSfV3HighFuelX64NativeTest
