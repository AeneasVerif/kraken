/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.PrintC
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
import LeanQbe.Claims.Core.Bitblast
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
meta import Lean
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec

/-!
# Stage-3 High-Fuel Full 8,215-Decl Unlock & Real `bv_decide_qbe` Closure Sweep
(`S3-N`, `Lk4fSfV3Full8215UnlockTest`)

100% standalone live verification (`0` `public import`s, `0` ISA imports) of `KernelV3HighFuel`
(`lk_sf_v3hf_check_single_file_std3_budget`, default `(128, 256)`, probe caps `(512, 0x3FFFFFFF)`):
1. **Full `8,215 / 8,215`-Decl Bitblast Reflection Unlock (`rc = 0, leaked = 0`, `256 MiB` slab):**
   - `Claims.Core.Bitblast.unsat_of_verifyBVExprWith` (`8,215d`, `1,401,217` exprs, `15.05 MB`)
     verified end-to-end from empty env at exact HWM `(rec_depth = 165, fuel = 1,481,047)`,
     plus `Claims.Core.Bitblast.parse_wordsToBytesLE` (`1,514d`),
     `BvSolveInKernelBridge.packWordsLE_shiftRight_zero` (`459d`),
     `BvSolveInKernelBridge.packWordsLE_add_shiftLeft_eq_encodeBytes` (`1,448d`), and
     `LeanQbe.T.RKind` (`List RKind`-nested inductive).
2. **Real `bvSolveBufUnit`-Backed `BvSolveInKernelBridge` & Compiled `bv_decide_qbe` Closures:**
   - Catalogs `bvSolveBufPost_packed_of_evalNativeBinRc_eq_20` (`82,836d`),
     `unsat_of_evalNativeBinRc_eq_20_packed` (`83,009d`),
     `BvSolveInKernelBridgeTest.wit_kissatUnsat_packed_zero_hyp` (`88,902d`), and
     `BvSolveInKernelBridgeTest.wit_bv8DeMorgan_packed_zero_hyp` (`88,877d`): all strictly `<= std3`
     with `0` unsafe decls, `0` mutual defs, large-ctor inductive(s) (`LeanQbe.T.OpCode`, `76` ctors
     > `LK_V3N_MAX_CTORS = 60`), exact `5` 2-type mutual inductives (`Expr/Blocks`, `TFlat/TBlocks`,
     `Wf/WfB`, `SigTrie/SigTrieList`, `Wf.below/WfB.below`), and `StrTrie` (`List (UInt8 × _)`).
   - Live `PrintC -O2` verification that every pre-blocker prefix passes (`rc = 0, leaked = 0`) and
     including `[firstBlkIdx]` (`LeanQbe.T.OpCode`) fails cleanly at that exact index.
3. **`bs_kissat` (`rc = 0, hits = 1, leaked = 0`) & All `11` Adversarial Safety Regressions:**
   - Tested at default `(128, 256)`, `(128, 16M)`, and `(512, 0x3FFFFFFF)`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3Full8215UnlockTest

open Lean
open LeanQbe.T
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show CoreM Unit from do
  let mods := (← getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk4fSfV3Full8215UnlockTest leaked arch imports: {arch.toList}"

-- Compile-time zero-duplicate-symbol check for `lkSfV3HighFuelFullMod` + `bvSolveBufUnit`.
#guard ((lkSfV3HighFuelFullMod.fns ++ bvSolveBufUnit.mod.fns).map Fn.name).eraseDups.length ==
  (lkSfV3HighFuelFullMod.fns ++ bvSolveBufUnit.mod.fns).length

private theorem v3hf_ptt_eq_refl_succ :
    ∀ n : Nat, Eq (Nat.succ n) (Nat.succ n) := fun n => Eq.refl (Nat.succ n)

private theorem v3hf_ptt_false_elim_prop {P : Prop} (h : False) : P :=
  False.rec (fun _ => P) h

meta section

/-! ## 1. Shared-Cache `Lean.Environment → LKSF v2` Exporter & Stage-4 Blocker Catalog -/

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
  let rec go (fuel v : Nat) (acc : List Nat) : List Nat :=
    match fuel with
    | 0 => acc.reverse
    | fuel' + 1 =>
      if v == 0 then acc.reverse
      else go fuel' (v >>> 64) ((v &&& 0xFFFFFFFFFFFFFFFF) :: acc)
  if n == 0 then [] else go 4096 n []

private def encodeBinderInfo : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

private def encodeIndFlags (iv : InductiveVal) : Nat :=
  (if iv.isImpredicative then 1 else 0) ||| (if iv.isK then 2 else 0) |||
  (if iv.hasProjections then 4 else 0) ||| (if iv.hasEta then 8 else 0) |||
  (if iv.hasLargeElim then 16 else 0)

private inductive EncExprKey where
  | bvar (i : Nat) | sort (l : Nat) | const (n : Nat) (ls : List Nat)
  | app (f a : Nat) | lam (n t b bi : Nat) | forallE (n t b bi : Nat)
  | letE (n t v b nd : Nat) | nat64 (v : Nat) | natBig (v : Nat)
  | strLit (s : String) | proj (n i s : Nat) | mdata (e : Nat)
  deriving BEq, Hashable

private structure LksfEncSt where
  names : Array ByteArray := #[]
  nameMap : Std.HashMap Name Nat := {}
  levels : Array ByteArray := #[]
  levelMap : Std.HashMap Level Nat := {}
  exprs : Array ByteArray := #[]
  exprKeyMap : Std.HashMap EncExprKey Nat := {}
  exprMemo : Std.HashMap ExprStructEq Nat := {}

private abbrev LksfEncM := StateT LksfEncSt (Except String)

private partial def internName (n : Name) : LksfEncM Nat := do
  if let some idx := (← get).nameMap[n]? then return idx
  let bytes ← match n with
    | .anonymous => pure (pushU8 ByteArray.empty 0)
    | .str pre s =>
      let pi ← internName pre
      pure (pushStrBytes (pushU32LE (pushU8 ByteArray.empty 1) pi) s)
    | .num pre k =>
      let pi ← internName pre
      pure (pushU64LE (pushU32LE (pushU8 ByteArray.empty 2) pi) k)
  let st ← get; let idx := st.names.size
  set { st with names := st.names.push bytes, nameMap := st.nameMap.insert n idx }
  return idx

private partial def internLevel (lv : Level) : LksfEncM Nat := do
  if let some idx := (← get).levelMap[lv]? then return idx
  let bytes ← match lv with
    | .zero => pure (pushU8 ByteArray.empty 0)
    | .succ u => pure (pushU32LE (pushU8 ByteArray.empty 1) (← internLevel u))
    | .max a b =>
      let ai ← internLevel a; let bi ← internLevel b
      pure (pushU32LE (pushU32LE (pushU8 ByteArray.empty 2) ai) bi)
    | .imax a b =>
      let ai ← internLevel a; let bi ← internLevel b
      pure (pushU32LE (pushU32LE (pushU8 ByteArray.empty 3) ai) bi)
    | .param nm => pure (pushU32LE (pushU8 ByteArray.empty 4) (← internName nm))
    | .mvar _ => throw "LKSF encoder encountered Level.mvar"
  let st ← get; let idx := st.levels.size
  set { st with levels := st.levels.push bytes, levelMap := st.levelMap.insert lv idx }
  return idx

private def internExprKey (k : EncExprKey) (bytes : ByteArray) : LksfEncM Nat := do
  if let some idx := (← get).exprKeyMap[k]? then return idx
  let st ← get; let idx := st.exprs.size
  set { st with exprs := st.exprs.push bytes, exprKeyMap := st.exprKeyMap.insert k idx }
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

private def DeclUnit.repName : DeclUnit → Name
  | .axU nm _ _ _ => nm | .defnU v => v.name | .thmU v => v.name
  | .opaqueU v => v.name | .quotU => `Quot
  | .mutualDefU vs => match vs with | v :: _ => v.name | [] => .anonymous
  | .inductU _ _ _ ts => match ts with | (iv, _) :: _ => iv.name | [] => .anonymous

private def DeclUnit.kindTag : DeclUnit → String
  | .axU _ _ _ iu => if iu then "unsafe_axiom" else "axiom"
  | .defnU v => match v.safety with
    | .safe => "defn" | .unsafe => "unsafe_defn" | .partial => "partial_defn"
  | .thmU _ => "thm" | .opaqueU v => if v.isUnsafe then "unsafe_opaque" else "opaque"
  | .quotU => "quot" | .mutualDefU _ => "mutual_defn"
  | .inductU _ _ iu ts =>
    if iu then "unsafe_induct"
    else if ts.length > 1 then s!"mutual_induct({ts.length})"
    else match ts with
      | (iv, _) :: _ => if iv.isNested then "nested_induct" else "induct"
      | [] => "empty_induct"

private def collectExprsDeps (es : List Expr) : Array Name :=
  let init : Std.HashSet Name × Array Name := ({}, #[])
  let (_, deps) := es.foldl (fun acc e =>
    e.getUsedConstants.foldl (fun (seenN, deps) nm =>
      if seenN.contains nm then (seenN, deps)
      else (seenN.insert nm, deps.push nm)) acc) init
  deps

private partial def canonicalUnitKey (env : Environment) (nm : Name) :
    Except String (Name × DeclUnit) := do
  let some ci := env.find? nm | throw s!"Missing constant in Environment: {nm}"
  match ci with
  | .defnInfo v =>
    if v.all.length > 1 && v.safety != .safe then
      let vs ← v.all.mapM fun n => do
        match env.find? n with | some (.defnInfo dv) => pure dv | _ => throw s!"Missing {n}"
      return (v.all.head!, .mutualDefU vs)
    else return (v.name, .defnU v)
  | .thmInfo v => return (v.name, .thmU v)
  | .opaqueInfo v => return (v.name, .opaqueU v)
  | .quotInfo _ => return (`Quot, .quotU)
  | .ctorInfo cv => canonicalUnitKey env cv.induct
  | .recInfo rv =>
    let some rep := rv.all.head? | throw s!"Empty rec.all: {nm}"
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

private def encodeDeclUnit (v2 : Bool) (stripMData : Bool) (u : DeclUnit)
    (overrideFlags? : Option Nat := none) : LksfEncM ByteArray := do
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
      if v2 then bs := pushU8 bs (overrideFlags?.getD (encodeIndFlags iv))
      bs := pushU32LE bs cs.length
      for c in cs do
        let cni ← internName c.name; let cti ← internExpr stripMData c.type
        bs := pushU32LE (pushU32LE bs cni) cti
    return bs

private def encodeUnitsToLksf (units : Array DeclUnit) (v2 : Bool := true)
    (stripMData : Bool := true) (overrideFlags? : Option Nat := none) :
    Except String (ByteArray × LksfEncSt) := do
  let (declBytes, st) ←
    (units.mapM (fun u => encodeDeclUnit v2 stripMData u overrideFlags?)).run {}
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

private def resolveName (env : Environment) (nm : Name) : Except String Name :=
  if env.contains nm then .ok nm
  else
    let suf := "." ++ nm.toString
    match env.constants.fold (init := none) fun acc k _ =>
        match acc with
        | some _ => acc
        | none => if k.toString.endsWith suf then some k else none with
    | some k => .ok k
    | none => .error s!"Missing constant in Environment: {nm}"

private structure CatalogSummary where
  axioms : Array Name
  mutInds : Array (Nat × Name × Nat × Nat × String)
  bigInds : Array (Nat × Name × String)
  nestInds : Array (Nat × Name)
  nonSafe : Array String

private def analyzeCatalog (units : Array DeclUnit) : CatalogSummary := Id.run do
  let mut axioms : Array Name := #[]
  let mut mutInds : Array (Nat × Name × Nat × Nat × String) := #[]
  let mut bigInds : Array (Nat × Name × String) := #[]
  let mut nestInds : Array (Nat × Name) := #[]
  let mut nonSafe : Array String := #[]
  let mut idx := 0
  for u in units do
    match u with
    | .axU nm _ _ iu =>
      axioms := axioms.push nm
      if iu then nonSafe := nonSafe.push s!"[{idx}] unsafe_ax {nm}"
    | .defnU v =>
      if v.safety != .safe then nonSafe := nonSafe.push s!"[{idx}] {u.kindTag} {v.name}"
    | .thmU _ | .quotU => pure ()
    | .opaqueU v =>
      if v.isUnsafe then nonSafe := nonSafe.push s!"[{idx}] unsafe_opq {v.name}"
    | .mutualDefU vs =>
      nonSafe := nonSafe.push s!"[{idx}] mutual_def({vs.length}) {u.repName}"
    | .inductU lps np iu ts =>
      if iu then nonSafe := nonSafe.push s!"[{idx}] unsafe_ind {u.repName}"
      if ts.length > 1 then
        let perType := ts.map fun (iv, cs) =>
          s!"{iv.name}(ni={iv.numIndices},ctors={cs.length},rec={iv.isRec},nn={iv.numNested})"
        let desc := s!"numTypes={ts.length} np={np} lp={lps.length} [" ++
          String.intercalate ", " perType ++ "]"
        mutInds := mutInds.push (idx, u.repName, ts.length, np, desc)
      else if let [(iv, cs)] := ts then
        if iv.isNested then nestInds := nestInds.push (idx, iv.name)
        if cs.length > 60 || np > 16 || iv.numIndices > 16 then
          bigInds := bigInds.push (idx, iv.name,
            s!"np={np},ni={iv.numIndices},ctors={cs.length},rec={iv.isRec},nn={iv.numNested}")
    idx := idx + 1
  return { axioms, mutInds, bigInds, nestInds, nonSafe }

/-! ## 2. Adversarial Safe-Opaque & Nested-Inductive Exploit Payloads -/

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

private def buildAdversarialPayloads (privEnv : Environment) :
    IO (List (String × ByteArray × Option Nat)) := do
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
  return
    [ ("unsafe_opaque_rejected", bsUnsafeOpq, some 13)
    , ("ill_typed_opaque_rejected", bsIllTypedOpq, some 3)
    , ("quot_shadow_opaque_rejected", bsQuotOpq, some 13)
    , ("eq_shadow_opaque_rejected", bsEqOpq, some 13)
    , ("iff_shadow_opaque_rejected", bsIffOpq, some 13)
    , ("nonempty_shadow_opaque_rejected", bsNeOpq, some 13)
    , ("false_shadow_opaque_rejected", bsFalseOpq, some 13)
    , ("opaque_non_unfolding_rejected", bsBadUnfold, some 3)
    , ("neg_self_induct_rejected", bsBadNeg, some 13)
    , ("spoofed_list_nested_rejected", bsSpoofList, some 13) ]

/-! ## 3. Native `PrintC -O2` Runner (Run, Exact HWM, & First-Fail Scan) -/

private structure RunRes where
  rc : Nat
  hits : Nat
  leaked : Nat
  elapsedMs : Nat
  peakKiB : Nat

private def v3hfKissatMod : LeanQbe.T.Module :=
  let roEntry : NativeBinTableEntry :=
    { roNameSym := "lk_sf_v3hf_ro_bv_solve"
    , triggerName := "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"
    , fnSym := "bv_solve_bytes_buf"
    , maxWorkCap := 262144
    , outLen := 0 }
  { fns := lkSfV3HighFuelFullMod.fns ++ bvSolveBufUnit.mod.fns
  , externs := []
  , exits := []
  , rodata := mkLkSfV2NativeBinRodataDefs "lk_sf_native_bin_table" [roEntry] mv_kissat }

private def cDriverSrc : String :=
  "#define _POSIX_C_SOURCE 200809L\n" ++
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  "#include <string.h>\n#include <time.h>\n#include \"v3hf.h\"\n\n" ++
  "static uint64_t now_ms(void) {\n" ++
  "  struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);\n" ++
  "  return (uint64_t)ts.tv_sec * 1000ULL + (uint64_t)(ts.tv_nsec / 1000000L);\n}\n\n" ++
  "static uint8_t *read_all(const char *path, size_t *out_len) {\n" ++
  "  FILE *f = fopen(path, \"rb\"); if (!f) exit(2);\n" ++
  "  if (fseek(f, 0, SEEK_END) != 0) { fclose(f); exit(2); }\n" ++
  "  long sz = ftell(f); if (sz < 0) { fclose(f); exit(2); }\n" ++
  "  rewind(f); uint8_t *buf = (uint8_t *)malloc((size_t)sz + 1);\n" ++
  "  if (!buf) { fclose(f); exit(2); }\n" ++
  "  if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) { fclose(f); exit(2); }\n" ++
  "  fclose(f); *out_len = (size_t)sz; return buf;\n}\n\n" ++
  "static uint64_t measure_peak_kib(const uint8_t *slab, size_t slab_len) {\n" ++
  "  size_t pages = slab_len / 4096, touched = 0;\n" ++
  "  for (size_t p = 0; p < pages; p++) {\n" ++
  "    const uint64_t *w = (const uint64_t *)(slab + p * 4096);\n" ++
  "    for (size_t k = 0; k < 512; k++) { if (w[k] != 0ULL) { touched++; break; } }\n" ++
  "  }\n  return (uint64_t)(touched * 4ULL);\n}\n\n" ++
  "static uint64_t run_one(uint8_t *slab, size_t slab_len, const uint8_t *buf, size_t len,\n" ++
  "    uint64_t rd, uint64_t fl, uint64_t *out_hits, uint64_t *out_leaked) {\n" ++
  "  memset(slab, 0, 2048); uint64_t hits = 0; uint64_t rc;\n" ++
  "  if (rd == 0ULL && fl == 0ULL) {\n" ++
  "    rc = lk_sf_v3hf_check_single_file_std3(\n" ++
  "        (uint64_t)(uintptr_t)slab, (uint64_t)slab_len,\n" ++
  "        (uint64_t)(uintptr_t)buf, (uint64_t)len, (uint64_t)(uintptr_t)&hits);\n" ++
  "  } else {\n" ++
  "    uint64_t bud = (rd << 32ULL) | (fl & 0xFFFFFFFFULL);\n" ++
  "    rc = lk_sf_v3hf_check_single_file_std3_budget(\n" ++
  "        (uint64_t)(uintptr_t)slab, (uint64_t)slab_len,\n" ++
  "        (uint64_t)(uintptr_t)buf, (uint64_t)len, (uint64_t)(uintptr_t)&hits, bud);\n" ++
  "  }\n" ++
  "  uint64_t leaked = 0; memcpy(&leaked, slab + 1576, sizeof(uint64_t));\n" ++
  "  *out_hits = hits; *out_leaked = leaked; return rc;\n}\n\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc < 6) return 2;\n" ++
  "  size_t slab_len = (size_t)strtoull(argv[2], NULL, 10) * 1024ULL * 1024ULL;\n" ++
  "  uint64_t rd = strtoull(argv[3], NULL, 10); uint64_t fl = strtoull(argv[4], NULL, 10);\n" ++
  "  size_t len = 0; uint8_t *buf = read_all(argv[5], &len);\n" ++
  "  uint8_t *slab = (uint8_t *)calloc(1, slab_len); if (!slab) { free(buf); return 2; }\n" ++
  "  if (strcmp(argv[1], \"run\") == 0) {\n" ++
  "    uint64_t hits = 0, leaked = 0, t0 = now_ms();\n" ++
  "    uint64_t rc = run_one(slab, slab_len, buf, len, rd, fl, &hits, &leaked);\n" ++
  "    uint64_t t1 = now_ms();\n" ++
  "    uint64_t pk = measure_peak_kib(slab, slab_len);\n" ++
  "    printf(\"%llu %llu %llu %llu %llu\\n\", (unsigned long long)rc,\n" ++
  "        (unsigned long long)hits,\n" ++
  "        (unsigned long long)leaked, (unsigned long long)(t1 - t0), (unsigned long long)pk);\n" ++
  "  } else if (strcmp(argv[1], \"hwm\") == 0) {\n" ++
  "    uint64_t hits = 0, leaked = 0;\n" ++
  "    uint64_t rd_lo = 1, rd_hi = rd, step = 1;\n" ++
  "    while (step < rd) {\n" ++
  "      uint64_t r = run_one(slab, slab_len, buf, len, step, fl, &hits, &leaked);\n" ++
  "      if (leaked != 0) return 3;\n" ++
  "      if (r == 0) { rd_hi = step; break; }\n" ++
  "      rd_lo = step + 1; step = (step * 2 < rd) ? (step * 2) : rd;\n" ++
  "    }\n" ++
  "    while (rd_lo < rd_hi) {\n" ++
  "      uint64_t mid = (rd_lo + rd_hi) / 2;\n" ++
  "      uint64_t r = run_one(slab, slab_len, buf, len, mid, fl, &hits, &leaked);\n" ++
  "      if (leaked != 0) return 3;\n" ++
  "      if (r == 0) rd_hi = mid; else rd_lo = mid + 1;\n" ++
  "    }\n" ++
  "    uint64_t fl_lo = 1, fl_hi = fl; step = 1;\n" ++
  "    while (step < fl) {\n" ++
  "      uint64_t r = run_one(slab, slab_len, buf, len, rd, step, &hits, &leaked);\n" ++
  "      if (leaked != 0) return 3;\n" ++
  "      if (r == 0) { fl_hi = step; break; }\n" ++
  "      fl_lo = step + 1; step = (step * 2 < fl) ? (step * 2) : fl;\n" ++
  "    }\n" ++
  "    while (fl_lo < fl_hi) {\n" ++
  "      uint64_t mid = (fl_lo + fl_hi) / 2;\n" ++
  "      uint64_t r = run_one(slab, slab_len, buf, len, rd, mid, &hits, &leaked);\n" ++
  "      if (leaked != 0) return 3;\n" ++
  "      if (r == 0) fl_hi = mid; else fl_lo = mid + 1;\n" ++
  "    }\n" ++
  "    uint64_t r_tight = run_one(slab, slab_len, buf, len, rd_lo, fl_lo, &hits, &leaked);\n" ++
  "    if (r_tight != 0 || leaked != 0) return 4;\n" ++
  "    printf(\"%llu %llu\\n\", (unsigned long long)fl_lo, (unsigned long long)rd_lo);\n" ++
  "  } else if (strcmp(argv[1], \"scan\") == 0) {\n" ++
  "    memset(slab, 0, 2048); uint64_t t0 = now_ms();\n" ++
  "    uint64_t rt = (uint64_t)(uintptr_t)slab; lk_rt_init(rt);\n" ++
  "    if (lk_rt_add_region(rt, rt + 1600ULL, (uint64_t)slab_len - 1600ULL) == 0ULL) {\n" ++
  "      lk_rt_destroy(rt); free(slab); free(buf); return 5; }\n" ++
  "    uint64_t decls_ptr = 0, n_decls = 0;\n" ++
  "    uint32_t drc = lk_sf_v3o_decode_file(rt, (uint64_t)(uintptr_t)buf, (uint64_t)len,\n" ++
  "        (uint64_t)(uintptr_t)&decls_ptr, (uint64_t)(uintptr_t)&n_decls);\n" ++
  "    uint64_t fail_idx = 0, rc = (uint64_t)drc;\n" ++
  "    if (drc == 0u) {\n" ++
  "      uint64_t env_buf[8]; memset(env_buf, 0, sizeof(env_buf));\n" ++
  "      uint64_t st_buf[32]; memset(st_buf, 0, sizeof(st_buf));\n" ++
  "      uint64_t envp = (uint64_t)(uintptr_t)env_buf, stp = (uint64_t)(uintptr_t)st_buf;\n" ++
  "      lk_env_init(envp, 0u);\n" ++
  "      if (lk_tc_state_init(stp, rt, 0ULL, envp) == 0u) { rc = 15ULL; } else {\n" ++
  "        uint64_t bud = (rd << 32ULL) | (fl & 0xFFFFFFFFULL);\n" ++
  "        for (uint64_t i = 0; i < n_decls; i++) {\n" ++
  "          uint64_t d = 0; memcpy(&d, (const uint8_t *)(uintptr_t)decls_ptr + i * 8, 8);\n" ++
  "          uint32_t c = lk_sf_v3hf_check_decl_hooks(rt, 0ULL, stp, d, bud, 0ULL);\n" ++
  "          if (c != 0u) { rc = (uint64_t)c; fail_idx = i; break; }\n" ++
  "        }\n" ++
  "        lk_tc_state_destroy(stp);\n" ++
  "      }\n" ++
  "      lk_env_destroy(rt, envp);\n" ++
  "      lk_sf_v3_free_obj_array_rev(rt, decls_ptr, n_decls);\n" ++
  "    }\n" ++
  "    uint64_t leaked = 0; memcpy(&leaked, slab + 1576, sizeof(uint64_t));\n" ++
  "    lk_rt_destroy(rt); uint64_t t1 = now_ms();\n" ++
  "    printf(\"%llu %llu %llu %llu\\n\", (unsigned long long)rc,\n" ++
  "        (unsigned long long)fail_idx, (unsigned long long)leaked,\n" ++
  "        (unsigned long long)(t1 - t0));\n" ++
  "  } else { free(slab); free(buf); return 2; }\n" ++
  "  free(slab); free(buf); return 0;\n}\n"

private def findCc : IO String := do
  for cand in ["gcc", "clang", "cc"] do
    let out ← IO.Process.output { cmd := "which", args := #[cand] }
    if out.exitCode == 0 then return cand
  throw (IO.userError "No C compiler found")

private def runCmdChecked (label : String) (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{label} failed (rc={out.exitCode}):\n{out.stdout}\n{out.stderr}")
  return out.stdout

private def runNativeC (bin blobPath : System.FilePath) (slabMb rd fl : Nat) : IO RunRes := do
  let out ← runCmdChecked "PrintC run" bin.toString
    #["run", toString slabMb, toString rd, toString fl, blobPath.toString]
  let parts := out.trimAscii.toString.splitOn " "
  match parts.map String.toNat? with
  | [some rc, some hits, some leaked, some ms, some pk] =>
    return { rc, hits, leaked, elapsedMs := ms, peakKiB := pk }
  | _ => throw (IO.userError s!"Bad PrintC run output: {out}")

private def measureNativeHwm (bin blobPath : System.FilePath) (slabMb rd fl : Nat) :
    IO (Nat × Nat) := do
  let out ← runCmdChecked "PrintC hwm" bin.toString
    #["hwm", toString slabMb, toString rd, toString fl, blobPath.toString]
  let parts := out.trimAscii.toString.splitOn " "
  match parts.map String.toNat? with
  | [some flHwm, some rdHwm] => return (flHwm, rdHwm)
  | _ => throw (IO.userError s!"Bad PrintC hwm output: {out}")

private def scanNativeFirstFail (bin blobPath : System.FilePath) (slabMb rd fl : Nat)
    (units : Array DeclUnit) : IO (Option (Nat × DeclUnit × RunRes)) := do
  let out ← runCmdChecked "PrintC scan" bin.toString
    #["scan", toString slabMb, toString rd, toString fl, blobPath.toString]
  let parts := out.trimAscii.toString.splitOn " "
  match parts.map String.toNat? with
  | [some rc, some fIdx, some leaked, some ms] =>
    if rc == 0 then return none
    return some (fIdx, units[fIdx]?.getD .quotU,
      { rc, hits := 0, leaked, elapsedMs := ms, peakKiB := 0 })
  | _ => throw (IO.userError s!"Bad PrintC scan output: {out}")

private def decodeKernelErr : Nat → String
  | 0 => "OK" | 1 => "UNKNOWN_CONST" | 2 => "ALREADY_DECL" | 3 => "DECL_TYPE_MISMATCH"
  | 4 => "DUP_UNIV" | 5 => "FUNC_EXPECTED" | 6 => "TYPE_EXPECTED" | 7 => "DEF_TYPE_MISMATCH"
  | 8 => "EXPR_TYPE_MISMATCH" | 9 => "APP_TYPE_MISMATCH" | 10 => "INVALID_PROJ"
  | 11 => "THM_TYPE_NOT_PROP" | 12 => "OTHER_IND" | 13 => "OTHER_OR_GATE"
  | 14 => "FUEL" | 15 => "OOM" | 16 => "DEEP_REC" | 17 => "INTERRUPTED"
  | k => s!"ERR({k})"

/-! ## 4. Live Execution: Full 8,215-Decl Unlock, Bridge Closures, & Security Suite -/

private def runUnlockSuite (env : Environment) : IO Unit := do
  let privMods : Array Name :=
    #[ `LeanQbe.Claims.Core.Bitblast
     , `LeanQbe.T.Examples.Native.NativeBvSolveProc
     , `LeanQbe.T.Examples.Native.BvSolveInKernelBridge
     , `LeanQbeTest.T.BvSolveInKernelBridgeTest ]
  let privEnv ← loadPrivateEnv privMods

  -- `(label, target, slabMb, rd, fl, doHwm)` — ALL hard-fail `mustPass` closures!
  let unlockTargets : List (String × Name × Nat × Nat × Nat × Bool) :=
    [ ("BvSolveInKernelBridge.packWordsLE_shiftRight_zero",
        `LeanQbe.T.Examples.Native.BvSolveInKernelBridge.packWordsLE_shiftRight_zero,
        32, 128, 65536, true)
    , ("LeanQbe.T.RKind",
        `LeanQbe.T.RKind, 64, 128, 65536, true)
    , ("BvSolveInKernelBridge.packWordsLE_add_shiftLeft_eq_encodeBytes",
        `LeanQbe.T.Examples.Native.BvSolveInKernelBridge.packWordsLE_add_shiftLeft_eq_encodeBytes,
        128, 65, 121658, false)
    , ("Bitblast.parse_wordsToBytesLE",
        `LeanQbe.Claims.Core.Bitblast.parse_wordsToBytesLE, 128, 121, 117170, false)
    , ("Bitblast.unsat_of_verifyBVExprWith",
        `LeanQbe.Claims.Core.Bitblast.unsat_of_verifyBVExprWith, 256, 165, 1481047, false) ]

  -- Real `bvSolveBufUnit`-backed closures for full Stage-4 catalog + live pre-mutual prefix check.
  let brNs : Name := `LeanQbe.T.Examples.Native.BvSolveInKernelBridge
  let btNs : Name := `LeanQbeTest.T.BvSolveInKernelBridgeTest
  let stage4Targets : List (String × Name) :=
    [ ("BvSolveInKernelBridge.bvSolveBufPost_packed_of_evalNativeBinRc_eq_20",
        brNs ++ `bvSolveBufPost_packed_of_evalNativeBinRc_eq_20)
    , ("BvSolveInKernelBridge.unsat_of_evalNativeBinRc_eq_20_packed",
        brNs ++ `unsat_of_evalNativeBinRc_eq_20_packed)
    , ("BvSolveInKernelBridgeTest.wit_kissatUnsat_packed_zero_hyp",
        btNs ++ `wit_kissatUnsat_packed_zero_hyp)
    , ("BvSolveInKernelBridgeTest.wit_bv8DeMorgan_packed_zero_hyp",
        btNs ++ `wit_bv8DeMorgan_packed_zero_hyp) ]

  let v1Units ← IO.ofExcept (collectClosure env [``v3hf_ptt_eq_refl_succ])
  let (bsV1, _) ← IO.ofExcept (encodeUnitsToLksf v1Units false true)
  let fUnits ← IO.ofExcept (collectClosure env [``v3hf_ptt_false_elim_prop])
  let (bsFalseV2, _) ← IO.ofExcept (encodeUnitsToLksf fUnits true true)
  let mUnits := v1Units.map fun u =>
    match u with | .thmU tv => .thmU { tv with value := .mdata {} tv.value } | o => o
  let (bsMdRaw, _) ← IO.ofExcept (encodeUnitsToLksf mUnits true false)
  let advCases ← buildAdversarialPayloads privEnv
  let secCases := advCases ++ [("raw_mdata_rejected", bsMdRaw, some 13)]
  let bsKissat : ByteArray := ⟨bs_kissat.toArray⟩

  IO.println "=== SUITE 1: PrintC -O2 HIGH-FUEL 8,215-DECL UNLOCK + SECURITY ==="
  let cc ← findCc
  let cSrc ← match PrintC.ppTModule v3hfKissatMod with
    | .ok s => pure s | .error e => throw (IO.userError s!"PrintC.ppTModule failed: {e}")
  let hSrc ← match PrintC.ppTHeader v3hfKissatMod with
    | .ok s => pure s | .error e => throw (IO.userError s!"PrintC.ppTHeader failed: {e}")
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "v3hf.h") hSrc
    IO.FS.writeFile (dir / "v3hf.c") cSrc
    IO.FS.writeFile (dir / "driver.c") cDriverSrc
    let bin := dir / "v3hf_bench"
    let _ ← runCmdChecked "PrintC -O2 build" cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "v3hf.c").toString, (dir / "driver.c").toString, "-o", bin.toString ]
    IO.println "  [PrintC -O2] compiled v3hf.c + driver.c with 0 warnings"

    let pV1 := dir / "v1.lksf"; IO.FS.writeBinFile pV1 bsV1
    let rV1 ← runNativeC bin pV1 4 0 0
    if rV1.rc != 0 || rV1.leaked != 0 then throw (IO.userError s!"LKSF v1 failed: {rV1.rc}")
    let pF2 := dir / "f2.lks2"; IO.FS.writeBinFile pF2 bsFalseV2
    let rF2 ← runNativeC bin pF2 4 0 0
    if rF2.rc != 0 || rF2.leaked != 0 then throw (IO.userError s!"LKSF v2 False failed: {rF2.rc}")

    let pKis := dir / "bs_kissat.lksf"; IO.FS.writeBinFile pKis bsKissat
    for (tag, rd, fl) in [("def(128,256)", 0, 0), ("hi(128,16M)", 128, 16777216),
        ("max(512,0x3FFFFFFF)", 512, 1073741823)] do
      let rK ← runNativeC bin pKis 4 rd fl
      IO.println s!"  [PrintC bs_kissat {tag}] rc={rK.rc} hits={rK.hits} \
        leaked={rK.leaked} {rK.elapsedMs}ms"
      if rK.rc != 0 || rK.hits != 1 || rK.leaked != 0 then
        throw (IO.userError s!"bs_kissat {tag} failed: rc={rK.rc} h={rK.hits} l={rK.leaked}")

    for (nm, bs, expRc?) in secCases do
      let p := dir / s!"sec_{nm}.lks2"; IO.FS.writeBinFile p bs
      for (tag, rd, fl) in [("def", 0, 0), ("hi16M", 128, 16777216), ("max", 512, 1073741823)] do
        let r ← runNativeC bin p 4 rd fl
        if r.rc == 0 || r.hits != 0 || r.leaked != 0 then
          throw (IO.userError s!"PrintC sec {nm} ({tag}) failed: rc={r.rc} h={r.hits} l={r.leaked}")
        if let some exp := expRc? then
          if r.rc != exp then
            throw (IO.userError s!"PrintC sec {nm} ({tag}) expected rc={exp}, got {r.rc}")
    IO.println s!"  [PrintC sec] all {secCases.length} adversarial exploits rejected (def/16M/max)"

    let mut cache : DepsCache := {}
    let mut idxC : Nat := 0
    for (lbl, tgt, slabMb, rd, fl, doHwm) in unlockTargets do
      let (units, cache') ← IO.ofExcept (collectClosureCached privEnv cache [tgt])
      cache := cache'
      let (bs, encSt) ← IO.ofExcept (encodeUnitsToLksf units true true)
      let p := dir / s!"unlock_{idxC}.lks2"; idxC := idxC + 1
      IO.FS.writeBinFile p bs
      let r ← runNativeC bin p slabMb rd fl
      if r.rc != 0 || r.leaked != 0 then
        let scanInfo ← scanNativeFirstFail bin p slabMb rd fl units
        let extra := match scanInfo with
          | none => "scan=0"
          | some (fi, fu, fr) => s!"first_fail=[{fi}/{units.size}] {fu.repName} rc={fr.rc}"
        throw (IO.userError s!"Required unlock {lbl} failed: rc={r.rc}({decodeKernelErr r.rc}) \
          leaked={r.leaked} {extra}")
      if doHwm then
        let (flHwm, rdHwm) ← measureNativeHwm bin p slabMb rd fl
        IO.println s!"  [PrintC PASS] {lbl}: decls={units.size} exprs={encSt.exprs.size} \
          bytes={bs.size} rc=0 leaked=0 peakKiB={r.peakKiB} \
          hwm=(fuel={flHwm}, rec_depth={rdHwm}) {r.elapsedMs}ms"
      else
        IO.println s!"  [PrintC PASS] {lbl}: decls={units.size} exprs={encSt.exprs.size} \
          bytes={bs.size} rc=0 leaked=0 peakKiB={r.peakKiB} \
          budget=(fuel={fl}, rec_depth={rd}) {r.elapsedMs}ms"
        if lbl == "Bitblast.unsat_of_verifyBVExprWith" then
          if units.size != 8215 then
            throw (IO.userError
              s!"Expected 8215 decls for unsat_of_verifyBVExprWith, got {units.size}")
          for mi in [5570, 5712, 6594, 6625, 7289, 8122] do
            if let some u := units[mi]? then
              IO.println s!"    MILESTONE[{mi}] = {u.repName} ({u.kindTag})"

    IO.println "=== SUITE 2: REAL BVSOLVE / BV_DECIDE_QBE STAGE-4 BLOCKER VERIFICATION ==="
    let mut s4Idx : Nat := 0
    for (lbl, tgt) in stage4Targets do
      let resNm ← IO.ofExcept (resolveName privEnv tgt)
      let (units, cache') ← IO.ofExcept (collectClosureCached privEnv cache [resNm])
      cache := cache'
      let cat := analyzeCatalog units
      if !cat.nonSafe.isEmpty then
        throw (IO.userError s!"Unexpected non-safe decls in {lbl}: {cat.nonSafe.toList}")
      if cat.axioms.any (fun a => a != `propext && a != `Classical.choice && a != `Quot.sound) then
        throw (IO.userError s!"Non-std3 axioms in {lbl}: {cat.axioms.toList}")
      if cat.mutInds.size != 5 then
        throw (IO.userError s!"Expected 5 mutual inductives in {lbl}, got {cat.mutInds.size}")
      if cat.bigInds.isEmpty then
        throw (IO.userError s!"Expected >= 1 large-ctor inductive (OpCode) in {lbl}")
      let (firstBigIdx, firstBigNm, _) := cat.bigInds[0]!
      let (firstMutIdx, _, _, _, _) := cat.mutInds[0]!
      let firstBlkIdx := min firstBigIdx firstMutIdx
      let firstBlkNm := if firstBigIdx <= firstMutIdx then firstBigNm else cat.mutInds[0]!.2.1
      let preUnits := units.extract 0 firstBlkIdx
      let (bsPre, _) ← IO.ofExcept (encodeUnitsToLksf preUnits true true)
      let pPre := dir / s!"s4_pre_{s4Idx}.lks2"
      IO.FS.writeBinFile pPre bsPre
      let rPre ← runNativeC bin pPre 128 128 262144
      if rPre.rc != 0 || rPre.leaked != 0 then
        throw (IO.userError s!"Stage-4 pre-blocker prefix of {lbl} ({preUnits.size}d) failed: \
          rc={rPre.rc}({decodeKernelErr rPre.rc}) leaked={rPre.leaked}")
      let incUnits := units.extract 0 (firstBlkIdx + 1)
      let (bsInc, _) ← IO.ofExcept (encodeUnitsToLksf incUnits true true)
      let pInc := dir / s!"s4_inc_{s4Idx}.lks2"; s4Idx := s4Idx + 1
      IO.FS.writeBinFile pInc bsInc
      match ← scanNativeFirstFail bin pInc 128 128 262144 incUnits with
      | none =>
        throw (IO.userError s!"Expected Stage-4 blocker {firstBlkNm} to fail scan on {lbl}")
      | some (fi, fu, fr) =>
        if fi != firstBlkIdx || fr.leaked != 0 then
          throw (IO.userError s!"Unexpected scan fail on {lbl}: idx={fi} (exp {firstBlkIdx}) \
            decl={fu.repName} rc={fr.rc} leaked={fr.leaked}")
        IO.println s!"  [STAGE4 {lbl}] total={units.size}d pre_pass={preUnits.size}d(rc=0,l=0) \
          first_blocker=[{fi}] {fu.repName}({fu.kindTag},rc={fr.rc}/{decodeKernelErr fr.rc},l=0) \
          bigInds={cat.bigInds.size} mutInds={cat.mutInds.size} nestInds={cat.nestInds.toList}"
        for (bi, bnm, bdesc) in cat.bigInds do
          IO.println s!"    BIG_IND[{bi}]: {bnm}({bdesc})"
        for (mi, _, _, _, desc) in cat.mutInds do
          IO.println s!"    MUTUAL[{mi}]: {desc}"
  IO.println "SF_E6_S3N_FULL_8215_UNLOCK_DONE"

#eval show CoreM Unit from do
  runUnlockSuite ((← getEnv).setExporting false)

end

end LeanQbeTest.T.Lk4fSfV3Full8215UnlockTest
