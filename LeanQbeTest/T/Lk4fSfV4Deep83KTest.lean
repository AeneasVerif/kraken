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
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import Lean
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness

/-!
# Stage-4 Deep-DAG 83K Live Verification Suite (`S4-A2`, `Lk4fSfV4Deep83KTest`)

100% standalone live verification (`0` `public import`s, `0` ISA imports) of `KernelV4Deep`
via `PrintC -std=c99 -O2 -Wall -Wextra -Werror` (`0` warnings):

1. **`bs_kissat` Mode-V + NativeBin UNSAT 20:** default `(128, 256)` and deep-probe
   `(4096, 0x3FFFFFFF)` budgets (`rc = 0, hits = 1, leaked = 0`).
2. **Deep-DAG Positive & Adversarial Exploits (`M = 0`, `O(|DAG|)` memoization, `<= std3`):**
   - Clean depth-600 and depth-1200 `let`-chains and clean `2^600`-path diamond DAG pass
     (`rc = 0, leaked = 0`).
   - Adversarial raw `.mdata` (depth `0`), deep `.mdata` (depth `600`, `1200`), `2^600`-path
     diamond-DAG `.mdata` at depth `600`, unsafe `opaque`, custom non-`std3` axiom, negative
     2-type mutual, duplicate cross-ctor mutual, and unsafe mutual ALL rejected
     (`rc != 0, hits = 0, leaked = 0`).
3. **Real Deep Closures Past `KernelV4`'s `512`-Depth Frontier (`rc = 0, leaked = 0`):**
   - `#6,022` `kissat_congruence_forward_subsume_body` (`valDepth = 551`).
   - `#16,176` `ff_exit_defrag` (`valDepth = 1,083` — deepest value across all `83,009` decls).
   - `#65,144` `evEntryTernSlice_eq` (`tyDepth = 584` — deepest type across all `83,009` decls).
4. **Continuous `BvSolveInKernelBridge` Prefix (`0 .. 8,803 / 83,009`, `rc = 0, leaked = 0`):**
   - Clears `8,803` consecutive declarations from an empty environment (all `Init`/`Std`/`LeanQbe`
     core, all `25/25` Stage-4 inductives, `#6,022` `valDepth = 551`, and every Kissat C0 source
     definition and spec up to `kissatModule_checkAcyclicTrie`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV4Deep83KTest

open Lean
open LeanQbe.T
open LeanQbe.T.Native.NatBytes
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness

-- Strict architecture-isolation guard: 0 ISA imports!
#eval show CoreM Unit from do
  let mods := (← getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk4fSfV4Deep83KTest leaked arch imports: {arch.toList}"

meta section

private def lkSfV1Magic : Nat := 0x46534B4C
private def lkSfV2Magic : Nat := 0x32534B4C

private def pushU8 (bs : ByteArray) (v : Nat) : ByteArray := bs.push (UInt8.ofNat (v &&& 0xFF))
private def pushU32LE (bs : ByteArray) (v : Nat) : ByteArray :=
  bs.push (UInt8.ofNat (v &&& 0xFF))
    |>.push (UInt8.ofNat ((v >>> 8) &&& 0xFF))
    |>.push (UInt8.ofNat ((v >>> 16) &&& 0xFF))
    |>.push (UInt8.ofNat ((v >>> 24) &&& 0xFF))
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

-- `IO.Ref`-backed encoder guarantees refcount-1 in-place mutation even in `#eval`.
private structure LksfEncRefs where
  nameBuf : IO.Ref ByteArray
  numNames : IO.Ref Nat
  nameMap : IO.Ref (Std.HashMap Name Nat)
  levelBuf : IO.Ref ByteArray
  numLevels : IO.Ref Nat
  levelMap : IO.Ref (Std.HashMap Level Nat)
  exprBuf : IO.Ref ByteArray
  numExprs : IO.Ref Nat
  exprMemo : IO.Ref (Std.HashMap ExprStructEq Nat)

private def mkLksfEncRefs : IO LksfEncRefs := do
  return { nameBuf := ← IO.mkRef (ByteArray.emptyWithCapacity 65536)
         , numNames := ← IO.mkRef 0
         , nameMap := ← IO.mkRef {}
         , levelBuf := ← IO.mkRef (ByteArray.emptyWithCapacity 4096)
         , numLevels := ← IO.mkRef 0
         , levelMap := ← IO.mkRef {}
         , exprBuf := ← IO.mkRef (ByteArray.emptyWithCapacity 1048576)
         , numExprs := ← IO.mkRef 0
         , exprMemo := ← IO.mkRef {} }

private partial def internName (st : LksfEncRefs) (n : Name) : IO Nat := do
  if let some idx ← st.nameMap.modifyGet fun m => (m[n]?, m) then return idx
  match n with
  | .anonymous => st.nameBuf.modify fun b => pushU8 b 0
  | .str pre s =>
    let pi ← internName st pre
    st.nameBuf.modify fun b => pushStrBytes (pushU32LE (pushU8 b 1) pi) s
  | .num pre k =>
    let pi ← internName st pre
    st.nameBuf.modify fun b => pushU64LE (pushU32LE (pushU8 b 2) pi) k
  let idx ← st.numNames.modifyGet fun c => (c, c + 1)
  st.nameMap.modify (·.insert n idx)
  return idx

private partial def internLevel (st : LksfEncRefs) (lv : Level) : IO Nat := do
  if let some idx ← st.levelMap.modifyGet fun m => (m[lv]?, m) then return idx
  match lv with
  | .zero => st.levelBuf.modify fun b => pushU8 b 0
  | .succ u =>
    let ui ← internLevel st u
    st.levelBuf.modify fun b => pushU32LE (pushU8 b 1) ui
  | .max a b =>
    let ai ← internLevel st a; let bi ← internLevel st b
    st.levelBuf.modify fun buf => pushU32LE (pushU32LE (pushU8 buf 2) ai) bi
  | .imax a b =>
    let ai ← internLevel st a; let bi ← internLevel st b
    st.levelBuf.modify fun buf => pushU32LE (pushU32LE (pushU8 buf 3) ai) bi
  | .param pnm =>
    let ni ← internName st pnm
    st.levelBuf.modify fun buf => pushU32LE (pushU8 buf 4) ni
  | .mvar _ => throw (IO.userError "LKSF encoder encountered Level.mvar")
  let idx ← st.numLevels.modifyGet fun c => (c, c + 1)
  st.levelMap.modify (·.insert lv idx)
  return idx

private def emitExpr (st : LksfEncRefs) (emit : ByteArray → ByteArray) : IO Nat := do
  let idx ← st.numExprs.modifyGet fun c => (c, c + 1)
  st.exprBuf.modify emit
  return idx

private partial def internExpr (st : LksfEncRefs) (stripMData : Bool) (e : Expr) : IO Nat := do
  if stripMData then
    if let .mdata _ inner := e then return ← internExpr st true inner
  let se : ExprStructEq := ⟨e⟩
  if let some idx ← st.exprMemo.modifyGet fun m => (m[se]?, m) then return idx
  let idx ← match e with
    | .bvar i => emitExpr st fun b => pushU64LE (pushU8 b 0) i
    | .sort u =>
      let ui ← internLevel st u
      emitExpr st fun b => pushU32LE (pushU8 b 3) ui
    | .const nm ls =>
      let ni ← internName st nm; let lis ← ls.mapM (internLevel st)
      emitExpr st fun b => pushIdxList (pushU32LE (pushU8 b 4) ni) lis
    | .app f a =>
      let fi ← internExpr st stripMData f; let ai ← internExpr st stripMData a
      emitExpr st fun b => pushU32LE (pushU32LE (pushU8 b 5) fi) ai
    | .lam nm ty bd bi =>
      let ni ← internName st nm; let ti ← internExpr st stripMData ty
      let bdi ← internExpr st stripMData bd; let biN := encodeBinderInfo bi
      emitExpr st fun b =>
        pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU8 b 6) ni) ti) bdi) biN
    | .forallE nm ty bd bi =>
      let ni ← internName st nm; let ti ← internExpr st stripMData ty
      let bdi ← internExpr st stripMData bd; let biN := encodeBinderInfo bi
      emitExpr st fun b =>
        pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU8 b 7) ni) ti) bdi) biN
    | .letE nm ty val bd nd =>
      let ni ← internName st nm; let ti ← internExpr st stripMData ty
      let vi ← internExpr st stripMData val; let bdi ← internExpr st stripMData bd
      let ndN := if nd then 1 else 0
      emitExpr st fun b =>
        pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU32LE (pushU8 b 8) ni) ti) vi) bdi) ndN
    | .lit (.natVal v) =>
      if v < 2 ^ 64 then emitExpr st fun b => pushU64LE (pushU8 b 9) v
      else
        let ls := natToLimbs64 v
        emitExpr st fun b => ls.foldl pushU64LE (pushU32LE (pushU8 b 12) ls.length)
    | .lit (.strVal s) => emitExpr st fun b => pushStrBytes (pushU8 b 10) s
    | .proj nm fidx s =>
      let ni ← internName st nm; let si ← internExpr st stripMData s
      emitExpr st fun b => pushU32LE (pushU64LE (pushU32LE (pushU8 b 11) ni) fidx) si
    | .mdata _ inner =>
      let ei ← internExpr st stripMData inner
      emitExpr st fun b => pushU32LE (pushU8 b 13) ei
    | .fvar _ => throw (IO.userError "LKSF encoder encountered Expr.fvar")
    | .mvar _ => throw (IO.userError "LKSF encoder encountered Expr.mvar")
  st.exprMemo.modify (·.insert se idx)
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

private partial def canonicalUnitKey (env : Environment) (nm : Name) : IO (Name × DeclUnit) := do
  let some ci := env.find? nm | throw (IO.userError s!"Missing constant: {nm}")
  match ci with
  | .defnInfo v =>
    if v.all.length > 1 && v.safety != .safe then
      let vs ← v.all.mapM fun n => do
        match env.find? n with
        | some (.defnInfo dv) => pure dv | _ => throw (IO.userError s!"Missing {n}")
      return (v.all.head!, .mutualDefU vs)
    else return (v.name, .defnU v)
  | .thmInfo v => return (v.name, .thmU v)
  | .opaqueInfo v => return (v.name, .opaqueU v)
  | .quotInfo _ => return (`Quot, .quotU)
  | .ctorInfo cv => canonicalUnitKey env cv.induct
  | .recInfo rv =>
    let some rep := rv.all.head? | throw (IO.userError s!"Empty rec.all: {nm}")
    canonicalUnitKey env rep
  | .inductInfo iv =>
    let ts ← iv.all.mapM fun indNm => do
      let some (.inductInfo iv') := env.find? indNm | throw (IO.userError s!"Missing ind {indNm}")
      let cs ← iv'.ctors.mapM fun cNm => do
        let some (.ctorInfo cv) := env.find? cNm | throw (IO.userError s!"Missing ctor {cNm}")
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

private abbrev DepsCacheRef := IO.Ref (Std.HashMap Name (Name × DeclUnit × Array Name))

private partial def walkClosureIO (env : Environment) (cacheRef : DepsCacheRef)
    (colorRef : IO.Ref (Std.HashMap Name UInt8)) (orderRef : IO.Ref (Array DeclUnit))
    (nm : Name) : IO Unit := do
  if (← colorRef.modifyGet fun m => (m.contains nm, m)) then return ()
  let (key, unit, deps) ←
    match (← cacheRef.modifyGet fun m => (m[nm]?, m)) with
    | some entry => pure entry
    | none =>
      let (k, u) ← canonicalUnitKey env nm
      let ds ← match (← cacheRef.modifyGet fun m => (m[k]?, m)) with
        | some (_, _, ds0) => pure ds0
        | none => pure (unitDeps u)
      let entry := (k, u, ds)
      cacheRef.modify fun m => (m.insert nm entry).insert k entry
      pure entry
  if (← colorRef.modifyGet fun m => (m.contains key, m)) then return ()
  colorRef.modify (·.insert key 1)
  for dep in deps do walkClosureIO env cacheRef colorRef orderRef dep
  colorRef.modify (·.insert key 2)
  orderRef.modify (·.push unit)

private def collectClosureIO (env : Environment) (cacheRef : DepsCacheRef)
    (targets : List Name) : IO (Array DeclUnit) := do
  let colorRef ← IO.mkRef {}
  let orderRef ← IO.mkRef #[]
  for t in targets do walkClosureIO env cacheRef colorRef orderRef t
  orderRef.get

private def encodeCVal (st : LksfEncRefs) (name : Name) (lparams : List Name) (type : Expr)
    (stripMData : Bool) : IO ByteArray := do
  let ni ← internName st name; let lpis ← lparams.mapM (internName st)
  let ti ← internExpr st stripMData type
  return pushU32LE (pushIdxList (pushU32LE ByteArray.empty ni) lpis) ti

private def encodeHints : ReducibilityHints → Nat × Nat
  | .opaque => (0, 0) | .abbrev => (1, 0) | .regular h => (2, h.toNat)

private def encodeSafety : DefinitionSafety → Nat
  | .unsafe => 0 | .safe => 1 | .partial => 2

private def encodeDeclUnit (st : LksfEncRefs) (v2 : Bool) (stripMData : Bool) (u : DeclUnit) :
    IO ByteArray := do
  match u with
  | .axU nm lps ty iu =>
    let cv ← encodeCVal st nm lps ty stripMData
    return pushU8 ((pushU8 ByteArray.empty 0) ++ cv) (if iu then 1 else 0)
  | .defnU v =>
    let cv ← encodeCVal st v.name v.levelParams v.type stripMData
    let vi ← internExpr st stripMData v.value
    let (hk, hh) := encodeHints v.hints
    return pushU8 (pushU32LE (pushU8 (pushU32LE ((pushU8 ByteArray.empty 1) ++ cv) vi) hk) hh)
      (encodeSafety v.safety)
  | .thmU v =>
    let cv ← encodeCVal st v.name v.levelParams v.type stripMData
    let vi ← internExpr st stripMData v.value
    return pushU32LE ((pushU8 ByteArray.empty 2) ++ cv) vi
  | .opaqueU v =>
    let cv ← encodeCVal st v.name v.levelParams v.type stripMData
    let vi ← internExpr st stripMData v.value
    return pushU8 (pushU32LE ((pushU8 ByteArray.empty 3) ++ cv) vi) (if v.isUnsafe then 1 else 0)
  | .quotU => return pushU8 ByteArray.empty 4
  | .mutualDefU vs =>
    let mut bs := pushU32LE (pushU8 ByteArray.empty 5) vs.length
    for v in vs do
      let cv ← encodeCVal st v.name v.levelParams v.type stripMData
      let vi ← internExpr st stripMData v.value
      let (hk, hh) := encodeHints v.hints
      bs := pushU8 (pushU32LE (pushU8 (pushU32LE (bs ++ cv) vi) hk) hh) (encodeSafety v.safety)
    return bs
  | .inductU lparams numParams isUnsafe ts =>
    let lpis ← lparams.mapM (internName st)
    let mut bs := pushU32LE
      (pushU8 (pushU64LE (pushIdxList (pushU8 ByteArray.empty 6) lpis) numParams)
        (if isUnsafe then 1 else 0)) ts.length
    for (iv, cs) in ts do
      let ni ← internName st iv.name; let ti ← internExpr st stripMData iv.type
      bs := pushU32LE (pushU32LE bs ni) ti
      if v2 then bs := pushU8 bs (encodeIndFlags iv)
      bs := pushU32LE bs cs.length
      for c in cs do
        let cni ← internName st c.name; let cti ← internExpr st stripMData c.type
        bs := pushU32LE (pushU32LE bs cni) cti
    return bs

private structure EncMeta where
  numNames : Nat
  numLevels : Nat
  numExprs : Nat
  totalBytes : Nat

private def writeUnitsToLksf (path : System.FilePath) (units : Array DeclUnit)
    (v2 : Bool := true) (stripMData : Bool := true) : IO EncMeta := do
  let st ← mkLksfEncRefs
  let declBufRef ← IO.mkRef (ByteArray.emptyWithCapacity 65536)
  for u in units do
    let db ← encodeDeclUnit st v2 stripMData u
    declBufRef.modify (· ++ db)
  let nb ← st.nameBuf.swap ByteArray.empty
  let lb ← st.levelBuf.swap ByteArray.empty
  let eb ← st.exprBuf.swap ByteArray.empty
  let dbs ← declBufRef.swap ByteArray.empty
  let nn ← st.numNames.get; let nl ← st.numLevels.get; let ne ← st.numExprs.get
  let mut hdr := ByteArray.emptyWithCapacity 20
  hdr := pushU32LE hdr (if v2 then lkSfV2Magic else lkSfV1Magic)
  hdr := pushU32LE hdr nn
  hdr := pushU32LE hdr nl
  hdr := pushU32LE hdr ne
  hdr := pushU32LE hdr units.size
  let h ← IO.FS.Handle.mk path .write
  h.write hdr; h.write nb; h.write lb; h.write eb; h.write dbs; h.flush
  return { numNames := nn, numLevels := nl, numExprs := ne
         , totalBytes := 20 + nb.size + lb.size + eb.size + dbs.size }

private def loadPrivateEnv (mods : Array Name) : IO Environment := do
  let sp ← searchPathRef.get
  if sp.isEmpty then initSearchPath (← findSysroot)
  let imps := mods.map fun m =>
    { module := m, importAll := true, isExported := true, isMeta := false }
  return (← importModules imps {} (level := .private)).setExporting false

private def mkDeepLetChain (depth : Nat) (leaf : Expr) : Expr :=
  let pTrue := Expr.const `True []; let pTrueIntro := Expr.const `True.intro []
  let rec go (k : Nat) (acc : Expr) : Expr :=
    match k with | 0 => acc | k' + 1 => go k' (.letE `x pTrue pTrueIntro acc false)
  go depth leaf

private def mkDiamondDag (depth : Nat) (leaf : Expr) : Expr :=
  let pTrue := Expr.const `True []
  let rec go (k : Nat) (acc : Expr) : Expr :=
    match k with | 0 => acc | k' + 1 => go k' (.app (.lam `x pTrue acc .default) acc)
  go depth leaf

private def mkTestTypeSpec (nm : Name) (ty : Expr) (ctors : List (Name × Expr))
    (all : List Name) : InductiveVal × List ConstructorVal :=
  let iv : InductiveVal :=
    { name := nm, levelParams := [], type := ty, numParams := 0, numIndices := 0
    , all := all, ctors := ctors.map Prod.fst, numNested := 0, isRec := true
    , isUnsafe := false, isImpredicative := false, isK := false
    , hasProjections := false, hasEta := false, hasLargeElim := true }
  let cvs : List ConstructorVal := ctors.mapIdx fun idx (cnm, cty) =>
    { name := cnm, levelParams := [], type := cty, induct := nm, cidx := idx
    , numParams := 0, numFields := 0, isUnsafe := false }
  (iv, cvs)

private structure RunRes where
  rc : Nat
  hits : Nat
  leaked : Nat
  elapsedMs : Nat
  peakKiB : Nat

private structure ProbeRes where
  rc : Nat
  checked : Nat
  total : Nat
  leaked : Nat
  elapsedMs : Nat
  peakKiB : Nat
  timedOut : Nat

private def v4dKissatMod : LeanQbe.T.Module :=
  let roEntry : NativeBinTableEntry :=
    { roNameSym := "lk_sf_v4d_ro_bv_solve"
    , triggerName := "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"
    , fnSym := "bv_solve_bytes_buf"
    , maxWorkCap := 262144
    , outLen := 0 }
  { fns := lkSfV4DeepFullMod.fns ++ bvSolveBufUnit.mod.fns
  , externs := []
  , exits := []
  , rodata := mkLkSfV2NativeBinRodataDefs "lk_sf_native_bin_table" [roEntry] mv_kissat }

private def cDriverSrc : String :=
  "#define _POSIX_C_SOURCE 200809L\n" ++
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  "#include <string.h>\n#include <time.h>\n#include \"v4d.h\"\n\n" ++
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
  "    rc = lk_sf_v4d_check_single_file_std3(\n" ++
  "        (uint64_t)(uintptr_t)slab, (uint64_t)slab_len,\n" ++
  "        (uint64_t)(uintptr_t)buf, (uint64_t)len, (uint64_t)(uintptr_t)&hits);\n" ++
  "  } else {\n" ++
  "    uint64_t bud = (rd << 32ULL) | (fl & 0xFFFFFFFFULL);\n" ++
  "    rc = lk_sf_v4d_check_single_file_std3_budget(\n" ++
  "        (uint64_t)(uintptr_t)slab, (uint64_t)slab_len,\n" ++
  "        (uint64_t)(uintptr_t)buf, (uint64_t)len, (uint64_t)(uintptr_t)&hits, bud);\n" ++
  "  }\n" ++
  "  uint64_t leaked = 0; memcpy(&leaked, slab + 1576, sizeof(uint64_t));\n" ++
  "  *out_hits = hits; *out_leaked = leaked; return rc;\n}\n\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc < 6) return 2;\n" ++
  "  size_t slab_len = (size_t)strtoull(argv[2], NULL, 10) * 1024ULL * 1024ULL;\n" ++
  "  uint64_t rd = strtoull(argv[3], NULL, 10); uint64_t fl = strtoull(argv[4], NULL, 10);\n" ++
  "  if (strcmp(argv[1], \"run\") == 0) {\n" ++
  "    size_t len = 0; uint8_t *buf = read_all(argv[5], &len);\n" ++
  "    uint8_t *slab = (uint8_t *)calloc(1, slab_len); if (!slab) { free(buf); return 2; }\n" ++
  "    uint64_t hits = 0, leaked = 0, t0 = now_ms();\n" ++
  "    uint64_t rc = run_one(slab, slab_len, buf, len, rd, fl, &hits, &leaked);\n" ++
  "    uint64_t t1 = now_ms(); uint64_t pk = measure_peak_kib(slab, slab_len);\n" ++
  "    printf(\"%llu %llu %llu %llu %llu\\n\", (unsigned long long)rc,\n" ++
  "        (unsigned long long)hits, (unsigned long long)leaked,\n" ++
  "        (unsigned long long)(t1 - t0), (unsigned long long)pk);\n" ++
  "    free(slab); free(buf); return 0;\n" ++
  "  } else if (strcmp(argv[1], \"probe\") == 0 && argc >= 7) {\n" ++
  "    uint64_t max_ms = strtoull(argv[5], NULL, 10) * 1000ULL;\n" ++
  "    size_t len = 0; uint8_t *buf = read_all(argv[6], &len);\n" ++
  "    uint8_t *slab = (uint8_t *)calloc(1, slab_len); if (!slab) { free(buf); return 2; }\n" ++
  "    uint64_t t0 = now_ms();\n" ++
  "    uint64_t rt = (uint64_t)(uintptr_t)slab; lk_rt_init(rt);\n" ++
  "    if (lk_rt_add_region(rt, rt + 1600ULL, (uint64_t)slab_len - 1600ULL) == 0ULL) {\n" ++
  "      lk_rt_destroy(rt); free(slab); free(buf); return 5; }\n" ++
  "    uint64_t decls_ptr = 0, n_decls = 0;\n" ++
  "    uint32_t drc = lk_sf_v4_decode_file(rt, (uint64_t)(uintptr_t)buf, (uint64_t)len,\n" ++
  "        (uint64_t)(uintptr_t)&decls_ptr, (uint64_t)(uintptr_t)&n_decls);\n" ++
  "    uint64_t checked = 0, rc = (uint64_t)drc, timed_out = 0;\n" ++
  "    if (drc == 0u) {\n" ++
  "      uint64_t env_buf[8]; memset(env_buf, 0, sizeof(env_buf));\n" ++
  "      uint64_t st_buf[32]; memset(st_buf, 0, sizeof(st_buf));\n" ++
  "      uint64_t envp = (uint64_t)(uintptr_t)env_buf, stp = (uint64_t)(uintptr_t)st_buf;\n" ++
  "      lk_env_init(envp, 0u);\n" ++
  "      if (lk_tc_state_init(stp, rt, 0ULL, envp) == 0u) { rc = 15ULL; } else {\n" ++
  "        uint64_t bud = (rd << 32ULL) | (fl & 0xFFFFFFFFULL);\n" ++
  "        for (uint64_t i = 0; i < n_decls; i++) {\n" ++
  "          if (max_ms > 0ULL && (i & 63ULL) == 0ULL && (now_ms() - t0) >= max_ms) {\n" ++
  "            timed_out = 1ULL; break;\n" ++
  "          }\n" ++
  "          uint64_t d = 0; memcpy(&d, (const uint8_t *)(uintptr_t)decls_ptr + i * 8, 8);\n" ++
  "          uint32_t c = lk_sf_v4d_check_decl_hooks(rt, 0ULL, stp, d, bud, 0ULL);\n" ++
  "          if (c != 0u) { rc = (uint64_t)c; break; }\n" ++
  "          checked = i + 1ULL;\n" ++
  "        }\n" ++
  "        lk_tc_state_destroy(stp);\n" ++
  "      }\n" ++
  "      lk_env_destroy(rt, envp);\n" ++
  "      lk_sf_v3_free_obj_array_rev(rt, decls_ptr, n_decls);\n" ++
  "    }\n" ++
  "    uint64_t leaked = 0; memcpy(&leaked, slab + 1576, sizeof(uint64_t));\n" ++
  "    lk_rt_destroy(rt); uint64_t t1 = now_ms();\n" ++
  "    uint64_t pk = measure_peak_kib(slab, slab_len);\n" ++
  "    printf(\"%llu %llu %llu %llu %llu %llu %llu\\n\", (unsigned long long)rc,\n" ++
  "        (unsigned long long)checked, (unsigned long long)n_decls,\n" ++
  "        (unsigned long long)leaked, (unsigned long long)(t1 - t0),\n" ++
  "        (unsigned long long)pk, (unsigned long long)timed_out);\n" ++
  "    free(slab); free(buf); return 0;\n" ++
  "  }\n  return 2;\n}\n"

private def findCc : IO String := do
  for cand in ["gcc", "clang", "cc"] do
    let out ← IO.Process.output { cmd := "which", args := #[cand] }
    if out.exitCode == 0 then return cand
  throw (IO.userError "No C compiler found")

private def runCmdChecked (label : String) (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{label} failed (exit {out.exitCode}):\n{out.stdout}\n{out.stderr}")
  return out.stdout.trimAscii.toString

private def runNativeC (bin blobPath : System.FilePath) (slabMb rd fl : Nat) : IO RunRes := do
  let s ← runCmdChecked s!"run {blobPath}" bin.toString
    #["run", toString slabMb, toString rd, toString fl, blobPath.toString]
  let ps := s.splitOn " "
  if ps.length != 5 then throw (IO.userError s!"Bad run output: {s}")
  let n (i : Nat) := (ps[i]!).toNat!
  return { rc := n 0, hits := n 1, leaked := n 2, elapsedMs := n 3, peakKiB := n 4 }

private def probeNativeC (bin blobPath : System.FilePath) (slabMb rd fl maxSecs : Nat) :
    IO ProbeRes := do
  let s ← runCmdChecked s!"probe {blobPath}" bin.toString
    #["probe", toString slabMb, toString rd, toString fl, toString maxSecs, blobPath.toString]
  let ps := s.splitOn " "
  if ps.length != 7 then throw (IO.userError s!"Bad probe output: {s}")
  let n (i : Nat) := (ps[i]!).toNat!
  return { rc := n 0, checked := n 1, total := n 2, leaked := n 3, elapsedMs := n 4
         , peakKiB := n 5, timedOut := n 6 }

private def decodeKernelErr : Nat → String
  | 0 => "OK" | 1 => "UNKNOWN_CONST" | 2 => "ALREADY_DECLARED" | 3 => "DEF_TYPE_MISMATCH"
  | 4 => "DECL_TYPE_NOT_SORT" | 5 => "APP_TYPE_MISMATCH" | 6 => "FUNCTION_EXPECTED"
  | 7 => "TYPE_EXPECTED" | 8 => "FREE_VAR" | 9 => "META_VAR" | 10 => "UNIV_PARAM_DUP"
  | 11 => "IND_ERR" | 12 => "QUOT_ERR" | 13 => "INTERNAL_OR_GUARD" | 14 => "FUEL"
  | 15 => "OOM" | 16 => "DEEP_RECURSION" | n => s!"ERR_{n}"

private def runDeepSuite : IO Unit := do
  let tStart ← IO.monoMsNow
  let privEnv ← loadPrivateEnv #[`LeanQbe.T.Examples.Native.BvSolveInKernelBridge]
  let tEnv ← IO.monoMsNow
  let cc ← findCc
  let cSrc ← match PrintC.ppTModule v4dKissatMod with
    | .ok s => pure s | .error e => throw (IO.userError s!"ppTModule: {e}")
  let hSrc ← match PrintC.ppTHeader v4dKissatMod with
    | .ok s => pure s | .error e => throw (IO.userError s!"ppTHeader: {e}")
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "v4d.h") hSrc
    IO.FS.writeFile (dir / "v4d.c") cSrc
    IO.FS.writeFile (dir / "driver.c") cDriverSrc
    let bin := dir / "v4d_bench"
    let _ ← runCmdChecked "PrintC -O2 build" cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "v4d.c").toString, (dir / "driver.c").toString, "-o", bin.toString ]
    let tCc ← IO.monoMsNow
    IO.println s!"=== PrintC -O2 BUILD OK (0 warnings; env={tEnv-tStart}ms cc={tCc-tEnv}ms) ==="

    -- 1. bs_kissat (default + deep probe budgets)
    let pKis := dir / "bs_kissat.lksf"
    IO.FS.writeBinFile pKis ⟨bs_kissat.toArray⟩
    for (tag, rd, fl) in [("def(128,256)", 0, 0), ("max(4096,0x3FFFFFFF)", 4096, 1073741823)] do
      let rK ← runNativeC bin pKis 4 rd fl
      IO.println s!"  [PASS bs_kissat {tag}] rc={rK.rc} hits={rK.hits} \
        leaked={rK.leaked} {rK.elapsedMs}ms"
      if rK.rc != 0 || rK.hits != 1 || rK.leaked != 0 then
        throw (IO.userError s!"bs_kissat {tag} FAILED: rc={rK.rc} h={rK.hits} l={rK.leaked}")

    -- 2. Clean deep-DAG positives + adversarial exploits
    let cacheRef : DepsCacheRef ← IO.mkRef {}
    let uTrue ← collectClosureIO privEnv cacheRef [``True]
    let uFalse ← collectClosureIO privEnv cacheRef [``False]
    let pTrue := Expr.const `True []; let pTrueIntro := Expr.const `True.intro []
    let pFalse := Expr.const `False []; let type0 := Expr.sort (.succ .zero)
    let mkArr (a b : Expr) := Expr.forallE `x a b .default
    let mkDef (nm : Name) (val : Expr) : DeclUnit :=
      .defnU { name := nm, levelParams := [], type := pTrue, value := val
             , hints := .regular 1, safety := .safe, all := [nm] }
    let posList : List (String × Array DeclUnit) :=
      [ ("clean_depth_600", uTrue.push (mkDef `DeepClean600 (mkDeepLetChain 600 pTrueIntro)))
      , ("clean_depth_1200", uTrue.push (mkDef `DeepClean1200 (mkDeepLetChain 1200 pTrueIntro)))
      , ("clean_diamond_dag_600",
          uTrue.push (mkDef `DeepDagClean600 (mkDiamondDag 600 pTrueIntro))) ]
    let mut pi := 0
    for (nm, us) in posList do
      let p := dir / s!"pos_{pi}.lks2"; pi := pi + 1
      let _ ← writeUnitsToLksf p us true false
      let r ← runNativeC bin p 32 4096 1048576
      if r.rc != 0 || r.leaked != 0 then
        throw (IO.userError s!"Positive {nm} FAILED: rc={r.rc}({decodeKernelErr r.rc}) \
          leaked={r.leaked}")
      IO.println s!"  [PASS {nm}] rc=0 leaked=0 peakKiB={r.peakKiB} {r.elapsedMs}ms"

    let cA := Expr.const `AdvA []; let cB := Expr.const `AdvB []; let allAB := [`AdvA, `AdvB]
    let dNegMut := DeclUnit.inductU [] 0 false
      [ mkTestTypeSpec `AdvA type0 [(`AdvA.mk, mkArr (mkArr cB pFalse) cA)] allAB
      , mkTestTypeSpec `AdvB type0 [(`AdvB.mk, mkArr cA cB)] allAB ]
    let dDupCtor := DeclUnit.inductU [] 0 false
      [ mkTestTypeSpec `AdvA type0 [(`AdvShared.mk, cA)] allAB
      , mkTestTypeSpec `AdvB type0 [(`AdvShared.mk, cB)] allAB ]
    let dUnsafeMut := DeclUnit.inductU [] 0 true
      [ mkTestTypeSpec `AdvA type0 [(`AdvA.mk, cA)] allAB
      , mkTestTypeSpec `AdvB type0 [(`AdvB.mk, cB)] allAB ]
    let dUnsafeOpq := DeclUnit.opaqueU
      { name := `AdvUnsafeOpq, levelParams := [], type := pTrue, value := pTrueIntro
      , isUnsafe := true, all := [`AdvUnsafeOpq] }
    let dCustomAx := DeclUnit.axU `AdvEvilAx [] pFalse false
    let advList : List (String × Array DeclUnit) :=
      [ ("raw_mdata_depth0", uTrue.push (mkDef `AdvMd0 (.mdata {} pTrueIntro)))
      , ("deep_mdata_depth600",
          uTrue.push (mkDef `AdvMd600 (mkDeepLetChain 600 (.mdata {} pTrueIntro))))
      , ("deep_mdata_depth1200",
          uTrue.push (mkDef `AdvMd1200 (mkDeepLetChain 1200 (.mdata {} pTrueIntro))))
      , ("diamond_dag_mdata_depth600",
          uTrue.push (mkDef `AdvDag600 (mkDiamondDag 600 (.mdata {} pTrueIntro))))
      , ("unsafe_opaque", uTrue.push dUnsafeOpq)
      , ("custom_non_std3_axiom", uFalse.push dCustomAx)
      , ("neg_mut2_a_to_b", uFalse.push dNegMut)
      , ("mut2_dup_ctor_cross", uFalse.push dDupCtor)
      , ("mut2_unsafe", uFalse.push dUnsafeMut) ]
    let mut ai := 0
    for (nm, us) in advList do
      let p := dir / s!"adv_{ai}.lks2"; ai := ai + 1
      let _ ← writeUnitsToLksf p us true false
      let r ← runNativeC bin p 32 4096 1048576
      if r.rc == 0 || r.hits != 0 || r.leaked != 0 then
        throw (IO.userError s!"Adversarial {nm} NOT REJECTED: rc={r.rc} h={r.hits} l={r.leaked}")
      IO.println s!"  [REJECT {nm}] rc={r.rc}({decodeKernelErr r.rc}) hits=0 leaked=0 \
        {r.elapsedMs}ms"

    -- 3. Collect full 83,009 closure & verify #6,022, #16,176, #65,144, and 0..8,848 prefix!
    let tW0 ← IO.monoMsNow
    let u83k ← collectClosureIO privEnv cacheRef
      [`LeanQbe.T.Examples.Native.BvSolveInKernelBridge.unsat_of_evalNativeBinRc_eq_20_packed]
    let tW1 ← IO.monoMsNow
    if u83k.size != 83009 then
      throw (IO.userError s!"Unexpected 83k closure size: {u83k.size} != 83009")
    IO.println s!"=== COLLECTED {u83k.size} DECLS ({tW1 - tW0}ms) ==="

    -- 3a. Stage-5 frontier #6,022 + deepest value #16,176 + deepest type #65,144 closures
    let deepClosures : List (String × Name × Nat) :=
      [ ("#6022 kissat_congruence_forward_subsume_body (valDepth=551)",
          `LeanQbe.T.Examples.Kissat.Src.Congruence.kissat_congruence_forward_subsume_body, 256)
      , ("#16176 ff_exit_defrag (valDepth=1083, max across 83k)",
          (u83k[16176]?.map DeclUnit.repName).getD Name.anonymous, 512)
      , ("#65144 evEntryTernSlice_eq (tyDepth=584, max across 83k)",
          (u83k[65144]?.map DeclUnit.repName).getD Name.anonymous, 512) ]
    let mut ci := 0
    for (lbl, tgtNm, slabMb) in deepClosures do
      let uc ← collectClosureIO privEnv cacheRef [tgtNm]
      let pc := dir / s!"deep_{ci}.lks2"; ci := ci + 1
      let mc ← writeUnitsToLksf pc uc true true
      let rc ← runNativeC bin pc slabMb 4096 1073741823
      if rc.rc != 0 || rc.leaked != 0 then
        let pr ← probeNativeC bin pc slabMb 4096 1073741823 0
        let fInfo := match uc[pr.checked]? with
          | some fu => s!"[{pr.checked}/{uc.size}] {fu.repName}({fu.kindTag})"
          | none => s!"[{pr.checked}]"
        throw (IO.userError s!"Deep closure {lbl} FAILED: rc={rc.rc}({decodeKernelErr rc.rc}) \
          leaked={rc.leaked} fail={fInfo}")
      IO.println s!"  [PASS {lbl}] decls={uc.size} exprs={mc.numExprs} bytes={mc.totalBytes} \
        rc=0 leaked=0 peakKiB={rc.peakKiB} {rc.elapsedMs}ms"

    -- 3b. Continuous 0..8,803 prefix of BvSolveInKernelBridge (past #6,022 & all Kissat Src!)
    let pref8803 := u83k.extract 0 8803
    let p8803 := dir / "bvsolve_8803.lks2"
    let enc8803 ← writeUnitsToLksf p8803 pref8803 true true
    let r8803 ← runNativeC bin p8803 512 4096 1073741823
    if r8803.rc != 0 || r8803.leaked != 0 then
      let prF ← probeNativeC bin p8803 512 4096 1073741823 0
      let fInfo := match pref8803[prF.checked]? with
        | some fu => s!"[{prF.checked}/{pref8803.size}] {fu.repName}({fu.kindTag})"
        | none => s!"[{prF.checked}]"
      throw (IO.userError s!"u83k[0..8803] FAILED: rc={r8803.rc}({decodeKernelErr r8803.rc}) \
        leaked={r8803.leaked} fail={fInfo}")
    let tEnd ← IO.monoMsNow
    IO.println s!"  [PASS 83k CONTINUOUS PREFIX 0..8803] decls={pref8803.size}/{u83k.size} \
      (names={enc8803.numNames}, exprs={enc8803.numExprs}, bytes={enc8803.totalBytes}) \
      rc=0 leaked=0 peakKiB={r8803.peakKiB} {r8803.elapsedMs}ms"
    IO.println s!"SF_E6_S4_A2_KERNEL_V4_DEEP_DONE (totalMs={tEnd - tStart})"

#eval show CoreM Unit from do
  runDeepSuite

end

end LeanQbeTest.T.Lk4fSfV4Deep83KTest
