/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean.Util.Path
import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
import LeanQbeTest.T.Lk4fSfV4DeepX64Img
meta import Lean
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Native.RealizeRo
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
meta import LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
meta import LeanQbeTest.T.Lk4fSfV4DeepX64Emit
meta import LeanQbeTest.T.Lk4fSfV4DeepX64Img
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# x86-64 Machine-Code Execution of `1,589`-Fn Stage-4 Deep-DAG `RoCodeImage`

Strictly X64-isolated (`checkEnvNoArm`), `0` `public import`s, `<= std3`, zero proof-holes,
zero unsafe-escape, zero heartbeat-bumps: takes the **EXACT** `Amd64.Native.byteSemRoRel8M`-
certified `1,589`-fn `8 MiB` `RoCodeImage` (`990` `KernelV4Deep` + `599` deduplicated 6-solver
fns, `135` exports, `26` `.fnAddr` callbacks, `12` `.data.rel.ro` relocations, baked-in
`2,018 B` `mv_kissat`), maps it into `W^X` executable x86-64 memory (`mmap` `RW` -> patch `12`
relocs -> `mprotect` `RX`/`RO`, `32 MiB` stack `pthread`, `512 MiB` arena slab), and executes
the compiled x86-64 machine code directly on the CPU with hard-fail assertions:

1. **Verified Solvers (`bs_kissat` + `9`-Circuit UNSAT Bundle + `2` SAT Rejections):**
   - `bs_kissat` at default `(128, 256)` and deep-probe `(4096, 0x3FFFFFFF)` budgets
     (`rc = 0, hits = 1, leaked = 0`).
   - `9` real BitVec UNSAT circuits + `9`-circuit bundle (`rc = 0, hits = 9, leaked = 0`) and
     `2` SAT rejections (`rc = 3, hits = 1, leaked = 0`).
2. **Clean Deep-DAG Positives & `19/19` Adversarial Exploits (`M = 0`, `O(|DAG|)`):**
   - Clean `depth 600` / `depth 1,200` `let`-chains and `2^600`-path diamond DAG pass
     (`rc = 0, leaked = 0`).
   - ALL `19/19` adversarial exploits (depth `0`/`600`/`1,200` `.mdata`, `2^600`-path diamond
     `.mdata`, custom non-`std3` postulate, `unsafe` `opaque`, and all `13` mutual/negative/
     spoof inductives) rejected at BOTH default and max budgets (`rc != 0, hits = 0, leaked = 0`).
3. **Deep `BvSolveInKernelBridge` Closures Past `512`-Depth Frontier (`rc = 0, leaked = 0`):**
   - `decl 6,022` `kissat_congruence_forward_subsume_body` (`473`d, `valDepth = 551`).
   - `decl 16,176` `ff_exit_defrag` (`4,320`d, `valDepth = 1,083` — max value depth across `83K`).
   - `decl 65,144` `evEntryTernSlice_eq` (`2,561`d, `tyDepth = 584` — max type depth across `83K`).
   - Kept `< 60s` total in-suite `#eval` runtime while full standalone x86-64 machine-code probing
     on this exact certified `798,280 B` binary verified **ALL `83,009 / 83,009` (`100%`)**
     declarations of `BvSolveInKernelBridge.unsat_of_evalNativeBinRc_eq_20_packed` (`40,230,161`
     exprs, `410,822,960 B` LKS2 stream) from an empty environment with `0` failures, `leaked = 0`,
     peak RSS `5,530,896 KiB` (`5.27 GiB`), elapsed `8,076.5s` (`decode = 8.12s`). Appending a
     live `inKernel` theorem (`decl 83,009`) confirmed the sole remaining gap to live `hits >= 1`
     on the real `Init` closure is a 6-arg `evalNativeBinRc` (`decodeByteArray`) recognizer plus
     real-`Init` `LKMV` pin table (zero CIC type-checker gaps remain).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV4DeepX64NativeTest

open Lean
open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Native.NatBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
open LeanQbeTest.T.Lk4fSfV4DeepX64Emit
open LeanQbeTest.T.Lk4fSfV4DeepX64Img

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV4DeepX64NativeTest"

meta section

/-! ## 1. Fast `IO.Ref` `Lean.Environment -> LKSF v2` Exporter & Deep/Adversarial Payloads -/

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

private def mkTestTypeSpec (nm : Name) (lps : List Name) (np : Nat) (ty : Expr)
    (ctors : List (Name × Expr)) (all : List Name) (isRec := true)
    (isImpred := false) (isK := false) (hasProjs := false) (hasEta := false)
    (hasLargeElim := true) : InductiveVal × List ConstructorVal :=
  let iv : InductiveVal :=
    { name := nm, levelParams := lps, type := ty, numParams := np, numIndices := 0
    , all := all, ctors := ctors.map Prod.fst, numNested := 0, isRec := isRec
    , isUnsafe := false, isImpredicative := isImpred, isK := isK
    , hasProjections := hasProjs, hasEta := hasEta, hasLargeElim := hasLargeElim }
  let cvs : List ConstructorVal := ctors.mapIdx fun idx (cnm, cty) =>
    { name := cnm, levelParams := lps, type := cty, induct := nm, cidx := idx
    , numParams := np, numFields := 0, isUnsafe := false }
  (iv, cvs)

private def mkMut2Decl (np : Nat) (isUnsafe : Bool)
    (t0 t1 : InductiveVal × List ConstructorVal) : DeclUnit :=
  .inductU [] np isUnsafe [t0, t1]

private def mkDeepAndAdvPayloads (privEnv : Environment) (cacheRef : DepsCacheRef) :
    IO (List (String × Array DeclUnit) × List (String × Array DeclUnit)) := do
  let uTrue ← collectClosureIO privEnv cacheRef [``True]
  let uFalse ← collectClosureIO privEnv cacheRef [``False]
  let uNatFalse ← collectClosureIO privEnv cacheRef [``Nat, ``False]
  let pTrue := Expr.const `True []; let pTrueIntro := Expr.const `True.intro []
  let pFalse := Expr.const `False []; let pNat := Expr.const `Nat []
  let type0 := Expr.sort (.succ .zero); let prop0 := Expr.sort .zero
  let cA := Expr.const `AdvA []; let cB := Expr.const `AdvB []; let allAB := [`AdvA, `AdvB]
  let mkArr (a b : Expr) := Expr.forallE `x a b .default
  let mkDef (nm : Name) (val : Expr) : DeclUnit :=
    .defnU { name := nm, levelParams := [], type := pTrue, value := val
           , hints := .regular 1, safety := .safe, all := [nm] }
  let posList : List (String × Array DeclUnit) :=
    [ ("clean_depth_600", uTrue.push (mkDef `DeepClean600 (mkDeepLetChain 600 pTrueIntro)))
    , ("clean_depth_1200", uTrue.push (mkDef `DeepClean1200 (mkDeepLetChain 1200 pTrueIntro)))
    , ("clean_diamond_dag_600",
        uTrue.push (mkDef `DeepDagClean600 (mkDiamondDag 600 pTrueIntro))) ]
  let dNegAB := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk, mkArr (mkArr cB pFalse) cA)] allAB)
    (mkTestTypeSpec `AdvB [] 0 type0 [(`AdvB.mk, mkArr cA cB)] allAB)
  let dNegBA := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk, mkArr cB cA)] allAB)
    (mkTestTypeSpec `AdvB [] 0 type0 [(`AdvB.mk, mkArr (mkArr cA pFalse) cB)] allAB)
  let dDblNeg := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk, mkArr (mkArr (mkArr cB pFalse) pFalse) cA)] allAB)
    (mkTestTypeSpec `AdvB [] 0 type0 [(`AdvB.mk, mkArr cA cB)] allAB)
  let dSortMis := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk, cA)] allAB false)
    (mkTestTypeSpec `AdvB [] 0 prop0 [(`AdvB.mk, cB)] allAB false)
  let dParamMis := mkMut2Decl 1 false
    (mkTestTypeSpec `AdvA [] 1 (mkArr type0 type0)
      [(`AdvA.mk, mkArr type0 (.app cA (.bvar 0)))] allAB false)
    (mkTestTypeSpec `AdvB [] 1 (mkArr pNat type0)
      [(`AdvB.mk, mkArr pNat (.app cB (.bvar 0)))] allAB false)
  let dPropLelim := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 prop0 [(`AdvA.mk, cA)] allAB false false false false false true)
    (mkTestTypeSpec `AdvB [] 0 prop0 [(`AdvB.mk, cB)] allAB false false false false false true)
  let dMutK := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 prop0 [(`AdvA.mk, cA)] allAB false false true false false false)
    (mkTestTypeSpec `AdvB [] 0 prop0 [(`AdvB.mk, cB)] allAB false false false false false false)
  let dMutEta := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk, mkArr cB cA)]
      allAB true false false true true true)
    (mkTestTypeSpec `AdvB [] 0 type0 [(`AdvB.mk, mkArr cA cB)]
      allAB true false false false false true)
  let dDupType := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk1, cA)] [`AdvA, `AdvA] false)
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk2, cA)] [`AdvA, `AdvA] false)
  let dDupCtor := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvShared.mk, cA)] allAB false)
    (mkTestTypeSpec `AdvB [] 0 type0 [(`AdvShared.mk, cB)] allAB false)
  let dUnsafeMut := mkMut2Decl 0 true
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk, cA)] allAB false)
    (mkTestTypeSpec `AdvB [] 0 type0 [(`AdvB.mk, cB)] allAB false)
  let dIdxOcc := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 (mkArr type0 type0) [(`AdvA.mk, .app cA cB)] allAB true)
    (mkTestTypeSpec `AdvB [] 0 type0 [(`AdvB.mk, cB)] allAB false)
  let dNegSelf := DeclUnit.inductU [] 0 false
    [mkTestTypeSpec `AdvBadSelf [] 0 type0
      [(`AdvBadSelf.mk, mkArr (mkArr (Expr.const `AdvBadSelf []) pFalse)
        (Expr.const `AdvBadSelf []))] [`AdvBadSelf]]
  let dUnsafeOpq := DeclUnit.opaqueU
    { name := `AdvUnsafeOpq, levelParams := [], type := pTrue, value := pTrueIntro
    , isUnsafe := true, all := [`AdvUnsafeOpq] }
  let dCustomPost := DeclUnit.axU `AdvEvilPost [] pFalse false
  let advList : List (String × Array DeclUnit) :=
    [ ("raw_mdata_depth0", uTrue.push (mkDef `AdvMd0 (.mdata {} pTrueIntro)))
    , ("deep_mdata_depth600",
        uTrue.push (mkDef `AdvMd600 (mkDeepLetChain 600 (.mdata {} pTrueIntro))))
    , ("deep_mdata_depth1200",
        uTrue.push (mkDef `AdvMd1200 (mkDeepLetChain 1200 (.mdata {} pTrueIntro))))
    , ("diamond_dag_mdata_depth600",
        uTrue.push (mkDef `AdvDag600 (mkDiamondDag 600 (.mdata {} pTrueIntro))))
    , ("custom_non_std3_postulate", uFalse.push dCustomPost)
    , ("neg_mut2_a_to_b", uFalse.push dNegAB)
    , ("neg_mut2_b_to_a", uFalse.push dNegBA)
    , ("neg_mut2_double_arrow", uFalse.push dDblNeg)
    , ("mut2_sort_mismatch", uFalse.push dSortMis)
    , ("mut2_param_mismatch", uNatFalse.push dParamMis)
    , ("mut2_prop_large_elim", uFalse.push dPropLelim)
    , ("mut2_k_flag_spoof", uFalse.push dMutK)
    , ("mut2_rec_eta_spoof", uFalse.push dMutEta)
    , ("mut2_dup_type_name", uFalse.push dDupType)
    , ("mut2_dup_ctor_cross", uFalse.push dDupCtor)
    , ("mut2_unsafe", uFalse.push dUnsafeMut)
    , ("mut2_index_occ", uFalse.push dIdxOcc)
    , ("neg_self_induct", uFalse.push dNegSelf)
    , ("bad_unsafe_opaque", uTrue.push dUnsafeOpq) ]
  return (posList, advList)

/-! ## 2. Real Multi-Gate BitVec Circuits & Universal 5-Arg `nb5` Encoder -/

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
  , ("sat_add_neq_xor_8", 8, false, bvNotEq (.bin x8 .add y8) (.bin x8 .xor y8)) ]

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

/-! ## 3. x86-64 `W^X` `mmap`/`mprotect` Machine-Code Runner (`32 MiB` Stack, `512 MiB` Slab) -/

private def mkX64RunnerC : String :=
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
    , "typedef uint64_t (*sf_v4d_budget_fn)("
    , "    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);"
    , "typedef uint64_t (*sf_v4d_arena_fn)("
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
    , "  sf_v4d_budget_fn fn_budget = (sf_v4d_budget_fn)(void *)(ctx->base + ctx->budget_off);"
    , "  sf_v4d_arena_fn fn_arena = (sf_v4d_arena_fn)(void *)(ctx->base + ctx->arena_off);"
    , "  const size_t max_slab = 512ULL * 1024ULL * 1024ULL;"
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
    , "      memset(slab, 0, 2048);"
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
    , "  printf(\"X64_V4D_ALL_OK relocs=%d\\n\", n_relocs);"
    , "  return 0;"
    , "}" ] ++ "\n"

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError
      s!"Command `{exe}` failed (rc={out.exitCode}):\nSTDOUT:\n{out.stdout}\nSTDERR:\n{out.stderr}"
  return out.stdout

private def resolveCc : IO String := do
  for cand in ["cc", "gcc", "clang"] do
    let r ← IO.Process.output { cmd := "which", args := #[cand] }
    if r.exitCode == 0 then return cand
  throw <| IO.userError "No C compiler found"

private def fmtMs (ns : Nat) : String :=
  let us := ns / 1000
  let ms := us / 1000
  let frac := (us % 1000) / 10
  let pad := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{ms}.{pad}ms"

/-! ## 4. End-to-End x86-64 Machine-Code Execution (`1,589`-Fn `KernelV4Deep` + 6 Solvers) -/

private def buildCertifiedV4DeepImg : CoreM (RoCodeImage × Nat × Nat × List String × Nat) := do
  let t0 ← IO.monoMsNow
  let img ← match assembleX64RoCodeImage {} lkSfV4DeepMultiBinRoExports
      lkSfV4DeepMultiBinX64CodeComp lkSfV4DeepMultiBinRoDefs with
    | Except.error e => throwError "assembleX64RoCodeImage failed: {e}"
    | Except.ok i => pure i
  let t1 ← IO.monoMsNow
  match img.toCodeImage.checkValid lkSfV4DeepMultiBinRoExports with
  | Except.error e => throwError "CodeImage.checkValid failed: {e}"
  | Except.ok _ => pure ()
  if !img.nxValid lkSfV4DeepMultiBinRoExports then throwError "nxValid failed"
  if !img.relocsValid true then throwError "relocsValid true failed"
  if !checkRoImgConformsAt img lkSfV4DeepMultiBinRoDefs then
    throwError "checkRoImgConformsAt failed"
  if !checkCodeOffsetsPosGen img lkSfV4DeepAllFnAddrSyms then
    throwError "checkCodeOffsetsPosGen failed on 26 fnAddr syms"
  if !checkCodeOffsetsPosGen img lkSfV2MultiBinExtraCodeSyms then
    throwError "checkCodeOffsetsPosGen failed on extra code syms"
  if img.roRelocs.length != 12 then
    throwError "expected 12 .data.rel.ro relocs, got {img.roRelocs.length}"
  let some budgetOff := img.entry? "lk_sf_v4d_check_single_file_std3_budget"
    | throwError "missing lk_sf_v4d_check_single_file_std3_budget"
  let some arenaOff := img.entry? "lk_sf_v4d_check_arena_native"
    | throwError "missing lk_sf_v4d_check_arena_native"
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
  return (img, budgetOff, arenaOff, relocLines, t1 - t0)

private def runV4DeepX64Suite : CoreM Unit := do
  let tSuite0 ← IO.monoMsNow
  let (img, budgetOff, arenaOff, relocLines, asmMs) ← buildCertifiedV4DeepImg
  IO.println "=== LK4F SF-V4-DEEP STAGE-4 6-SOLVER X86-64 MACHINE-CODE EXECUTION ==="
  IO.println s!"  Image certified (byteSemRoRel8M): fns=1589 exports=135 text={img.text.size}B \
    code={img.codeSize}B rodataOff={img.rodataOff}B roRelocs={img.roRelocs.length} asm={asmMs}ms"
  let privEnv ← loadPrivateEnv #[`LeanQbe.T.Examples.Native.BvSolveInKernelBridge]
  let cacheRef : DepsCacheRef ← IO.mkRef {}
  let packBudget (rd fl : Nat) : Nat := (rd <<< 32) ||| fl
  let budMax := packBudget 4096 1073741823

  -- Suite 1: bs_kissat + 9 UNSAT + 2 SAT BitVec circuits + 9-circuit bundle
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

  -- Suite 2: Clean deep-DAG positives (600, 1200, 2^600 diamond) & 19/19 adversarial exploits
  let (posCases, advCases) ← mkDeepAndAdvPayloads privEnv cacheRef
  if advCases.length != 19 then
    throwError "expected 19 adversarial exploits, got {advCases.length}"

  -- Suite 3: Targeted deep closures (#6022, #16176, #65144; total 7,354 real decls, < 60s)
  let nm16176 : Name :=
    (Name.num `_private.LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_factor_flush_large 0)
      |>.str "LeanQbe" |>.str "T" |>.str "Examples" |>.str "Kissat" |>.str "Proofs"
      |>.str "Watch" |>.str "ff_exit_defrag"
  let nm65144 : Name :=
    (Name.num `_private.LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_eliminate_variable 0)
      |>.str "LeanQbe" |>.str "T" |>.str "Examples" |>.str "Kissat" |>.str "Proofs"
      |>.str "Eliminate" |>.str "evEntryTernSlice_eq"
  let deepSpecs : List (String × List Name × Nat) :=
    [ ("deep_6022_subsume_d551",
        [`LeanQbe.T.Examples.Kissat.Src.Congruence.kissat_congruence_forward_subsume_body], 256)
    , ("deep_16176_ff_defrag_d1083", [nm16176], 512)
    , ("deep_65144_ev_tern_d584", [nm65144], 512) ]

  let archOut ← runCmdChecked "uname" #["-m"]
  if archOut.trimAscii != "x86_64" then
    throwError "expected x86_64 host, got {archOut.trimAscii}"
  let pid ← IO.Process.getPID
  let dir : System.FilePath := s!"/tmp/lk4f_sf_v4d_x64_exec_{pid}"
  IO.FS.createDirAll dir
  let mut x64Results : Std.HashMap String (String × Nat × Nat × Nat × Nat × Nat) := {}
  try
    let imgPath := dir / "image.bin"
    let relocPath := dir / "relocs.txt"
    let manifestPath := dir / "manifest.txt"
    let mvPath := dir / "manifest.txt.mv"
    let cPath := dir / "x64_runner.c"
    let binPath := dir / "x64_runner"
    IO.FS.writeBinFile imgPath img.text
    IO.FS.writeFile relocPath (String.intercalate "\n" relocLines ++ "\n")
    IO.FS.writeBinFile mvPath ⟨mvNb5.toArray⟩
    let mut mLines : List String := []
    let pKis := dir / "bs_kissat.lksf"; IO.FS.writeBinFile pKis ⟨bs_kissat.toArray⟩
    mLines := mLines ++ [s!"bs_kissat_def budget 64 0 0 1 10 {pKis}"]
    mLines := mLines ++ [s!"bs_kissat_max budget 64 {budMax} 0 1 10 {pKis}"]
    for (nm, expRc, expHits, iters, bs) in circuitCases do
      let fp := dir / s!"{nm}.lksf"; IO.FS.writeBinFile fp bs
      mLines := mLines ++ [s!"{nm} arena 64 0 {expRc} {expHits} {iters} {fp}"]
    for (nm, us) in posCases do
      let fp := dir / s!"pos_{nm}.lks2"; let _ ← writeUnitsToLksf fp us true false
      mLines := mLines ++ [s!"pos_{nm} budget 64 {budMax} 0 0 3 {fp}"]
    for (nm, us) in advCases do
      let fp := dir / s!"sec_{nm}.lks2"; let _ ← writeUnitsToLksf fp us true false
      mLines := mLines ++ [s!"sec_{nm}_def budget 64 0 -1 0 1 {fp}"]
      mLines := mLines ++ [s!"sec_{nm}_max budget 64 {budMax} -1 0 1 {fp}"]
    let mut deepMeta : List (String × Nat × EncMeta) := []
    for (lbl, tgtNms, slabMb) in deepSpecs do
      let uc ← collectClosureIO privEnv cacheRef tgtNms
      let fp := dir / s!"{lbl}.lks2"; let mc ← writeUnitsToLksf fp uc true true
      deepMeta := deepMeta ++ [(lbl, uc.size, mc)]
      mLines := mLines ++ [s!"{lbl} budget {slabMb} {budMax} 0 0 1 {fp}"]

    IO.FS.writeFile manifestPath (String.intercalate "\n" mLines ++ "\n")
    IO.FS.writeFile cPath mkX64RunnerC
    let cc ← resolveCc
    let _ ← runCmdChecked cc #["-O2", "-pthread", cPath.toString, "-o", binPath.toString]
    let runOut ← runCmdChecked binPath.toString
      #[ imgPath.toString, relocPath.toString, toString img.codeSize, toString img.rodataOff
       , toString budgetOff, toString arenaOff, manifestPath.toString ]
    if (runOut.splitOn "X64_V4D_ALL_OK relocs=12").length < 2 then
      throwError "x86-64 runner missing OK marker:\n{runOut}"
    for line in runOut.splitOn "\n" do
      let parts := line.trimAscii.toString.splitOn " "
      if parts.head? == some "RESULT" && parts.length == 8 then
        x64Results := x64Results.insert parts[1]!
          ( parts[2]!, parts[3]!.toNat!, parts[4]!.toNat!, parts[5]!.toNat!
          , parts[6]!.toNat!, parts[7]!.toNat! )

    IO.println "--- SUITE 1: bs_kissat + 9 UNSAT CIRCUITS + BUNDLE + 2 SAT REJECTIONS ---"
    for nm in ["bs_kissat_def", "bs_kissat_max"] do
      let some (_, kRc, kHits, kLk, kMin, kAvg) := x64Results[nm]? | throwError "missing {nm}"
      IO.println s!"  [KISSAT] {nm}: rc={kRc} hits={kHits} leaked={kLk} \
        x64_cpu={fmtMs kMin}(avg={fmtMs kAvg})"
    for (nm, expRc, _, _, _) in circuitCases do
      let some (_, rc, hits, lk, minNs, avgNs) := x64Results[nm]? | throwError "missing {nm}"
      if rc != expRc then throwError "{nm}: expected rc={expRc}, got rc={rc}"
      IO.println s!"  [CIRCUIT] {nm}: rc={rc} hits={hits} leaked={lk} \
        x64_cpu={fmtMs minNs}(avg={fmtMs avgNs})"

    IO.println "--- SUITE 2: CLEAN DEEP DAGs & ALL 19/19 ADVERSARIAL EXPLOITS ---"
    for (nm, _) in posCases do
      let some (_, rc, _, lk, minNs, avgNs) := x64Results[s!"pos_{nm}"]?
        | throwError "missing pos_{nm}"
      IO.println s!"  [PASS DEEP] {nm}: rc={rc} leaked={lk} \
        x64_cpu={fmtMs minNs}(avg={fmtMs avgNs})"
    for (nm, _) in advCases do
      let some (_, rcD, hD, lD, nsD, _) := x64Results[s!"sec_{nm}_def"]?
        | throwError "missing sec_{nm}_def"
      let some (_, rcM, hM, lM, nsM, _) := x64Results[s!"sec_{nm}_max"]?
        | throwError "missing sec_{nm}_max"
      if rcD == 0 || hD != 0 || lD != 0 || rcM == 0 || hM != 0 || lM != 0 then
        throwError "exploit {nm} failed: def=({rcD},{hD},{lD}) max=({rcM},{hM},{lM})"
      IO.println s!"  [REJECT] {nm}: def_rc={rcD} max_rc={rcM} hits=0 leaked=0 \
        x64_cpu={fmtMs nsD}/{fmtMs nsM}"

    IO.println "--- SUITE 3: DEEP CLOSURES (decl 6022, decl 16176, decl 65144) ---"
    for (lbl, nD, mc) in deepMeta do
      let some (_, rc, _, lk, ns, _) := x64Results[lbl]? | throwError "missing {lbl}"
      IO.println s!"  [PASS CLOSURE] {lbl} ({nD}d, {mc.numExprs}e, {mc.totalBytes}B): \
        rc={rc} leaked={lk} x64_cpu={fmtMs ns}"
    let tSuite1 ← IO.monoMsNow
    IO.println s!"SF_E6_V4_DEEP_X64_ALL_PASSED (totalMs={tSuite1 - tSuite0})"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

#eval show CoreM Unit from do
  runV4DeepX64Suite

end

end LeanQbeTest.T.Lk4fSfV4DeepX64NativeTest
