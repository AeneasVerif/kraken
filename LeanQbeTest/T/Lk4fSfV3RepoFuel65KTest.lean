/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.PrintC
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.EntryRo
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
meta import Lean
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec

/-!
# Stage-3 `KernelV3` Live `fuel = 65536` Closure Benchmark & HWM Harness (`S3-H`)

Standalone arch-free `[M6]` leaf test (`0` `public import`s, `0` X64/Arm64 imports, `<= std3`,
`0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`, `0` new non-meta types) running
`lk_sf_v3_check_single_file_std3_budget` LIVE with `budget_packed = (128 <<< 32) ||| 65536`
across all 7 real repo closures:
1. `SingleFile.Codec.SfDeclEnc`
2. `Init.Nat.add`
3. `Init.BitVec`
4. `NativeBvSolveProc.bvSolveBufDom_of_len_le`
5. `Bitblast.Ref.BVProg.wordsToBytesLE`
6. `Bitblast.Ref.BVProg.parseWords`
7. `Bitblast.Ref.Aig.Wf`

Measures exact `(rc, leaked, decls, bytes, ms, exact_fuel_HWM, exact_rec_depth_HWM)` via:
- Compiled C99 (`PrintC.ppTModule lkSfV3FullMod` + `cc -O2`, 64 MiB slab): runs all 7 closures,
  binary-searches and tight-verifies exact `(fuel_HWM, rec_depth_HWM)` on passing closures, and
  prefix-bisects any blocked closure;
- Live `FastInterp.RB64` (`AVM.run` over `Mem 64`, `512 KiB` / `3 MiB` slab selected at `40 KB`):
  verifies 100% `(rc, leaked)` parity across all 7 closures and re-verifies exact HWM pass on
  passing closures (`<= 40 KB`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3RepoFuel65KTest

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports.
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk4fSfV3RepoFuel65KTest leaked arch imports: {arch.toList}"

meta section

open Lean

/-! ## 1. `LKSF` v2 (`"LKS2"`) Lean 4.38 Closure Collector & Encoder -/

private def lkSfV2Magic : Nat := 0x32534B4C -- "LKS2" LE
private def v3MaxFuel : Nat := 65536
private def v3MaxRecDepth : Nat := 128
private def v3Budget65K : Nat := (v3MaxRecDepth <<< 32) ||| v3MaxFuel

private def pushU8 (bs : ByteArray) (v : Nat) : ByteArray := bs.push (UInt8.ofNat (v &&& 0xFF))

private def pushU32LE (bs : ByteArray) (v : Nat) : ByteArray :=
  let bs := pushU8 bs v; let bs := pushU8 bs (v >>> 8)
  let bs := pushU8 bs (v >>> 16); pushU8 bs (v >>> 24)

private def pushU64LE (bs : ByteArray) (v : Nat) : ByteArray :=
  pushU32LE (pushU32LE bs v) (v >>> 32)

private def pushStrBytes (bs : ByteArray) (s : String) : ByteArray :=
  let utf := s.toUTF8; (pushU32LE bs utf.size) ++ utf

private def pushIdxList (bs : ByteArray) (idxs : List Nat) : ByteArray :=
  idxs.foldl pushU32LE (pushU32LE bs idxs.length)

private partial def natToLimbs64 (n : Nat) : List Nat :=
  if n == 0 then [] else (n % (2 ^ 64)) :: natToLimbs64 (n / (2 ^ 64))

private def decodeKernelErr : Nat → String
  | 0 => "OK" | 1 => "UNKNOWN_CONST" | 2 => "ALREADY_DECLARED" | 3 => "DEF_TYPE_MISMATCH"
  | 4 => "DUP_UNIV_PARAM" | 5 => "EXPR_TYPE_MISMATCH" | 6 => "APP_TYPE_MISMATCH"
  | 7 => "TYPE_EXPECTED" | 8 => "FUNCTION_EXPECTED" | 9 => "DEEP_RECURSION"
  | 10 => "UNDEF_UNIV" | 11 => "IND_ERR" | 12 => "QUOT_ERR" | 13 => "OTHER_OR_GATE"
  | 14 => "FUEL_EXHAUSTED" | 15 => "OOM" | 99 => "VM_STEP_CAP" | n => s!"ERR_{n}"

private inductive EncExprKey where
  | bvar (i : Nat)
  | sort (l : Nat)
  | const (n : Nat) (ls : List Nat)
  | app (f a : Nat)
  | lam (n t b bi : Nat)
  | forallE (n t b bi : Nat)
  | letE (n t v b nd : Nat)
  | nat64 (v : Nat)
  | natBig (v : Nat)
  | strLit (s : String)
  | proj (n i s : Nat)
  | mdata (e : Nat)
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
    | .max u v =>
      let ui ← internLevel u; let vi ← internLevel v
      pure (pushU32LE (pushU32LE (pushU8 ByteArray.empty 2) ui) vi)
    | .imax u v =>
      let ui ← internLevel u; let vi ← internLevel v
      pure (pushU32LE (pushU32LE (pushU8 ByteArray.empty 3) ui) vi)
    | .param nm => pure (pushU32LE (pushU8 ByteArray.empty 4) (← internName nm))
    | .mvar _ => throw s!"LKSF encoder encountered Level.mvar: {lv}"
  let st ← get; let idx := st.levels.size
  set { st with levels := st.levels.push bytes, levelMap := st.levelMap.insert lv idx }
  return idx

private def encodeBinderInfo : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

private def internExprKey (key : EncExprKey) (bytes : ByteArray) : LksfEncM Nat := do
  let st ← get
  if let some idx := st.exprKeyMap[key]? then return idx
  let idx := st.exprs.size
  set { st with exprs := st.exprs.push bytes, exprKeyMap := st.exprKeyMap.insert key idx }
  return idx

private partial def internExpr (e : Expr) : LksfEncM Nat := do
  let se : ExprStructEq := ⟨e⟩
  if let some idx := (← get).exprMemo[se]? then return idx
  let idx ← match e with
    | .bvar bv => internExprKey (.bvar bv) (pushU64LE (pushU8 ByteArray.empty 0) bv)
    | .sort lv =>
      let li ← internLevel lv
      internExprKey (.sort li) (pushU32LE (pushU8 ByteArray.empty 3) li)
    | .const nm lvs =>
      let ni ← internName nm; let lis ← lvs.mapM internLevel
      internExprKey (.const ni lis) (pushIdxList (pushU32LE (pushU8 ByteArray.empty 4) ni) lis)
    | .app f a =>
      let fi ← internExpr f; let ai ← internExpr a
      internExprKey (.app fi ai) (pushU32LE (pushU32LE (pushU8 ByteArray.empty 5) fi) ai)
    | .lam nm ty bd bi =>
      let ni ← internName nm; let ti ← internExpr ty
      let bdi ← internExpr bd; let biN := encodeBinderInfo bi
      let bs := pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU8 ByteArray.empty 6) ni) ti) bdi) biN
      internExprKey (.lam ni ti bdi biN) bs
    | .forallE nm ty bd bi =>
      let ni ← internName nm; let ti ← internExpr ty
      let bdi ← internExpr bd; let biN := encodeBinderInfo bi
      let bs := pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU8 ByteArray.empty 7) ni) ti) bdi) biN
      internExprKey (.forallE ni ti bdi biN) bs
    | .letE nm ty val bd nd =>
      let ni ← internName nm; let ti ← internExpr ty
      let vi ← internExpr val; let bdi ← internExpr bd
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
      let ni ← internName nm; let si ← internExpr s
      internExprKey (.proj ni fidx si)
        (pushU32LE (pushU64LE (pushU32LE (pushU8 ByteArray.empty 11) ni) fidx) si)
    | .mdata _ inner => internExpr inner
    | .fvar _ => throw "LKSF encoder encountered Expr.fvar"
    | .mvar _ => throw "LKSF encoder encountered Expr.mvar"
  modify fun st => { st with exprMemo := st.exprMemo.insert se idx }
  return idx

private def encodeIndFlags (iv : InductiveVal) : Nat :=
  (if iv.isImpredicative then 1 else 0) |||
  (if iv.isK then 2 else 0) |||
  (if iv.hasProjections then 4 else 0) |||
  (if iv.hasEta then 8 else 0) |||
  (if iv.hasLargeElim then 16 else 0)

private inductive DeclUnit where
  | axU (name : Name) (lparams : List Name) (type : Expr) (isUnsafe : Bool)
  | defnU (v : DefinitionVal)
  | thmU (v : TheoremVal)
  | opaqueU (v : OpaqueVal)
  | quotU
  | mutualDefU (vs : List DefinitionVal)
  | inductU (lparams : List Name) (numParams : Nat) (isUnsafe : Bool)
      (types : List (InductiveVal × List ConstructorVal))

private def DeclUnit.repName : DeclUnit → Name
  | .axU nm _ _ _ => nm | .defnU v => v.name | .thmU v => v.name | .opaqueU v => v.name
  | .quotU => `Quot | .mutualDefU vs => (vs.head?.map (·.name)).getD .anonymous
  | .inductU _ _ _ ts => (ts.head?.map (·.1.name)).getD .anonymous

private def DeclUnit.kindTag : DeclUnit → String
  | .axU .. => "axiom" | .defnU _ => "defn" | .thmU _ => "thm" | .opaqueU _ => "opaque"
  | .quotU => "quot" | .mutualDefU _ => "mutualDef" | .inductU .. => "induct"

private partial def collectExprDeps (e : Expr) (seen : Std.HashSet Expr) (deps : Array Name) :
    Std.HashSet Expr × Array Name :=
  if seen.contains e then (seen, deps)
  else
    let seen := seen.insert e
    match e with
    | .const nm _ => (seen, deps.push nm)
    | .app f a =>
      let (seen, deps) := collectExprDeps f seen deps; collectExprDeps a seen deps
    | .lam _ ty bd _ | .forallE _ ty bd _ =>
      let (seen, deps) := collectExprDeps ty seen deps; collectExprDeps bd seen deps
    | .letE _ ty val bd _ =>
      let (seen, deps) := collectExprDeps ty seen deps
      let (seen, deps) := collectExprDeps val seen deps; collectExprDeps bd seen deps
    | .proj sNm _ inner => collectExprDeps inner seen (deps.push sNm)
    | .mdata _ inner => collectExprDeps inner seen deps
    | .lit (.natVal _) => (seen, deps.push ``Nat)
    | .lit (.strVal _) => (seen, deps.push ``String)
    | _ => (seen, deps)

private def collectExprsDeps (es : List Expr) : Array Name :=
  let (_, raw) := es.foldl (fun acc e => collectExprDeps e acc.1 acc.2) ({}, #[])
  (raw.foldl (fun (acc : Std.HashSet Name × Array Name) n =>
    if acc.1.contains n then acc else (acc.1.insert n, acc.2.push n)) ({}, #[])).2

private partial def canonicalUnitKey (env : Environment) (nm : Name) :
    Except String (Name × DeclUnit) := do
  let some ci := env.find? nm | throw s!"Missing constant in Environment: {nm}"
  match ci with
  | .defnInfo v =>
    if v.all.length > 1 then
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

private structure ClosureSt where
  color : Std.HashMap Name UInt8 := {}
  order : Array DeclUnit := #[]

private partial def walkClosure (env : Environment) (nm : Name) :
    StateT ClosureSt (Except String) Unit := do
  let (key, unit) ← liftM (canonicalUnitKey env nm)
  if (← get).color[key]?.getD 0 != 0 then return ()
  modify fun st => { st with color := st.color.insert key 1 }
  for dep in unitDeps unit do walkClosure env dep
  modify fun st => { st with color := st.color.insert key 2, order := st.order.push unit }

private def collectClosure (env : Environment) (targets : List Name) :
    Except String (Array DeclUnit) := do
  let (_, st) ← (targets.forM (walkClosure env)).run {}
  return st.order

private def encodeCVal (name : Name) (lparams : List Name) (type : Expr) : LksfEncM ByteArray := do
  let ni ← internName name; let lpis ← lparams.mapM internName; let ti ← internExpr type
  return pushU32LE (pushIdxList (pushU32LE ByteArray.empty ni) lpis) ti

private def encodeHints : ReducibilityHints → Nat × Nat
  | .opaque => (0, 0) | .abbrev => (1, 0) | .regular h => (2, h.toNat)

private def encodeSafety : DefinitionSafety → Nat
  | .unsafe => 0 | .safe => 1 | .partial => 2

private def encodeDeclUnit (u : DeclUnit) : LksfEncM ByteArray := do
  match u with
  | .axU nm lps ty iu =>
    let cv ← encodeCVal nm lps ty
    return pushU8 ((pushU8 ByteArray.empty 0) ++ cv) (if iu then 1 else 0)
  | .defnU v =>
    let cv ← encodeCVal v.name v.levelParams v.type
    let vi ← internExpr v.value
    let (hk, hh) := encodeHints v.hints
    return pushU8 (pushU32LE (pushU8 (pushU32LE ((pushU8 ByteArray.empty 1) ++ cv) vi) hk) hh)
      (encodeSafety v.safety)
  | .thmU v =>
    let cv ← encodeCVal v.name v.levelParams v.type
    let vi ← internExpr v.value
    return pushU32LE ((pushU8 ByteArray.empty 2) ++ cv) vi
  | .opaqueU v =>
    let cv ← encodeCVal v.name v.levelParams v.type
    let vi ← internExpr v.value
    return pushU8 (pushU32LE ((pushU8 ByteArray.empty 3) ++ cv) vi) (if v.isUnsafe then 1 else 0)
  | .quotU => return pushU8 ByteArray.empty 4
  | .mutualDefU vs =>
    let mut bs := pushU32LE (pushU8 ByteArray.empty 5) vs.length
    for v in vs do
      let cv ← encodeCVal v.name v.levelParams v.type
      let vi ← internExpr v.value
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
      let ni ← internName iv.name; let ti ← internExpr iv.type
      bs := pushU8 (pushU32LE (pushU32LE bs ni) ti) (encodeIndFlags iv)
      bs := pushU32LE bs cs.length
      for c in cs do
        let cni ← internName c.name; let cti ← internExpr c.type
        bs := pushU32LE (pushU32LE bs cni) cti
    return bs

private def encodeUnitsToLksfV2 (units : Array DeclUnit) :
    Except String (ByteArray × LksfEncSt) := do
  let (declBytes, st) ← (units.mapM encodeDeclUnit).run {}
  let mut out := ByteArray.emptyWithCapacity 65536
  out := pushU32LE out lkSfV2Magic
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

/-! ## 2. Live `FastInterp.RB64` (`AVM.run`) Runner -/

private structure RunV3Result where
  rc : Nat
  hits : Nat
  leaked : Nat
  elapsedMs : Nat
  slabBytes : Nat

private def v3AuxAddr : Nat := 0x4000
private def v3SlabAddr : Nat := 0x10000
private def v3SmallSlabLen : Nat := 524288     -- 512 KiB fast arena for small closures
private def v3BigSlabLen : Nat := 3145728      -- 3 MiB arena for >40 KB 200-500-decl closures
private def v3InAddr : Nat := 0x2000_0000
private def v3RoBaseNat : Nat := 0x1000_0000

private def readU64Mem (m : Mem 64) (addr : BitVec 64) : Nat :=
  let bs := (List.range 8).map fun k => (m[addr + BitVec.ofNat 64 k]?).getD 0
  bs.foldr (fun b acc => b.toNat + 256 * acc) 0

private def mkSlabMem (slabLen : Nat) (roBs : List UInt8) : Mem 64 :=
  let slab : Mem 64 :=
    (List.replicate slabLen (0 : UInt8)).At (BitVec.ofNat 64 v3SlabAddr)
  slab.union (roBs.At (BitVec.ofNat 64 v3RoBaseNat))

private def runV3RB64 (prog : FastInterp.Prog) (baseMem : Mem 64)
    (slabLen : Nat) (fileBA : ByteArray) (budgetPacked : Nat)
    (stepCap : Nat := 400000000) : IO RunV3Result := do
  let fileBs := fileBA.data.toList
  let m0 := (baseMem.union (fileBs.At (BitVec.ofNat 64 v3InAddr))).union
    ((List.replicate 64 (0 : UInt8)).At (BitVec.ofNat 64 v3AuxAddr))
  let args : List UInt64 :=
    [ UInt64.ofNat v3SlabAddr, UInt64.ofNat slabLen, UInt64.ofNat v3InAddr
    , UInt64.ofNat fileBs.length, UInt64.ofNat v3AuxAddr, UInt64.ofNat budgetPacked ]
  let t0 ← IO.monoMsNow
  match FastInterp.AVM.run prog stepCap
      (FastInterp.AVM.init prog "lk_sf_v3_check_single_file_std3_budget" args m0) with
  | .done vs mF =>
    let t1 ← IO.monoMsNow
    let [rc] := vs | throw (IO.userError "RB64 return arity mismatch")
    return { rc := rc.toNat, hits := readU64Mem mF (BitVec.ofNat 64 v3AuxAddr)
           , leaked := readU64Mem mF (BitVec.ofNat 64 (v3SlabAddr + 1576))
           , elapsedMs := t1 - t0, slabBytes := slabLen }
  | .outOfFuel =>
    let t1 ← IO.monoMsNow
    return { rc := 99, hits := 0, leaked := 0, elapsedMs := t1 - t0, slabBytes := slabLen }
  | .trap => throw (IO.userError s!"RB64 AVM trapped (len={fileBA.size})")

/-! ## 3. Compiled C99 (`PrintC.ppTModule` + `cc -O2`) Harness (64 MiB Slab + Exact HWM) -/

private structure CRunResult where
  rc : Nat
  leaked : Nat
  elapsedMs : Nat
  fuelHwm : Nat
  recDepthHwm : Nat

private def cHarnessMain : String := "
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000ULL + (uint64_t)ts.tv_nsec / 1000000ULL;
}

static uint64_t run_one(uint8_t *slab, size_t slab_len, const uint8_t *buf, size_t len,
                        uint64_t rd, uint64_t fl, uint64_t *out_leaked) {
  memset(slab, 0, 2048);
  uint64_t hits = 0;
  uint64_t bud = (rd << 32) | fl;
  uint64_t rc = lk_sf_v3_check_single_file_std3_budget(
      (uint64_t)(uintptr_t)slab, (uint64_t)slab_len,
      (uint64_t)(uintptr_t)buf, (uint64_t)len,
      (uint64_t)(uintptr_t)&hits, bud);
  uint64_t leaked = 0;
  memcpy(&leaked, slab + 1576, sizeof(uint64_t));
  *out_leaked = leaked;
  return rc;
}

int main(int argc, char **argv) {
  if (argc < 4) {
    fprintf(stderr, \"usage: %s <run|hwm> <file> <slab_mb> [rd fl]\\n\", argv[0]);
    return 2;
  }
  const char *mode = argv[1];
  const char *path = argv[2];
  size_t slab_len = (size_t)strtoull(argv[3], NULL, 10) * 1024ULL * 1024ULL;
  uint64_t rd_arg = (argc >= 5) ? strtoull(argv[4], NULL, 10) : 128ULL;
  uint64_t fl_arg = (argc >= 6) ? strtoull(argv[5], NULL, 10) : 65536ULL;
  FILE *f = fopen(path, \"rb\");
  if (!f) { perror(\"fopen\"); return 3; }
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  fseek(f, 0, SEEK_SET);
  uint8_t *buf = (uint8_t *)malloc((size_t)(sz > 0 ? sz : 1));
  if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) { fclose(f); free(buf); return 4; }
  fclose(f);
  uint8_t *slab = (uint8_t *)calloc(1, slab_len);
  if (!slab) { free(buf); return 5; }
  uint64_t t0 = now_ms(), leaked = 0;
  uint64_t rc = run_one(slab, slab_len, buf, (size_t)sz, rd_arg, fl_arg, &leaked);
  uint64_t dt = now_ms() - t0;
  uint64_t fl_hwm = 0, rd_hwm = 0;
  if (strcmp(mode, \"hwm\") == 0 && rc == 0ULL) {
    uint64_t lo = 1, hi = rd_arg, lk2 = 0;
    while (lo < hi) {
      uint64_t mid = (lo + hi) / 2;
      if (run_one(slab, slab_len, buf, (size_t)sz, mid, fl_arg, &lk2) == 0ULL) hi = mid;
      else lo = mid + 1;
    }
    rd_hwm = lo;
    lo = 1; hi = fl_arg;
    while (lo < hi) {
      uint64_t mid = (lo + hi) / 2;
      if (run_one(slab, slab_len, buf, (size_t)sz, rd_arg, mid, &lk2) == 0ULL) hi = mid;
      else lo = mid + 1;
    }
    fl_hwm = lo;
    if (run_one(slab, slab_len, buf, (size_t)sz, rd_hwm, fl_hwm, &lk2) != 0ULL || lk2 != 0ULL) {
      free(slab); free(buf); return 6;
    }
    if (rd_hwm > 1 && run_one(slab, slab_len, buf, (size_t)sz, rd_hwm - 1, fl_arg, &lk2) == 0ULL) {
      free(slab); free(buf); return 7;
    }
    if (fl_hwm > 1 && run_one(slab, slab_len, buf, (size_t)sz, rd_arg, fl_hwm - 1, &lk2) == 0ULL) {
      free(slab); free(buf); return 8;
    }
  }
  printf(\"%llu %llu %llu %llu %llu\\n\",
      (unsigned long long)rc, (unsigned long long)leaked,
      (unsigned long long)dt, (unsigned long long)fl_hwm, (unsigned long long)rd_hwm);
  free(slab); free(buf);
  return 0;
}
"

private def buildCRunner (tmpDir : System.FilePath) : IO System.FilePath := do
  IO.FS.createDirAll tmpDir
  let cSrc ← match PrintC.ppTModule lkSfV3FullMod with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"PrintC.ppTModule failed: {e}")
  let cPath := tmpDir / "lk_sf_v3_runner.c"
  let binPath := tmpDir / "lk_sf_v3_runner"
  IO.FS.writeFile cPath (cSrc ++ cHarnessMain)
  let cwd ← IO.currentDir
  let rtInc := (cwd / "LeanQbe" / "T" / "Runtime").toString
  let out ← IO.Process.output {
    cmd := "cc"
    args := #["-O2", "-std=c99", "-D_POSIX_C_SOURCE=200809L", s!"-I{rtInc}",
              "-Wno-unused-function", "-Wno-unused-variable", "-Wno-unused-parameter",
              cPath.toString, "-o", binPath.toString]
  }
  if out.exitCode != 0 then
    throw (IO.userError s!"cc -O2 failed ({out.exitCode}):\n{out.stderr}")
  return binPath

private def runCRunner (binPath lks2Path : System.FilePath) (mode : String)
    (slabMb : Nat := 64) (rd : Nat := 128) (fl : Nat := 65536) : IO CRunResult := do
  let out ← IO.Process.output {
    cmd := binPath.toString
    args := #[mode, lks2Path.toString, toString slabMb, toString rd, toString fl]
  }
  if out.exitCode != 0 then
    throw (IO.userError s!"C runner exited {out.exitCode}: {out.stderr}")
  let parts := out.stdout.trimAscii.toString.splitOn " "
  match parts.map String.toNat? with
  | [some rc, some lk, some ms, some fh, some rh] =>
    return { rc := rc, leaked := lk, elapsedMs := ms, fuelHwm := fh, recDepthHwm := rh }
  | _ => throw (IO.userError s!"Unexpected C runner output: {out.stdout}")

private def bisectFailureC (binPath tmpDir : System.FilePath) (units : Array DeclUnit) :
    IO (Option (Nat × DeclUnit × CRunResult × Nat × Nat)) := do
  let prefPath := tmpDir / "bisect_prefix.lks2"
  let checkK (k : Nat) (mode : String := "run") : IO CRunResult := do
    let (bs, _) ← IO.ofExcept (encodeUnitsToLksfV2 (units.extract 0 k))
    IO.FS.writeBinFile prefPath bs
    runCRunner binPath prefPath mode 64 v3MaxRecDepth v3MaxFuel
  let mut lo : Nat := 1
  let mut hi : Nat := units.size
  let mut failRes ← checkK units.size
  if failRes.rc == 0 then return none
  while lo < hi do
    let mid := (lo + hi) / 2
    let r ← checkK mid
    if r.rc == 0 then lo := mid + 1 else hi := mid; failRes := r
  if failRes.rc == 0 then failRes ← checkK lo
  let (pFl, pRd) ←
    if lo > 1 then
      let pr ← checkK (lo - 1) "hwm"
      pure (pr.fuelHwm, pr.recDepthHwm)
    else pure (0, 0)
  let some u := units[lo - 1]? | return none
  return some (lo - 1, u, failRes, pFl, pRd)

/-! ## 4. Live 7-Closure `fuel = 65536` Benchmark & Parity Verification -/

#eval show CoreM Unit from do
  let env := (← getEnv).setExporting false
  let privMods : Array Name :=
    #[ `LeanQbe.T.Examples.Bitblast.Ref.BVProg
     , `LeanQbe.T.Examples.Bitblast.Ref.Aig
     , `LeanQbe.T.Examples.Native.NativeBvSolveProc ]
  let privEnv ← loadPrivateEnv privMods
  let pid ← IO.Process.getPID
  let tmpDir : System.FilePath := s!"/tmp/lk_sf_v3_fuel65k_{pid}"
  try
    let tC0 ← IO.monoMsNow
    let cBin ← buildCRunner tmpDir
    let tC1 ← IO.monoMsNow
    IO.println s!"[PrintC + cc -O2] compiled lkSfV3FullMod in {tC1 - tC0}ms"
    let targets : List (String × Environment × List Name × Bool) :=
      [ ("SingleFile.Codec.SfDeclEnc", env, [``SfDeclEnc], false)
      , ("Init.Nat.add", privEnv, [``Nat.add], true)
      , ("Init.BitVec", privEnv, [``BitVec], true)
      , ("NativeBvSolveProc.bvSolveBufDom_of_len_le", privEnv,
          [``LeanQbe.T.Examples.Native.NativeBvSolveProc.bvSolveBufDom_of_len_le], false)
      , ("Bitblast.Ref.BVProg.wordsToBytesLE", privEnv, [``BVProg.wordsToBytesLE], false)
      , ("Bitblast.Ref.BVProg.parseWords", privEnv, [``BVProg.parseWords], false)
      , ("Bitblast.Ref.Aig.Wf", privEnv,
          [``LeanQbe.T.Examples.Bitblast.Ref.Aig.Wf], false) ]
    IO.println "=== LIVE S3-H: KernelV3 fuel=65536 rec_depth=128 (PrintC -O2 + FastInterp.RB64) ==="
    let mut encoded : Array (String × Array DeclUnit × ByteArray × Nat × CRunResult) := #[]
    for (label, useEnv, nms, mustPass) in targets do
      let units ← IO.ofExcept (collectClosure useEnv nms)
      let (bs, encSt) ← IO.ofExcept (encodeUnitsToLksfV2 units)
      let fPath := tmpDir / "case.lks2"
      IO.FS.writeBinFile fPath bs
      let cRes ← runCRunner cBin fPath "hwm" 64 v3MaxRecDepth v3MaxFuel
      if cRes.leaked != 0 then
        throwError "{label}: C runner leaked {cRes.leaked} objs (rc={cRes.rc})"
      if mustPass && cRes.rc != 0 then
        throwError "{label}: expected PASS at fuel=65536, got rc={cRes.rc}"
      if cRes.rc == 0 then
        IO.println s!"  [C -O2] PASS {label}: decls={units.size} exprs={encSt.exprs.size} \
          bytes={bs.size} rc=0 leaked=0 hwm=(fuel={cRes.fuelHwm}, rec_depth={cRes.recDepthHwm}) \
          c={cRes.elapsedMs}ms"
      else
        match ← bisectFailureC cBin tmpDir units with
        | none => throwError "{label}: inconsistent bisect"
        | some (idx, failU, fRes, pFl, pRd) =>
          if fRes.leaked != 0 then
            throwError "{label}: bisect leak ({fRes.leaked})"
          IO.println s!"  [C -O2] BLOCKED {label}: decls={units.size} exprs={encSt.exprs.size} \
            bytes={bs.size} rc={cRes.rc}({decodeKernelErr cRes.rc}) leaked=0 \
            first_fail=#{idx + 1}/{units.size} {failU.repName} [{failU.kindTag}] \
            fail_rc={fRes.rc}({decodeKernelErr fRes.rc}) \
            prefix_pass={idx} prefix_hwm=(fuel={pFl}, rec_depth={pRd}) c={cRes.elapsedMs}ms"
      encoded := encoded.push (label, units, bs, encSt.exprs.size, cRes)
    let tR0 ← IO.monoMsNow
    let prog ← match FastInterp.RB64.compileModuleRoOptPar lkSfV3FullMod
        (roBase := UInt64.ofNat v3RoBaseNat) (workers := 16) with
      | .ok p => pure p
      | .error e => throwError "RB64 compile failed: {repr e}"
    let (roBA, _, _) ← match FastInterp.materializeRodataBytes lkSfV3FullMod
        (UInt64.ofNat v3RoBaseNat) with
      | .ok r => pure r
      | .error e => throwError "materializeRodataBytes failed: {e}"
    let roBs := roBA.data.toList
    let smallMem := mkSlabMem v3SmallSlabLen roBs
    let bigMem := mkSlabMem v3BigSlabLen roBs
    let tR1 ← IO.monoMsNow
    IO.println s!"[FastInterp.RB64] compiled lkSfV3FullMod (ro={roBA.size}B) in {tR1 - tR0}ms"
    for (label, units, bs, nExprs, cRes) in encoded do
      let (useMem, useSlab) :=
        if bs.size > 40000 then (bigMem, v3BigSlabLen) else (smallMem, v3SmallSlabLen)
      let rbRes ← runV3RB64 prog useMem useSlab bs v3Budget65K
      if rbRes.leaked != 0 then
        throwError "{label}: RB64 leaked {rbRes.leaked} objs (rc={rbRes.rc})"
      if rbRes.rc != cRes.rc then
        throwError "{label}: RB64/C rc mismatch: RB64={rbRes.rc} vs C={cRes.rc}"
      if cRes.rc == 0 then
        if bs.size <= 40000 then
          let exactBud := (cRes.recDepthHwm <<< 32) ||| cRes.fuelHwm
          let rbHwmOk ← runV3RB64 prog useMem useSlab bs exactBud
          if rbHwmOk.rc != 0 || rbHwmOk.leaked != 0 then
            throwError "{label}: RB64 failed at exact HWM ({cRes.fuelHwm},{cRes.recDepthHwm})"
        IO.println s!"  [RB64] PASS {label}: decls={units.size} exprs={nExprs} \
          bytes={bs.size} rc=0 leaked=0 hwm=(fuel={cRes.fuelHwm}, rec_depth={cRes.recDepthHwm}) \
          rb64={rbRes.elapsedMs}ms slab={rbRes.slabBytes / 1024}KiB"
      else
        IO.println s!"  [RB64] PARITY BLOCKED {label}: rc={rbRes.rc}({decodeKernelErr rbRes.rc}) \
          leaked=0 rb64={rbRes.elapsedMs}ms slab={rbRes.slabBytes / 1024}KiB"
    IO.println "SF_E6_V3_REPO_FUEL65K_TEST_DONE"
  finally
    let _ ← IO.Process.output { cmd := "rm", args := #["-rf", tmpDir.toString] }

end

end LeanQbeTest.T.Lk4fSfV3RepoFuel65KTest
