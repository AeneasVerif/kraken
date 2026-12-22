/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean.Util.Path
import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.PrintC
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.EntryRo
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.BVProgInitBridge
import LeanQbe.T.Examples.Kissat.Spec.Core
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Budget
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
import LeanQbeTest.T.Lk4fSfV3BudgetX64Img
meta import Lean
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Native.RealizeRo
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
meta import LeanQbe.T.Examples.Bitblast.Proofs.BVProgInitBridge
meta import LeanQbe.T.Examples.Kissat.Spec.Core
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Budget
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
meta import LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
meta import LeanQbeTest.T.Lk4fSfV3BudgetX64Emit
meta import LeanQbeTest.T.Lk4fSfV3BudgetX64Img
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Native x86-64 CPU Execution & Benchmark (`Lk4fSfV3BudgetX64NativeTest`)

Strictly X64-isolated (`checkEnvNoArm`), `0` `public import`s, `<= std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`:
Materializes the EXACT `byteSemRoRel8M`-certified `1,494`-fn `KernelV3Budget` + 6-solver x86-64
`RoCodeImage` (`729,296 B`), maps it natively onto the x86-64 CPU via `W^X` `mmap`/`mprotect` +
`12` `.data.rel.ro` relocations + `16 MiB` stack `pthread`, and executes NATIVELY on:
1. ALL **7/7 real 8-to-501-decl repo closures** at `(rec_depth = 64, fuel = 65536)` with
   Native x86-64 vs `PrintC -O2` vs `FastInterp.RB64` latency comparison (`rc = 0, leaked = 0`);
2. **`bs_kissat`** (`rc = 0, hits = 1, leaked = 0`) + **9 `bv_decide_qbe` BitVec UNSAT circuits**
   + **9-circuit bundle** (`rc = 0, hits = 9, leaked = 0`) + **2 SAT rejections** (`rc = 3`);
3. ALL **8/8 adversarial soundness exploits** (`rc != 0, hits = 0, leaked = 0`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3BudgetX64NativeTest

open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Budget
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
open LeanQbeTest.T.Lk4fSfV3BudgetX64Emit
open LeanQbeTest.T.Lk4fSfV3BudgetX64Img

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV3BudgetX64NativeTest"

/-! ## 4. Tiny Proof-Term Fixtures for `raw_mdata_rejected` & `IndFlags` Exploits -/

private theorem v3b_ptt_eq_refl_succ :
    ∀ n : Nat, Eq (Nat.succ n) (Nat.succ n) := fun n => Eq.refl (Nat.succ n)

private theorem v3b_ptt_imp_trans {P Q R : Prop} (h1 : P → Q) (h2 : Q → R) : P → R :=
  fun hp => h2 (h1 hp)

private theorem v3b_ptt_false_elim_prop {P : Prop} (h : False) : P :=
  False.rec (fun _ => P) h

meta section

open Lean

/-! ## 1. `Lean.Environment → LKSF v2 ("LKS2" + IndFlags)` Dependency-Closure Exporter -/

private def lkSfV1Magic : Nat := 0x46534B4C -- "LKSF" LE
private def lkSfV2Magic : Nat := 0x32534B4C -- "LKS2" LE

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
  | 14 => "FUEL_EXHAUSTED" | 15 => "OOM" | 16 => "DEEP_REC_OR_UNIV" | n => s!"ERR_{n}"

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
  mdataStripped : Nat := 0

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

private partial def internExpr (stripMData : Bool) (e : Expr) : LksfEncM Nat := do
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
      if stripMData then
        modify fun st => { st with mdataStripped := st.mdataStripped + 1 }
        internExpr stripMData inner
      else
        let ei ← internExpr stripMData inner
        internExprKey (.mdata ei) (pushU32LE (pushU8 ByteArray.empty 13) ei)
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

private def appendBA (dst src : ByteArray) : ByteArray := Id.run do
  let mut d := dst
  for i in [:src.size] do d := d.push (src.get! i)
  return d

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
  for nb in st.names do out := appendBA out nb
  for lb in st.levels do out := appendBA out lb
  for eb in st.exprs do out := appendBA out eb
  for db in declBytes do out := appendBA out db
  return (out, st)

private def loadPrivateEnv (mods : Array Name) : IO Environment := do
  let sp ← searchPathRef.get
  if sp.isEmpty then initSearchPath (← findSysroot)
  let imps := mods.map fun m =>
    { module := m, importAll := true, isExported := true, isMeta := false }
  return (← importModules imps {} (level := .private)).setExporting false

/-! ## 2. Security Exploit Payloads (`leaked == 0` under Default & High Budgets) -/

private def bsFakeNonemptyChoiceFalse : List UInt8 :=
  encLksfStream
    [ .anon, .str 0 "False", .str 0 "Nonempty", .str 0 "Classical", .str 3 "choice"
    , .str 0 "boom", .str 0 "u", .str 0 "α", .str 0 "p", .str 0 "hp", .str 0 "h" ]
    [.zero, .param 6]
    [ .sort 0, .sort 1, .bvar 0, .bvar 1, .forallE 7 1 0, .forallE 9 2 3, .forallE 8 0 5
    , .lam 7 1 6, .const 2 [1], .app 8 2, .forallE 10 9 3, .forallE 7 1 10, .const 1 []
    , .const 4 [0], .app 13 12, .lam 9 2 2, .lam 8 0 15, .app 14 16 ]
    [ .inductDecl [] 0 0 [(1, 0, [])], .defnDecl 2 [6] 4 7 2 1 1
    , .axDecl 4 [6] 11 0, .thmDecl 5 [] 12 17 ]

private def bsFakeEqIffPropextFalse : List UInt8 :=
  encLksfStream
    [ .anon, .str 0 "False", .str 0 "Iff", .str 0 "Eq", .str 0 "propext", .str 0 "boom"
    , .str 0 "u", .str 0 "α", .str 0 "a", .str 0 "b", .str 0 "p", .str 0 "hp", .str 0 "h" ]
    [.zero, .succ 0, .param 6]
    [ .sort 0, .sort 2, .bvar 0, .bvar 1, .bvar 2, .const 1 [], .forallE 9 0 0, .forallE 8 0 6
    , .forallE 11 2 3, .forallE 10 0 8, .lam 9 0 9, .lam 8 0 10, .forallE 9 3 0, .forallE 8 2 12
    , .forallE 7 1 13, .lam 9 3 5, .lam 8 2 15, .lam 7 1 16, .const 2 [], .app 18 3, .app 19 2
    , .const 3 [1], .app 21 0, .app 22 4, .app 23 3, .forallE 12 20 24, .forallE 9 0 25
    , .forallE 8 0 26, .const 4 [], .app 28 5, .app 29 5, .lam 11 2 2, .lam 10 0 31, .app 30 32 ]
    [ .inductDecl [] 0 0 [(1, 0, [])], .defnDecl 2 [] 7 11 2 1 1, .defnDecl 3 [6] 14 17 2 1 1
    , .axDecl 4 [] 27 0, .thmDecl 5 [] 5 33 ]

private def bsUnsafeDefBadLoop : List UInt8 :=
  encLksfStream
    [.anon, .str 0 "False", .str 0 "badLoop"] [.zero] [.sort 0, .const 1 [], .const 2 []]
    [.inductDecl [] 0 0 [(1, 0, [])], .defnDecl 2 [] 1 2 2 1 0]

private def bs_kissat_evil_ba_wrapper : List UInt8 :=
  let names := kwBaseNames "mk_bv_unsat" "kissat_unsat_ok" ++
    [.str 0 "evilBA", .str 0 "evil_20_eq_10"]
  let baseExprs :=
    kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 0 20
  let extra : List KwExprEnc :=
    [ .base (.lam 17 2 31), .base (.const 26 []), .base (.litNatBig kissatSatProgNat)
    , .base (.app 85 86), .base (.app 62 87), .base (.app 88 33), .base (.app 89 34)
    , .base (.app 90 71), .base (.litNat 10), .base (.app 78 91), .base (.app 93 92)
    , .base (.app 82 92) ]
  kwEncLksfStream names kwBaseLevels (baseExprs ++ extra)
    (kwBasePreludeDecls ++ [.defnDecl 26 [] 8 84 2 1 1, .thmDecl 27 [] 94 95])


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
  let xs := extractBits a
  let ys := extractBits b
  let mut c := w0
  let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let (s, c') := fullAdder (xs.getD i w0) (ys.getD i w0) c
    out := out.push s
    c := c'
  return joinBitsAux out 0 w

private def bvRcaAddBug {w : Nat} (a b : BVExpr w) (bugBit : Nat := 3) : BVExpr w := Id.run do
  let xs := extractBits a
  let ys := extractBits b
  let mut c := w0
  let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let (s, c') := fullAdder (xs.getD i w0) (ys.getD i w0) (if i == bugBit then w0 else c)
    out := out.push s
    c := c'
  return joinBitsAux out 0 w

private def bvClaAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w := Id.run do
  let blk := max 1 blk
  let xs := extractBits a
  let ys := extractBits b
  let mut c := w0
  let mut out := Array.emptyWithCapacity w
  let nBlocks := (w + blk - 1) / blk
  for blkIdx in [:nBlocks] do
    let off := blkIdx * blk
    let len := min blk (w - off)
    let mut ps := Array.emptyWithCapacity len
    let mut gs := Array.emptyWithCapacity len
    for j in [:len] do
      let xi := xs.getD (off + j) w0
      let yi := ys.getD (off + j) w0
      ps := ps.push (wXor xi yi)
      gs := gs.push (wAnd xi yi)
    let mut cs := Array.emptyWithCapacity (len + 1)
    cs := cs.push c
    for j in [:len] do
      let mut term := c
      for k in [:j + 1] do
        term := wAnd (ps.getD (j - k) w0) term
      let mut curG := gs.getD j w0
      for m in [:j] do
        let mut acc := gs.getD m w0
        for k in [m + 1 : j + 1] do
          acc := wAnd (ps.getD k w0) acc
        curG := wOr curG acc
      cs := cs.push (wOr curG term)
    for j in [:len] do
      out := out.push (wXor (ps.getD j w0) (cs.getD j w0))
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

private def nb5UnivLevels : List SfLevelEnc :=
  [.zero, .succ 0, .param 22]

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

private def benchNatLimbs64 (n : Nat) : List Nat :=
  let rec go (k : Nat) (acc : List Nat) : List Nat :=
    if h : k = 0 then acc.reverse
    else go (k / 0x10000000000000000) ((k % 0x10000000000000000) :: acc)
  termination_by k
  decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
  if n == 0 then [0] else go n []

private def kwEncExprFull : KwExprEnc → List UInt8
  | .base (.litNatBig n) =>
    let ls := benchNatLimbs64 n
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


/-! ## 5. Native x86-64 `W^X` `mmap`/`mprotect` + `PrintC -O2` + `RB64` Runners -/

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
    , "typedef uint64_t (*sf_v3b_budget_fn)("
    , "    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);"
    , "typedef uint64_t (*sf_v3b_arena_fn)("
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
    , "  sf_v3b_budget_fn fn_budget = (sf_v3b_budget_fn)(void *)(ctx->base + ctx->budget_off);"
    , "  sf_v3b_arena_fn fn_arena = (sf_v3b_arena_fn)(void *)(ctx->base + ctx->arena_off);"
    , "  const size_t slab_len = 64ULL * 1024ULL * 1024ULL;"
    , "  uint8_t *slab = (uint8_t *)mmap(NULL, slab_len, PROT_READ | PROT_WRITE,"
    , "                                  MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);"
    , "  if (slab == MAP_FAILED) { perror(\"mmap slab\"); exit(20); }"
    , "  size_t mv_len = 0;"
    , "  uint8_t *mv_buf = read_all(ctx->mv_path, &mv_len);"
    , "  FILE *mf = fopen(ctx->manifest_path, \"r\");"
    , "  if (!mf) { perror(\"open manifest\"); exit(21); }"
    , "  char line[1024];"
    , "  while (fgets(line, sizeof(line), mf)) {"
    , "    char name[128], mode[32], fpath[512];"
    , "    uint64_t budget_packed = 0;"
    , "    int expect_ok = 0, expect_hits = 0, iters = 1;"
    , "    if (sscanf(line, \"%127s %31s %\" SCNu64 \" %d %d %d %511s\","
    , "               name, mode, &budget_packed, &expect_ok, &expect_hits,"
    , "               &iters, fpath) != 7) continue;"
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
    , "      if (expect_ok && rc != 0ULL) {"
    , "        fprintf(stderr, \"FAIL %s: expected rc=0 got %\" PRIu64 \"\\n\", name, rc);"
    , "        exit(31);"
    , "      }"
    , "      if (!expect_ok && rc == 0ULL) {"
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
    , "    free(fbuf);"
    , "  }"
    , "  fclose(mf); free(mv_buf); munmap(slab, slab_len);"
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
    , "  if (pthread_attr_setstacksize(&attr, 16ULL * 1024ULL * 1024ULL) != 0) {"
    , "    perror(\"pthread_attr_setstacksize\"); return 16;"
    , "  }"
    , "  BenchCtx ctx = { base, budget_off, arena_off, manifest_path, mv_path };"
    , "  if (pthread_create(&th, &attr, bench_worker, &ctx) != 0) {"
    , "    perror(\"pthread_create\"); return 17;"
    , "  }"
    , "  pthread_join(th, NULL); pthread_attr_destroy(&attr);"
    , "  munmap(base, map_len);"
    , "  printf(\"NATIVE_X64_V3B_ALL_OK relocs=%d\\n\", n_relocs);"
    , "  return 0;"
    , "}" ] ++ "\n"

private def mkPrintCRunnerC : String :=
  String.intercalate "\n"
    [ "#define _POSIX_C_SOURCE 200809L"
    , "#include <inttypes.h>"
    , "#include <stdint.h>"
    , "#include <stdio.h>"
    , "#include <stdlib.h>"
    , "#include <string.h>"
    , "#include <time.h>"
    , "#include \"v3b.h\""
    , "static uint64_t ns_now(void) {"
    , "  struct timespec ts;"
    , "  clock_gettime(CLOCK_MONOTONIC, &ts);"
    , "  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;"
    , "}"
    , "static uint8_t *read_all(const char *path, size_t *out_len) {"
    , "  FILE *f = fopen(path, \"rb\");"
    , "  if (!f) { fprintf(stderr, \"fopen failed: %s\\n\", path); exit(2); }"
    , "  if (fseek(f, 0, SEEK_END) != 0) exit(3);"
    , "  long sz = ftell(f); if (sz < 0) exit(4); rewind(f);"
    , "  uint8_t *buf = (uint8_t *)malloc((size_t)sz + 1); if (!buf) exit(5);"
    , "  if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) exit(6);"
    , "  fclose(f); *out_len = (size_t)sz; return buf;"
    , "}"
    , "int main(int argc, char **argv) {"
    , "  if (argc != 3) return 1;"
    , "  const size_t slab_len = 64ULL * 1024ULL * 1024ULL;"
    , "  uint8_t *slab = (uint8_t *)calloc(1, slab_len); if (!slab) return 2;"
    , "  uint64_t budget = strtoull(argv[2], NULL, 10);"
    , "  FILE *mf = fopen(argv[1], \"r\"); if (!mf) return 3;"
    , "  char line[1024];"
    , "  while (fgets(line, sizeof(line), mf)) {"
    , "    char name[128], fpath[512]; int iters = 1;"
    , "    if (sscanf(line, \"%127s %d %511s\", name, &iters, fpath) != 3) continue;"
    , "    size_t flen = 0; uint8_t *fbuf = read_all(fpath, &flen);"
    , "    uint64_t rc = 0, hits = 0, leaked = 0, min_ns = UINT64_MAX;"
    , "    for (int it = 0; it < iters; it++) {"
    , "      memset(slab, 0, slab_len); uint64_t out_hits = 0, t0 = ns_now();"
    , "      rc = lk_sf_v3b_check_single_file_std3_budget("
    , "          (uint64_t)(uintptr_t)slab, (uint64_t)slab_len,"
    , "          (uint64_t)(uintptr_t)fbuf, (uint64_t)flen,"
    , "          (uint64_t)(uintptr_t)&out_hits, budget);"
    , "      uint64_t dt = ns_now() - t0;"
    , "      memcpy(&leaked, slab + 1576, 8); hits = out_hits;"
    , "      if (dt < min_ns) min_ns = dt;"
    , "      if (rc != 0ULL || leaked != 0ULL) {"
    , "        fprintf(stderr, \"PRINTC FAIL %s rc=%\" PRIu64 \" leaked=%\" PRIu64 \"\\n\","
    , "                name, rc, leaked); return 4;"
    , "      }"
    , "    }"
    , "    printf(\"PRINTC %s %\" PRIu64 \" %\" PRIu64 \" %\" PRIu64 \"\\n\","
    , "           name, rc, hits, min_ns);"
    , "    free(fbuf);"
    , "  }"
    , "  fclose(mf); free(slab); return 0;"
    , "}" ] ++ "\n"

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (rc={out.exitCode}):\n{out.stderr}\n{out.stdout}")
  return out.stdout

private def resolveCc : IO String := do
  let cc := (← IO.getEnv "CC").getD ""
  return if cc.isEmpty then "gcc" else cc

private def fmtMs (ns : Nat) : String :=
  let ms100 := ns / 10000
  s!"{ms100 / 100}.{if ms100 % 100 < 10 then "0" else ""}{ms100 % 100}ms"

private def readU64Mem (m : Mem 64) (addr : BitVec 64) : Nat := Id.run do
  let mut acc : Nat := 0
  for i in [:8] do
    let b := (m[addr + BitVec.ofNat 64 i]?).getD 0
    acc := acc ||| (b.toNat <<< (8 * i))
  return acc

private def v3bKissatMod : LeanQbe.T.Module :=
  let roEntry : NativeBinTableEntry :=
    { roNameSym := "lk_sf_v3b_ro_bv_solve"
    , triggerName := "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"
    , fnSym := "bv_solve_bytes_buf"
    , maxWorkCap := 262144
    , outLen := 0 }
  { fns := lkSfV3BudgetFullMod.fns ++ bvSolveBufUnit.mod.fns
  , externs := []
  , exits := []
  , rodata := mkLkSfV2NativeBinRodataDefs "lk_sf_native_bin_table" [roEntry] mv_kissat }

private def rbSlabAddr : Nat := 0x10000
private def rbAuxAddr : Nat := 0x3000_0000
private def rbInAddr : Nat := 0x2000_0000
private def rbRoBaseNat : Nat := 0x1000_0000
private def rbSmallSlabLen : Nat := 524288

private def runRB64Budget (prog : FastInterp.Prog) (baseMem : Mem 64) (slabLen : Nat)
    (fileBA : ByteArray) (budgetPacked : Nat) (stepCap : Nat := 120000000) :
    IO (Nat × Nat × Nat × Nat) := do
  let fileBs := fileBA.data.toList
  let m0 := (baseMem.union (fileBs.At (BitVec.ofNat 64 rbInAddr))).union
    ((List.replicate 64 (0 : UInt8)).At (BitVec.ofNat 64 rbAuxAddr))
  let args : List UInt64 :=
    [ UInt64.ofNat rbSlabAddr, UInt64.ofNat slabLen, UInt64.ofNat rbInAddr
    , UInt64.ofNat fileBs.length, UInt64.ofNat rbAuxAddr, UInt64.ofNat budgetPacked ]
  let t0 ← IO.monoMsNow
  match FastInterp.AVM.run prog stepCap
      (FastInterp.AVM.init prog "lk_sf_v3b_check_single_file_std3_budget" args m0) with
  | .done vs mF =>
    let t1 ← IO.monoMsNow
    let [rc] := vs | throw (IO.userError "RB64 arity mismatch")
    return (rc.toNat, readU64Mem mF (BitVec.ofNat 64 rbAuxAddr),
      readU64Mem mF (BitVec.ofNat 64 (rbSlabAddr + 1576)), t1 - t0)
  | .outOfFuel =>
    let t1 ← IO.monoMsNow
    return (99, 0, 0, t1 - t0)
  | .trap => throw (IO.userError s!"RB64 trapped (len={fileBA.size})")

/-! ## 6. Live Native x86-64 Execution: 7 Real Closures + Kissat + 9 Circuits + 8 Exploits -/

#eval show CoreM Unit from do
  -- 1. Assemble and validate the EXACT `byteSemRoRel8M`-certified `1,494`-fn `RoCodeImage`
  let tAsm0 ← IO.monoMsNow
  let img ← match assembleX64RoCodeImage {} lkSfV3BudgetMultiBinRoExports
      lkSfV3BudgetMultiBinX64CodeComp lkSfV3BudgetMultiBinRoDefs with
    | Except.ok i => pure i
    | Except.error e => throwError "assembleX64RoCodeImage failed: {e}"
  let tAsm1 ← IO.monoMsNow
  match img.toCodeImage.checkValid lkSfV3BudgetMultiBinRoExports with
  | Except.ok _ => pure ()
  | Except.error e => throwError "CodeImage.checkValid failed: {e}"
  if !img.nxValid lkSfV3BudgetMultiBinRoExports then throwError "nxValid failed"
  if !img.relocsValid true then throwError "relocsValid failed"
  if !checkRoImgConformsAt img lkSfV3BudgetMultiBinRoDefs then
    throwError "checkRoImgConformsAt failed"
  if img.roRelocs.length != 12 then
    throwError "expected 12 .data.rel.ro relocs, got {img.roRelocs.length}"
  let some budgetOff := img.entry? "lk_sf_v3b_check_single_file_std3_budget"
    | throwError "missing lk_sf_v3b_check_single_file_std3_budget"
  let some arenaOff := img.entry? "lk_sf_v3b_check_arena_native"
    | throwError "missing lk_sf_v3b_check_arena_native"
  let mut relocLines : List String := []
  for r in img.roRelocs do
    let tgtOff ← if r.isCode then
        match img.entry? r.target with
        | some o => pure o
        | none => throwError "unresolved code reloc target {r.target}"
      else
        match img.roEntry? r.target with
        | some o => pure o
        | none => throwError "unresolved rodata reloc target {r.target}"
    relocLines := relocLines ++ [s!"{img.rodataOff + r.offset} {tgtOff} {r.addend.toInt}"]
  IO.println "=== LK4F SF-V3-BUDGET 6-SOLVER NATIVE X86-64 EXECUTION & BENCHMARK ==="
  IO.println s!"  Image certified (byteSemRoRel8M): fns=1494 exports=71 text={img.text.size}B \
    code={img.codeSize}B rodataOff={img.rodataOff}B roRelocs={img.roRelocs.length} \
    nxValid=true (asm={tAsm1 - tAsm0}ms)"
  -- 2. Collect ALL 7 real 8-to-501-decl repo closures (LKSF v2 + IndFlags)
  let env := (← getEnv).setExporting false
  let privMods : Array Name :=
    #[ `LeanQbe.T.Examples.Bitblast.Ref.BVProg
     , `LeanQbe.T.Examples.Bitblast.Ref.Aig
     , `LeanQbe.T.Examples.Native.NativeBvSolveProc ]
  let privEnv ← loadPrivateEnv privMods
  let closureSpecs : List (String × Environment × List Name × Nat) :=
    [ ("SfDeclEnc", env, [``SfDeclEnc], 10)
    , ("Init.Nat.add", privEnv, [``Nat.add], 10)
    , ("Init.BitVec", privEnv, [``BitVec], 10)
    , ("wordsToBytesLE", privEnv, [``BVProg.wordsToBytesLE], 5)
    , ("bvSolveBufDom_of_len_le", privEnv,
        [``LeanQbe.T.Examples.Native.NativeBvSolveProc.bvSolveBufDom_of_len_le], 5)
    , ("parseWords", privEnv, [``BVProg.parseWords], 3)
    , ("Aig.Wf", privEnv, [``LeanQbe.T.Examples.Bitblast.Ref.Aig.Wf], 3) ]
  let budget64_65K : Nat := (64 <<< 32) ||| 65536
  let mut closures : Array (String × Nat × Nat × Nat × ByteArray) := #[]
  for (lbl, useEnv, tgts, iters) in closureSpecs do
    let units ← IO.ofExcept (collectClosure useEnv tgts)
    let (bs, encSt) ← IO.ofExcept (encodeUnitsToLksf units true true)
    closures := closures.push (lbl, units.size, encSt.exprs.size, iters, bs)
  -- 3. Prepare 9 UNSAT + 2 SAT real `bv_decide_qbe` circuits & 9-circuit bundle
  let cfgBs := kissatFuelBytes
  let workCap : Nat := 262144
  let mvNb5 := mkNb5UnivPinsBlob
  let mut circuitCases : List (String × String × Nat × Bool × Int × Nat × ByteArray) := []
  let mut unsatClaims : List (String × List UInt8 × List UInt8 × Nat × Nat) := []
  for (cname, _, expectUnsat, expr) in realBvCases do
    let some ws := BVProg.encode expr | throwError "BVProg.encode failed: {cname}"
    let progBs := BVProg.wordsToBytesLE ws
    let lksf := mkNb5UnivLksfMulti [(s!"thm_{cname}", progBs, cfgBs, workCap, 20)]
    circuitCases := circuitCases ++
      [(s!"bv_{cname}", "arena", 0, expectUnsat, 1, 5, ⟨lksf.toArray⟩)]
    if expectUnsat then
      unsatClaims := unsatClaims ++ [(s!"thm_{cname}", progBs, cfgBs, workCap, 20)]
  let lksfBundle := mkNb5UnivLksfMulti unsatClaims
  circuitCases := circuitCases ++
    [("bv_bundle_9_unsat", "arena", 0, true, 9, 3, ⟨lksfBundle.toArray⟩)]
  -- 4. Prepare ALL 8 adversarial soundness exploits
  let v1Units ← IO.ofExcept (collectClosure env [``v3b_ptt_eq_refl_succ, ``v3b_ptt_imp_trans])
  let fUnits ← IO.ofExcept (collectClosure env [``v3b_ptt_false_elim_prop])
  let mUnits := v1Units.map fun u =>
    match u with | .thmU tv => .thmU { tv with value := .mdata {} tv.value } | o => o
  let (bsMdRaw, _) ← IO.ofExcept (encodeUnitsToLksf mUnits true false)
  let mut exploitCases : List (String × String × Nat × Bool × Int × Nat × ByteArray) :=
    [ ("exploit_evilBA", "budget", 0, false, 0, 5, ⟨bs_kissat_evil_ba_wrapper.toArray⟩)
    , ("exploit_fake_Nonempty", "budget", 0, false, 0, 5, ⟨bsFakeNonemptyChoiceFalse.toArray⟩)
    , ("exploit_fake_EqIff", "budget", 0, false, 0, 5, ⟨bsFakeEqIffPropextFalse.toArray⟩)
    , ("exploit_unsafe_badLoop", "budget", 0, false, 0, 5, ⟨bsUnsafeDefBadLoop.toArray⟩)
    , ("exploit_raw_mdata", "budget", 0, false, 0, 5, bsMdRaw) ]
  for (lbl, badFlags) in [("exploit_indflags_0x20", 0x20), ("exploit_indflags_0xFF", 0xFF),
      ("exploit_indflags_0x08", 0x08)] do
    let (bsBad, _) ← IO.ofExcept (encodeUnitsToLksf fUnits true true (some badFlags))
    exploitCases := exploitCases ++ [(lbl, "budget", 0, false, 0, 5, bsBad)]
  -- 5. Execute ALL cases NATIVELY on x86-64 CPU (`W^X` `mmap`/`mprotect` + `16 MiB` stack)
  let archOut ← runCmdChecked "uname" #["-m"]
  if archOut.trimAscii != "x86_64" then
    throwError "expected x86_64 host, got {archOut.trimAscii}"
  let pid ← IO.Process.getPID
  let dir : System.FilePath := s!"/tmp/lk4f_sf_v3b_x64_native_{pid}"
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
    let mut totalCases : Nat := 0
    for (lbl, _, _, iters, bs) in closures do
      let fp := dir / s!"cl_{lbl}.lks2"
      IO.FS.writeBinFile fp bs
      manifestLines := manifestLines ++
        [s!"cl_{lbl} budget {budget64_65K} 1 0 {iters} {fp}"]
      printCLines := printCLines ++ [s!"cl_{lbl} {iters} {fp}"]
      totalCases := totalCases + 1
    let bsKissatPath := dir / "bs_kissat.lksf"
    IO.FS.writeBinFile bsKissatPath ⟨bs_kissat.toArray⟩
    manifestLines := manifestLines ++ [s!"bs_kissat budget 0 1 1 10 {bsKissatPath}"]
    totalCases := totalCases + 1
    for (nm, md, bdg, ok, hExp, iters, bs) in circuitCases ++ exploitCases do
      let fp := dir / s!"{nm}.lksf"
      IO.FS.writeBinFile fp bs
      manifestLines := manifestLines ++
        [s!"{nm} {md} {bdg} {if ok then 1 else 0} {hExp} {iters} {fp}"]
      totalCases := totalCases + 1
    IO.FS.writeFile manifestPath (String.intercalate "\n" manifestLines ++ "\n")
    IO.FS.writeFile cPath mkNativeX64RunnerC
    let cc ← resolveCc
    let _ ← runCmdChecked cc
      #["-O2", "-Wall", "-Wextra", "-pthread", cPath.toString, "-o", binPath.toString]
    let runOut ← runCmdChecked binPath.toString
      #[ imgPath.toString, relocPath.toString, toString img.codeSize, toString img.rodataOff
       , toString budgetOff, toString arenaOff, manifestPath.toString ]
    let mut sawAllOk := false
    for ln in runOut.splitOn "\n" do
      let ln := ln.trimAscii.toString
      if ln.startsWith "NATIVE_X64_V3B_ALL_OK" then sawAllOk := true
      else if ln.startsWith "RESULT " then
        let parts := ln.splitOn " "
        if parts.length == 8 then
          nativeResults := nativeResults.insert parts[1]!
            (parts[2]!, parts[3]!.toNat!, parts[4]!.toNat!, parts[5]!.toNat!,
             parts[6]!.toNat!, parts[7]!.toNat!)
    if !sawAllOk || nativeResults.size != totalCases then
      throwError "native runner incomplete: ok={sawAllOk} got={nativeResults.size}/{totalCases}\n\
        {runOut}"
    -- 6. PrintC -O2 reference benchmark on ALL 7 closures
    let pcModSrc ← match LeanQbe.T.PrintC.ppTModule v3bKissatMod with
      | .ok s => pure s
      | .error e => throwError "PrintC.ppTModule failed: {e}"
    let pcHdrSrc ← match LeanQbe.T.PrintC.ppTHeader v3bKissatMod with
      | .ok s => pure s
      | .error e => throwError "PrintC.ppTHeader failed: {e}"
    let pcHPath := dir / "v3b.h"
    let pcModPath := dir / "v3b.c"
    let pcDrvPath := dir / "printc_drv.c"
    let pcBinPath := dir / "printc_ref"
    let pcManPath := dir / "printc_manifest.txt"
    IO.FS.writeFile pcManPath (String.intercalate "\n" printCLines ++ "\n")
    IO.FS.writeFile pcHPath pcHdrSrc
    IO.FS.writeFile pcModPath pcModSrc
    IO.FS.writeFile pcDrvPath mkPrintCRunnerC
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-w", "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , pcModPath.toString, pcDrvPath.toString, "-o", pcBinPath.toString ]
    let pcOut ← runCmdChecked pcBinPath.toString #[pcManPath.toString, toString budget64_65K]
    for ln in pcOut.splitOn "\n" do
      let ln := ln.trimAscii.toString
      if ln.startsWith "PRINTC " then
        let parts := ln.splitOn " "
        if parts.length == 5 then
          printCResults := printCResults.insert parts[1]! parts[4]!.toNat!
    -- 7. FastInterp.RB64 reference benchmark on small-to-medium closures + bs_kissat
    let prog ← match FastInterp.RB64.compileModuleRoOpt v3bKissatMod
        (roBase := UInt64.ofNat rbRoBaseNat) with
      | .ok p => pure p
      | .error e => throwError "RB64 compile failed: {repr e}"
    let (roBA, _, _) ← match FastInterp.materializeRodataBytes v3bKissatMod
        (UInt64.ofNat rbRoBaseNat) with
      | .ok r => pure r
      | .error e => throwError "RB64 rodata failed: {e}"
    let roMem := roBA.data.toList.At (BitVec.ofNat 64 rbRoBaseNat)
    let smallMem : Mem 64 :=
      ((List.replicate rbSmallSlabLen (0 : UInt8)).At (BitVec.ofNat 64 rbSlabAddr)).union roMem
    IO.println "--- SUITE 1: ALL 7/7 REAL REPO CLOSURES (rec_depth=64, fuel=65536) ---"
    for (lbl, nDecls, nExprs, _, bs) in closures do
      let key := s!"cl_{lbl}"
      let some (_, rc, _, leaked, minNs, avgNs) := nativeResults[key]?
        | throwError "missing native result for {key}"
      let some pcNs := printCResults[key]?
        | throwError "missing PrintC result for {key}"
      let rbStr ← if nDecls <= 40 then
          let (rRc, _, rLk, rMs) ←
            runRB64Budget prog smallMem rbSmallSlabLen bs budget64_65K 60000000
          if rRc == 0 && rLk == 0 then pure s!"{rMs}ms"
          else throwError "RB64 {lbl} failed: rc={rRc} leaked={rLk}"
        else pure "defer(>40d)"
      IO.println s!"  [7/7 PASS] {lbl} ({nDecls}d, {nExprs}e, {bs.size}B): \
        rc={rc} leaked={leaked} x64_native={fmtMs minNs}(avg={fmtMs avgNs}) \
        printC_O2={fmtMs pcNs} rb64={rbStr}"
    IO.println "--- SUITE 2: bs_kissat + 9 bv_decide_qbe UNSAT + BUNDLE + 2 SAT ---"
    let some (_, kRc, kHits, kLk, kMin, kAvg) := nativeResults["bs_kissat"]?
      | throwError "missing bs_kissat"
    let (rbKRc, rbKHits, rbKLk, rbKMs) ←
      runRB64Budget prog smallMem rbSmallSlabLen ⟨bs_kissat.toArray⟩ 0 60000000
    if rbKRc != 0 || rbKHits != 1 || rbKLk != 0 then
      throwError "RB64 bs_kissat failed: rc={rbKRc} hits={rbKHits} leaked={rbKLk}"
    IO.println s!"  [KISSAT] bs_kissat: rc={kRc} hits={kHits} leaked={kLk} \
      x64_native={fmtMs kMin}(avg={fmtMs kAvg}) rb64={rbKMs}ms"
    for (nm, _, _, ok, _, _, _) in circuitCases do
      let some (_, rc, hits, leaked, minNs, avgNs) := nativeResults[nm]?
        | throwError "missing {nm}"
      if !ok && rc != 3 then
        throwError "{nm}: expected SAT rejection rc=3, got rc={rc}"
      IO.println s!"  [CIRCUIT] {nm}: rc={rc} hits={hits} leaked={leaked} \
        x64_native={fmtMs minNs}(avg={fmtMs avgNs})"
    IO.println "--- SUITE 3: ALL 8/8 ADVERSARIAL SOUNDNESS EXPLOITS (REJECTED) ---"
    for (nm, _, _, _, _, _, _) in exploitCases do
      let some (_, rc, hits, leaked, minNs, _) := nativeResults[nm]?
        | throwError "missing {nm}"
      IO.println s!"  [EXPLOIT REJECTED] {nm}: rc={rc} hits={hits} leaked={leaked} \
        x64_native={fmtMs minNs}"
    IO.println "SF_E6_V3_BUDGET_X64_NATIVE_ALL_PASSED"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end

end LeanQbeTest.T.Lk4fSfV3BudgetX64NativeTest
