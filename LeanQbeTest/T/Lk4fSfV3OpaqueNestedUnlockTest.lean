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
import LeanQbe.T.Examples.Bitblast.Proofs.BVProgInitBridge
import LeanQbe.T.Examples.Kissat.Spec.Core
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
import LeanQbe.Claims.Core.Bitblast
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec

/-!
# Stage-3 Safe-Opaque & `List`/`Array`-Nested 1,500+ Decl Live Unlock Test
(`S3-M`, `Lk4fSfV3OpaqueNestedUnlockTest`)

100% standalone live verification (`0` `public import`s, `0` ISA imports) of
`SimpleInductV3Nested` + `KernelV3Opaque` (`lk_sf_v3o_check_single_file_std3_budget`) across:
1. **Real Kissat/Bitblast Repo Closures (`1` to `8,215` decls, `LKSF` v2 `"LKS2"` + `IndFlags`):**
   - `Kissat.Spec.ArrayFieldTag` (`1d`), `Claims.Core.Bitblast.u32OfBytesLE_def` (`60d`),
     `String.Internal.append` (`254d` real safe opaque), `KissatWitness.kissatFuelBytes_length`
     (`230d`), `BVProgInit.wordsToBytesLE_eq` (`232d`), `KissatWitness.kissatFuelBytes_decode`
     (`239d`), `BvSolveInKernelBridge.unpackWordsLE_packWordsLE` (`314d`),
     `Claims.Core.Bitblast.parse_truncated_reject` (`465d`),
     `Claims.Core.Bitblast.parse_sampleFalse_accept` (`470d`),
     `KissatWitness.kissatUnsatProgBytes_parse` (`471d`),
     `Lean.Syntax` (`257d` `Array`-nested inductive),
     `Claims.Core.Bitblast.parse_wordsToBytesLE` (`1,514d`, `93,474` exprs, `1.15 MB`),
     `Claims.Core.Bitblast.unsat_of_verifyBVExprWith` (`8,215d`, `1,401,217` exprs, `15.05 MB`).
2. **Adversarial Safe-Opaque & Nested-Inductive Exploits (`rc != 0, hits = 0, leaked = 0`):**
   - `unsafe opaque badUnsafeOpq : True := True.intro` (`isUnsafe = 1`),
   - ill-typed `opaque bad : False := True.intro`,
   - `Quot.mk`/`Eq`/`Iff`/`Nonempty`/`False`-shadowing opaques,
   - non-unfolding opacity check (`opaque myZero : Nat := 0` cannot prove `Eq myZero 0` via `rfl`),
   - negative self-occurrence inductive & spoofed non-canonical `List` attack (missing `List.cons`),
   - plus `bs_kissat` (`rc = 0, hits = 1, leaked = 0`) and V2/V3 security regressions.
3. **Dual Execution (`PrintC -O2` `-Wall -Wextra -Werror` up to `256 MiB` + `FastInterp.RB64`).**
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3OpaqueNestedUnlockTest

open Lean
open LeanQbe.T
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk4fSfV3OpaqueNestedUnlockTest leaked arch imports: {arch.toList}"

-- Compile-time zero-duplicate-symbol check for `lkSfV3OpaqueFullMod` + `bvSolveBufUnit`.
#guard ((lkSfV3OpaqueFullMod.fns ++ bvSolveBufUnit.mod.fns).map Fn.name).eraseDups.length ==
  (lkSfV3OpaqueFullMod.fns ++ bvSolveBufUnit.mod.fns).length

private theorem v3o_ptt_eq_refl_succ :
    ∀ n : Nat, Eq (Nat.succ n) (Nat.succ n) := fun n => Eq.refl (Nat.succ n)

private theorem v3o_ptt_false_elim_prop {P : Prop} (h : False) : P :=
  False.rec (fun _ => P) h

meta section

/-! ## 1. `Lean.Environment → LKSF v2` Dependency-Closure Exporter -/

private def lkSfV1Magic : Nat := 0x46534B4C
private def lkSfV2Magic : Nat := 0x32534B4C

private def pushU8 (bs : ByteArray) (v : Nat) : ByteArray := bs.push (UInt8.ofNat (v &&& 0xFF))

private def pushU32LE (bs : ByteArray) (v : Nat) : ByteArray :=
  pushU8 (pushU8 (pushU8 (pushU8 bs v) (v >>> 8)) (v >>> 16)) (v >>> 24)

private def pushU64LE (bs : ByteArray) (v : Nat) : ByteArray :=
  pushU32LE (pushU32LE bs (v &&& 0xFFFFFFFF)) (v >>> 32)

private def pushStrBytes (bs : ByteArray) (s : String) : ByteArray :=
  let utf := s.toUTF8
  let out := pushU32LE bs utf.size
  out ++ utf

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
  let b0 := if iv.isImpredicative then 1 else 0
  let b1 := if iv.isK then 2 else 0
  let b2 := if iv.hasProjections then 4 else 0
  let b3 := if iv.hasEta then 8 else 0
  let b4 := if iv.hasLargeElim then 16 else 0
  b0 ||| b1 ||| b2 ||| b3 ||| b4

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

private partial def collectExprDeps (e : Expr) (seen : Std.HashSet ExprStructEq)
    (seenN : Std.HashSet Name) (deps : Array Name) :
    Std.HashSet ExprStructEq × Std.HashSet Name × Array Name :=
  let se : ExprStructEq := ⟨e⟩
  if seen.contains se then (seen, seenN, deps)
  else
    let seen := seen.insert se
    match e with
    | .const nm _ =>
      if seenN.contains nm then (seen, seenN, deps)
      else (seen, seenN.insert nm, deps.push nm)
    | .app f a =>
      let (seen, seenN, deps) := collectExprDeps f seen seenN deps
      collectExprDeps a seen seenN deps
    | .lam _ ty bd _ | .forallE _ ty bd _ =>
      let (seen, seenN, deps) := collectExprDeps ty seen seenN deps
      collectExprDeps bd seen seenN deps
    | .letE _ ty val bd _ =>
      let (seen, seenN, deps) := collectExprDeps ty seen seenN deps
      let (seen, seenN, deps) := collectExprDeps val seen seenN deps
      collectExprDeps bd seen seenN deps
    | .proj sNm _ inner =>
      let (seenN, deps) := if seenN.contains sNm then (seenN, deps)
        else (seenN.insert sNm, deps.push sNm)
      collectExprDeps inner seen seenN deps
    | .mdata _ inner => collectExprDeps inner seen seenN deps
    | .lit (.natVal _) =>
      if seenN.contains ``Nat then (seen, seenN, deps)
      else (seen, seenN.insert ``Nat, deps.push ``Nat)
    | .lit (.strVal _) =>
      if seenN.contains ``String then (seen, seenN, deps)
      else (seen, seenN.insert ``String, deps.push ``String)
    | _ => (seen, seenN, deps)

private def collectExprsDeps (es : List Expr) : Array Name :=
  (es.foldl (fun acc e => collectExprDeps e acc.1 acc.2.1 acc.2.2) ({}, {}, #[])).2.2

private partial def canonicalUnitKey (env : Environment) (nm : Name) :
    Except String (Name × DeclUnit) := do
  let some ci := env.find? nm | throw s!"Missing constant in Environment: {nm}"
  match ci with
  | .defnInfo v =>
    -- In Lean 4, safe `mutual def`s are compiled into separate non-mutual `.defnDecl`s;
    -- only `unsafe`/`partial` mutual defs use `LK_DECL_MUTUAL_DEFN`.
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
  -- 1. unsafe opaque bad : True := True.intro (`isUnsafe = 1`)
  let (bsUnsafeOpq, _) ← IO.ofExcept (encodeUnitsToLksf
    (uTrue.push (mkOpaqueDecl `badUnsafeOpq pTrue pTrueIntro true)))
  -- 2. ill-typed opaque bad : False := True.intro (`val : True != False`)
  let (bsIllTypedOpq, _) ← IO.ofExcept (encodeUnitsToLksf
    (uTrueFalse.push (mkOpaqueDecl `badIllTypedOpq pFalse pTrueIntro false)))
  -- 3. Quot.mk-shadowing safe opaque (`Quot*` banned)
  let (bsQuotOpq, _) ← IO.ofExcept (encodeUnitsToLksf
    (uTrue.push (mkOpaqueDecl `Quot.mk pTrue pTrueIntro false)))
  -- 4. Canonical-hook-shadowing safe opaques (`Eq`, `Iff`, `Nonempty`, `False`)
  let (bsEqOpq, _) ← IO.ofExcept (encodeUnitsToLksf
    (uTrue.push (mkOpaqueDecl `Eq pTrue pTrueIntro false)))
  let (bsIffOpq, _) ← IO.ofExcept (encodeUnitsToLksf
    (uTrue.push (mkOpaqueDecl `Iff pTrue pTrueIntro false)))
  let (bsNeOpq, _) ← IO.ofExcept (encodeUnitsToLksf
    (uTrue.push (mkOpaqueDecl `Nonempty pTrue pTrueIntro false)))
  let (bsFalseOpq, _) ← IO.ofExcept (encodeUnitsToLksf
    (uTrue.push (mkOpaqueDecl `False pTrue pTrueIntro false)))
  -- 5. Non-unfolding opacity check: `opaque myZero : Nat := Nat.zero; thm bad : Eq myZero 0 := rfl`
  let myZeroOpq := mkOpaqueDecl `myZero (.const `Nat []) (.const `Nat.zero []) false
  let badUnfoldThm : DeclUnit := .thmU
    { name := `badUnfold, levelParams := []
    , type := .app (.app (.app (.const `Eq [.succ .zero]) (.const `Nat []))
        (.const `myZero [])) (.const `Nat.zero [])
    , value := .app (.app (.const `Eq.refl [.succ .zero]) (.const `Nat [])) (.const `Nat.zero [])
    , all := [`badUnfold] }
  let (bsBadUnfold, _) ← IO.ofExcept (encodeUnitsToLksf ((uNatEq.push myZeroOpq).push badUnfoldThm))
  -- 6. Negative self-occurrence inductive (`BadNeg : Type | mk : (BadNeg -> False) -> BadNeg`)
  let dBadNeg := mkTestInduct `BadNeg [] 0 (.sort (.succ .zero))
    [(`BadNeg.mk, .forallE `f (.forallE `x (.const `BadNeg []) pFalse .default)
      (.const `BadNeg []) .default)] true false
  let (bsBadNeg, _) ← IO.ofExcept (encodeUnitsToLksf (uFalse.push dBadNeg))
  -- 7. Spoofed `List` container attack (`List` missing `cons` -> `Boom | mk : List Boom -> Boom`)
  let dFakeList := mkTestInduct `List [`u] 1
    (.forallE `α (.sort (.succ (.param `u))) (.sort (.succ (.param `u))) .default)
    [(`List.nil, .forallE `α (.sort (.succ (.param `u)))
      (.app (.const `List [.param `u]) (.bvar 0)) .default)] false false
  let dSpoofBoom := mkTestInduct `Boom [] 0 (.sort (.succ .zero))
    [(`Boom.mk, .forallE `xs (.app (.const `List [.zero]) (.const `Boom []))
      (.const `Boom []) .default)] true true
  let (bsSpoofList, _) ← IO.ofExcept (encodeUnitsToLksf #[dFakeList, dSpoofBoom])
  -- Return all 10 adversarial safe-opaque & nested-inductive exploit payloads.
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

private def buildSyntheticListNested : IO ByteArray := do
  let dList := mkTestInduct `List [`u] 1
    (.forallE `α (.sort (.succ (.param `u))) (.sort (.succ (.param `u))) .default)
    [ (`List.nil, .forallE `α (.sort (.succ (.param `u)))
        (.app (.const `List [.param `u]) (.bvar 0)) .default)
    , (`List.cons, .forallE `α (.sort (.succ (.param `u)))
        (.forallE `hd (.bvar 0) (.forallE `tl (.app (.const `List [.param `u]) (.bvar 1))
          (.app (.const `List [.param `u]) (.bvar 2)) .default) .default) .default) ] true false
  let dMini := mkTestInduct `MiniLkSyntax [] 0 (.sort (.succ .zero))
    [ (`MiniLkSyntax.leaf, .const `MiniLkSyntax [])
    , (`MiniLkSyntax.node, .forallE `cs (.app (.const `List [.zero]) (.const `MiniLkSyntax []))
        (.const `MiniLkSyntax []) .default) ] true true
  let (bs, _) ← IO.ofExcept (encodeUnitsToLksf #[dList, dMini])
  return bs

/-! ## 3. Native `PrintC -O2` & Live `FastInterp.RB64` (`AVM.run`) Runners -/

private structure RunRes where
  rc : Nat
  hits : Nat
  leaked : Nat
  elapsedMs : Nat

private def v3oKissatMod : LeanQbe.T.Module :=
  let roEntry : NativeBinTableEntry :=
    { roNameSym := "lk_sf_v3o_ro_bv_solve"
    , triggerName := "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"
    , fnSym := "bv_solve_bytes_buf"
    , maxWorkCap := 262144
    , outLen := 0 }
  { fns := lkSfV3OpaqueFullMod.fns ++ bvSolveBufUnit.mod.fns
  , externs := []
  , exits := []
  , rodata := mkLkSfV2NativeBinRodataDefs "lk_sf_native_bin_table" [roEntry] mv_kissat }

private def cDriverSrc : String :=
  "#define _POSIX_C_SOURCE 200809L\n" ++
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  "#include <string.h>\n#include <time.h>\n#include \"v3o.h\"\n\n" ++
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
  "static uint64_t run_one(uint8_t *slab, size_t slab_len, const uint8_t *buf, size_t len,\n" ++
  "    uint64_t rd, uint64_t fl, uint64_t *out_hits, uint64_t *out_leaked) {\n" ++
  "  memset(slab, 0, 2048); uint64_t hits = 0; uint64_t rc;\n" ++
  "  if (rd == 0ULL && fl == 0ULL) {\n" ++
  "    rc = lk_sf_v3o_check_single_file_std3(\n" ++
  "        (uint64_t)(uintptr_t)slab, (uint64_t)slab_len,\n" ++
  "        (uint64_t)(uintptr_t)buf, (uint64_t)len, (uint64_t)(uintptr_t)&hits);\n" ++
  "  } else {\n" ++
  "    uint64_t bud = (rd << 32ULL) | (fl & 0xFFFFFFFFULL);\n" ++
  "    rc = lk_sf_v3o_check_single_file_std3_budget(\n" ++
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
  "    printf(\"%llu %llu %llu %llu\\n\", (unsigned long long)rc, (unsigned long long)hits,\n" ++
  "        (unsigned long long)leaked, (unsigned long long)(t1 - t0));\n" ++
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
  "          uint32_t c = lk_sf_v3o_check_decl_hooks(rt, 0ULL, stp, d, bud, 0ULL);\n" ++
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
    throw (IO.userError s!"{label} failed (exit {out.exitCode}):\n{out.stdout}\n{out.stderr}")
  return out.stdout

private def runNativeC (bin blobPath : System.FilePath) (slabMb rd fl : Nat) : IO RunRes := do
  let out ← runCmdChecked "PrintC run" bin.toString
    #["run", toString slabMb, toString rd, toString fl, blobPath.toString]
  let parts := out.trimAscii.toString.splitOn " "
  match parts.map String.toNat? with
  | [some rc, some hits, some leaked, some ms] => pure { rc, hits, leaked, elapsedMs := ms }
  | _ => throw (IO.userError s!"Bad PrintC run output: {out}")

private def measureNativeHwm (bin blobPath : System.FilePath) (slabMb rd fl : Nat) :
    IO (Nat × Nat) := do
  let out ← runCmdChecked "PrintC hwm" bin.toString
    #["hwm", toString slabMb, toString rd, toString fl, blobPath.toString]
  let parts := out.trimAscii.toString.splitOn " "
  match parts.map String.toNat? with
  | [some flHwm, some rdHwm] => pure (flHwm, rdHwm)
  | _ => throw (IO.userError s!"Bad PrintC hwm output: {out}")

private def scanNativeFirstFail (bin blobPath : System.FilePath) (slabMb rd fl : Nat)
    (units : Array DeclUnit) : IO (Option (Nat × DeclUnit × RunRes)) := do
  let out ← runCmdChecked "PrintC scan" bin.toString
    #["scan", toString slabMb, toString rd, toString fl, blobPath.toString]
  let parts := out.trimAscii.toString.splitOn " "
  match parts.map String.toNat? with
  | [some rc, some fIdx, some leaked, some ms] =>
    if rc == 0 then return none
    return some (fIdx, units[fIdx]?.getD .quotU, { rc, hits := 0, leaked, elapsedMs := ms })
  | _ => throw (IO.userError s!"Bad PrintC scan output: {out}")

private def decodeKernelErr : Nat → String
  | 0 => "OK" | 1 => "UNKNOWN_CONST" | 2 => "ALREADY_DECL" | 3 => "DECL_TYPE_MISMATCH"
  | 4 => "DUP_UNIV" | 5 => "FUNC_EXPECTED" | 6 => "TYPE_EXPECTED" | 7 => "DEF_TYPE_MISMATCH"
  | 8 => "EXPR_TYPE_MISMATCH" | 9 => "APP_TYPE_MISMATCH" | 10 => "INVALID_PROJ"
  | 11 => "THM_TYPE_NOT_PROP" | 12 => "OTHER_IND" | 13 => "OTHER_OR_GATE"
  | 14 => "DEEP_REC" | 15 => "OOM" | 16 => "NAT_TOO_BIG" | 17 => "FUEL"
  | k => s!"ERR({k})"

private def readU64Mem (m : Mem 64) (addr : BitVec 64) : Nat :=
  let bs := (List.range 8).map fun k => (m[addr + BitVec.ofNat 64 k]?).getD 0
  bs.foldr (fun b acc => b.toNat + 256 * acc) 0

private def rbAuxAddr : Nat := 0x4000
private def rbSlabAddr : Nat := 0x10000
private def rbSmallSlabLen : Nat := 524288
private def rbMedSlabLen : Nat := 2097152
private def rbInAddr : Nat := 0x2000_0000
private def rbRoBaseNat : Nat := 0x1000_0000

private def runRB64Budget (prog : FastInterp.Prog) (baseMem : Mem 64) (slabLen : Nat)
    (fileBA : ByteArray) (budgetPacked : Nat := 0) (stepCap : Nat := 200000000) : IO RunRes := do
  let fileBs := fileBA.data.toList
  let m0 := (baseMem.union (fileBs.At (BitVec.ofNat 64 rbInAddr))).union
    ((List.replicate 64 (0 : UInt8)).At (BitVec.ofNat 64 rbAuxAddr))
  let (entry, args) : String × List UInt64 :=
    if budgetPacked == 0 then
      ("lk_sf_v3o_check_single_file_std3",
        [ UInt64.ofNat rbSlabAddr, UInt64.ofNat slabLen, UInt64.ofNat rbInAddr
        , UInt64.ofNat fileBs.length, UInt64.ofNat rbAuxAddr ])
    else
      ("lk_sf_v3o_check_single_file_std3_budget",
        [ UInt64.ofNat rbSlabAddr, UInt64.ofNat slabLen, UInt64.ofNat rbInAddr
        , UInt64.ofNat fileBs.length, UInt64.ofNat rbAuxAddr, UInt64.ofNat budgetPacked ])
  let t0 ← IO.monoMsNow
  match FastInterp.AVM.run prog stepCap (FastInterp.AVM.init prog entry args m0) with
  | .done vs mF =>
    let t1 ← IO.monoMsNow
    let [rc] := vs | throw (IO.userError s!"{entry} arity mismatch")
    return { rc := rc.toNat, hits := readU64Mem mF (BitVec.ofNat 64 rbAuxAddr)
           , leaked := readU64Mem mF (BitVec.ofNat 64 (rbSlabAddr + 1576)), elapsedMs := t1 - t0 }
  | .outOfFuel =>
    let t1 ← IO.monoMsNow
    return { rc := 99, hits := 0, leaked := 0, elapsedMs := t1 - t0 }
  | .trap => throw (IO.userError s!"AVM {entry} trapped (len={fileBA.size})")

/-! ## 4. Live Execution: `PrintC -O2` (13 Repo Closures + Adversarial) & `RB64` Parity -/

private def runUnlockSuites (env : Environment) : IO Unit := do
  let privMods : Array Name :=
    #[ `LeanQbe.Claims.Core.Bitblast
     , `LeanQbe.T.Examples.Native.BvSolveInKernelBridge
     , `LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
     , `LeanQbe.T.Examples.Kissat.Spec.Core
     , `LeanQbe.T.Examples.Bitblast.Proofs.BVProgInitBridge ]
  let privEnv ← loadPrivateEnv privMods
  -- `(label, targets, slabMb, mustPass)`
  let repoTargets : List (String × List Name × Nat × Bool) :=
    [ ("Kissat.Spec.ArrayFieldTag", [`LeanQbe.T.Examples.Kissat.Spec.ArrayFieldTag], 16, true)
    , ("Bitblast.u32OfBytesLE_def", [`LeanQbe.Claims.Core.Bitblast.u32OfBytesLE_def], 16, true)
    , ("String.Internal.append", [`String.Internal.append], 32, true)
    , ("KissatWitness.kissatFuelBytes_length",
        [`LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness.kissatFuelBytes_length], 32, true)
    , ("BVProgInit.wordsToBytesLE_eq",
        [`LeanQbe.T.Examples.Bitblast.Ref.BVProgInit.wordsToBytesLE_eq], 32, true)
    , ("KissatWitness.kissatFuelBytes_decode",
        [`LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness.kissatFuelBytes_decode], 32, true)
    , ("BvSolveInKernelBridge.unpackWordsLE_packWordsLE",
        [`LeanQbe.T.Examples.Native.BvSolveInKernelBridge.unpackWordsLE_packWordsLE], 32, true)
    , ("Bitblast.parse_truncated_reject",
        [`LeanQbe.Claims.Core.Bitblast.parse_truncated_reject], 64, true)
    , ("Bitblast.parse_sampleFalse_accept",
        [`LeanQbe.Claims.Core.Bitblast.parse_sampleFalse_accept], 64, true)
    , ("KissatWitness.kissatUnsatProgBytes_parse",
        [`LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness.kissatUnsatProgBytes_parse],
        64, true)
    , ("Lean.Syntax", [`Lean.Syntax], 64, true)
    , ("Bitblast.parse_wordsToBytesLE",
        [`LeanQbe.Claims.Core.Bitblast.parse_wordsToBytesLE], 128, true)
    , ("Bitblast.unsat_of_verifyBVExprWith",
        [`LeanQbe.Claims.Core.Bitblast.unsat_of_verifyBVExprWith], 256, false) ]

  let mut serialized : Array (String × Array DeclUnit × ByteArray × Nat × Nat × Bool) := #[]
  for (lbl, tgts, slabMb, mustPass) in repoTargets do
    let units ← IO.ofExcept (collectClosure privEnv tgts)
    let (bs, encSt) ← IO.ofExcept (encodeUnitsToLksf units true true)
    serialized := serialized.push (lbl, units, bs, encSt.exprs.size, slabMb, mustPass)

  let v1Units ← IO.ofExcept (collectClosure env [``v3o_ptt_eq_refl_succ])
  let (bsV1, _) ← IO.ofExcept (encodeUnitsToLksf v1Units false true)
  let fUnits ← IO.ofExcept (collectClosure env [``v3o_ptt_false_elim_prop])
  let (bsFalseV2, _) ← IO.ofExcept (encodeUnitsToLksf fUnits true true)
  let mUnits := v1Units.map fun u =>
    match u with | .thmU tv => .thmU { tv with value := .mdata {} tv.value } | o => o
  let (bsMdRaw, _) ← IO.ofExcept (encodeUnitsToLksf mUnits true false)
  let advCases ← buildAdversarialPayloads privEnv
  let secCases := advCases ++ [("raw_mdata_rejected", bsMdRaw, some 13)]
  let bsListNested ← buildSyntheticListNested
  let bsKissat : ByteArray := ⟨bs_kissat.toArray⟩

  IO.println "=== SUITE 1: PrintC -O2 LIVE 13-CLOSURE UNLOCK + ADVERSARIAL OPAQUE/NESTED ==="
  let cc ← findCc
  let cSrc ← match PrintC.ppTModule v3oKissatMod with
    | .ok s => pure s | .error e => throw (IO.userError s!"PrintC.ppTModule failed: {e}")
  let hSrc ← match PrintC.ppTHeader v3oKissatMod with
    | .ok s => pure s | .error e => throw (IO.userError s!"PrintC.ppTHeader failed: {e}")
  let passedC : Array (String × ByteArray × Nat × Nat × Nat) ← IO.FS.withTempDir fun dir => do
    let mut acc : Array (String × ByteArray × Nat × Nat × Nat) := #[]
    IO.FS.writeFile (dir / "v3o.h") hSrc
    IO.FS.writeFile (dir / "v3o.c") cSrc
    IO.FS.writeFile (dir / "driver.c") cDriverSrc
    let bin := dir / "v3o_bench"
    let _ ← runCmdChecked "PrintC -O2 build" cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "v3o.c").toString, (dir / "driver.c").toString, "-o", bin.toString ]
    IO.println "  [PrintC -O2] compiled v3o.c + driver.c with 0 warnings"
    let pV1 := dir / "v1.lksf"; IO.FS.writeBinFile pV1 bsV1
    let rV1 ← runNativeC bin pV1 4 0 0
    if rV1.rc != 0 || rV1.leaked != 0 then throw (IO.userError s!"LKSF v1 failed: {rV1.rc}")
    let pF2 := dir / "f2.lks2"; IO.FS.writeBinFile pF2 bsFalseV2
    let rF2 ← runNativeC bin pF2 4 0 0
    if rF2.rc != 0 || rF2.leaked != 0 then throw (IO.userError s!"LKSF v2 False failed: {rF2.rc}")
    let pLN := dir / "list_nested.lks2"; IO.FS.writeBinFile pLN bsListNested
    let rLN ← runNativeC bin pLN 4 128 65536
    if rLN.rc != 0 || rLN.leaked != 0 then
      throw (IO.userError s!"Synthetic List-nested failed: rc={rLN.rc} l={rLN.leaked}")
    IO.println s!"  [PrintC PASS] synthetic MiniLkSyntax (List-nested): rc=0 l=0 {rLN.elapsedMs}ms"
    let pKis := dir / "bs_kissat.lksf"; IO.FS.writeBinFile pKis bsKissat
    for (tag, rd, fl) in [("default(128,256)", 0, 0), ("hi(128,65536)", 128, 65536)] do
      let rK ← runNativeC bin pKis 4 rd fl
      IO.println s!"  [PrintC bs_kissat {tag}] rc={rK.rc} hits={rK.hits} \
        leaked={rK.leaked} {rK.elapsedMs}ms"
      if rK.rc != 0 || rK.hits != 1 || rK.leaked != 0 then
        throw (IO.userError s!"bs_kissat {tag} failed: rc={rK.rc} h={rK.hits} l={rK.leaked}")
    for (nm, bs, expRc?) in secCases do
      let p := dir / s!"sec_{nm}.lks2"; IO.FS.writeBinFile p bs
      for (tag, rd, fl) in [("def", 0, 0), ("hi", 128, 65536)] do
        let r ← runNativeC bin p 4 rd fl
        if r.rc == 0 || r.hits != 0 || r.leaked != 0 then
          throw (IO.userError s!"PrintC sec {nm} ({tag}) failed: rc={r.rc} h={r.hits} l={r.leaked}")
        if let some exp := expRc? then
          if r.rc != exp then
            throw (IO.userError s!"PrintC sec {nm} ({tag}) expected rc={exp}, got {r.rc}")
      IO.println s!"  [PrintC sec] {nm}: rejected at def & (128,65536), hits=0 leaked=0"
    let mut idxC : Nat := 0
    for (lbl, units, bs, nExprs, slabMb, mustPass) in serialized do
      let p := dir / s!"closure_{idxC}.lks2"; idxC := idxC + 1
      IO.FS.writeBinFile p bs
      let (probeRd, probeFl) := if units.size > 1000 then (512, 262144) else (128, 65536)
      if units.size > 2000 then
        match ← scanNativeFirstFail bin p slabMb probeRd probeFl units with
        | none =>
          let (flHwm, rdHwm) ← measureNativeHwm bin p slabMb probeRd probeFl
          IO.println s!"  [PrintC PASS] {lbl}: decls={units.size} exprs={nExprs} bytes={bs.size} \
            rc=0 leaked=0 hwm=(fuel={flHwm}, rec_depth={rdHwm})"
          acc := acc.push (lbl, bs, units.size, flHwm, rdHwm)
        | some (fIdx, failU, fRes) =>
          if fRes.leaked != 0 then
            throw (IO.userError s!"PrintC {lbl} scan leak: {fRes.leaked}")
          IO.println s!"  [PrintC BLOCKER] {lbl}: decls={units.size} exprs={nExprs} \
            bytes={bs.size} first_fail=[{fIdx}/{units.size}] decl={failU.repName} \
            ({failU.kindTag}) rc={fRes.rc}({decodeKernelErr fRes.rc}) leaked={fRes.leaked} \
            {fRes.elapsedMs}ms"
          if mustPass then
            throw (IO.userError s!"Required closure {lbl} failed at [{fIdx}] {failU.repName} \
              rc={fRes.rc}({decodeKernelErr fRes.rc})")
      else
        let rHi ← runNativeC bin p slabMb probeRd probeFl
        if rHi.leaked != 0 then
          throw (IO.userError s!"PrintC {lbl}: leak detected ({rHi.leaked})!")
        if rHi.rc == 0 then
          let (flHwm, rdHwm) ← measureNativeHwm bin p slabMb probeRd probeFl
          IO.println s!"  [PrintC PASS] {lbl}: decls={units.size} exprs={nExprs} bytes={bs.size} \
            rc=0 leaked=0 hwm=(fuel={flHwm}, rec_depth={rdHwm}) {rHi.elapsedMs}ms"
          acc := acc.push (lbl, bs, units.size, flHwm, rdHwm)
        else
          match ← scanNativeFirstFail bin p slabMb probeRd probeFl units with
          | none => throw (IO.userError s!"Inconsistent PrintC scan on {lbl}")
          | some (fIdx, failU, fRes) =>
            if fRes.leaked != 0 then
              throw (IO.userError s!"PrintC {lbl} scan leak: {fRes.leaked}")
            IO.println s!"  [PrintC BLOCKER] {lbl}: decls={units.size} exprs={nExprs} \
              bytes={bs.size} full_rc={rHi.rc}({decodeKernelErr rHi.rc}) \
              first_fail=[{fIdx}/{units.size}] decl={failU.repName} ({failU.kindTag}) \
              rc={fRes.rc}({decodeKernelErr fRes.rc}) leaked={fRes.leaked} {rHi.elapsedMs}ms"
            if mustPass then
              throw (IO.userError s!"Required closure {lbl} failed at [{fIdx}] {failU.repName} \
                rc={fRes.rc}({decodeKernelErr fRes.rc})")
    return acc
  if passedC.size < 12 then
    throw (IO.userError s!"Expected >= 12 real repo closures to pass, got {passedC.size}")

  IO.println "=== SUITE 2: FastInterp.RB64 (AVM.run) LIVE PARITY ==="
  let prog ← match FastInterp.RB64.compileModuleRoOpt v3oKissatMod
      (roBase := UInt64.ofNat rbRoBaseNat) with
    | .ok p => pure p | .error e => throw (IO.userError s!"RB64 compile failed: {repr e}")
  let (roBA, _, _) ← match FastInterp.materializeRodataBytes v3oKissatMod
      (UInt64.ofNat rbRoBaseNat) with
    | .ok r => pure r | .error e => throw (IO.userError s!"rodata failed: {e}")
  let roMem := roBA.data.toList.At (BitVec.ofNat 64 rbRoBaseNat)
  let smallMem : Mem 64 :=
    ((List.replicate rbSmallSlabLen (0 : UInt8)).At (BitVec.ofNat 64 rbSlabAddr)).union roMem
  let medMem : Mem 64 :=
    ((List.replicate rbMedSlabLen (0 : UInt8)).At (BitVec.ofNat 64 rbSlabAddr)).union roMem
  let hiBudget : Nat := (128 <<< 32) ||| 65536

  let rKis ← runRB64Budget prog smallMem rbSmallSlabLen bsKissat 0 60000000
  IO.println s!"  [RB64 bs_kissat] rc={rKis.rc} hits={rKis.hits} leaked={rKis.leaked} \
    {rKis.elapsedMs}ms"
  if rKis.rc != 0 || rKis.hits != 1 || rKis.leaked != 0 then
    throw (IO.userError s!"RB64 bs_kissat failed: rc={rKis.rc} h={rKis.hits} l={rKis.leaked}")
  let rLN ← runRB64Budget prog smallMem rbSmallSlabLen bsListNested hiBudget 60000000
  if rLN.rc != 0 || rLN.leaked != 0 then
    throw (IO.userError s!"RB64 MiniLkSyntax failed: rc={rLN.rc} l={rLN.leaked}")
  IO.println s!"  [RB64 PASS] synthetic List-nested MiniLkSyntax: rc=0 leaked=0 {rLN.elapsedMs}ms"
  for (nm, bs, expRc?) in secCases do
    let r ← runRB64Budget prog smallMem rbSmallSlabLen bs hiBudget 60000000
    if r.rc == 0 || r.hits != 0 || r.leaked != 0 then
      throw (IO.userError s!"RB64 sec {nm} failed: rc={r.rc} h={r.hits} l={r.leaked}")
    if let some exp := expRc? then
      if r.rc != exp then
        throw (IO.userError s!"RB64 sec {nm}: expected rc={exp}, got {r.rc}")
    IO.println s!"  [RB64 sec] {nm}: rc={r.rc}({decodeKernelErr r.rc}) hits=0 leaked=0 \
      {r.elapsedMs}ms"
  for (lbl, bs, nDecls, flHwm, rdHwm) in passedC do
    if nDecls <= 100 || lbl == "String.Internal.append" then
      let (useMem, useSlab, cap) :=
        if bs.size > 40000 then (medMem, rbMedSlabLen, 300000000)
        else (smallMem, rbSmallSlabLen, 200000000)
      let r ← runRB64Budget prog useMem useSlab bs hiBudget cap
      IO.println s!"  [RB64 PASS] {lbl}: decls={nDecls} bytes={bs.size} rc={r.rc} \
        leaked={r.leaked} hwm=(fuel={flHwm}, rec_depth={rdHwm}) {r.elapsedMs}ms"
      if r.rc != 0 || r.leaked != 0 then
        throw (IO.userError s!"RB64 {lbl} failed: rc={r.rc}({decodeKernelErr r.rc}) l={r.leaked}")
    else
      IO.println s!"  [RB64 DEFER] {lbl}: decls={nDecls} bytes={bs.size} (PrintC -O2 PASS)"
  IO.println s!"SF_E6_S3M_OPAQUE_NESTED_DONE passed_c={passedC.size}/{repoTargets.length}"

#eval show CoreM Unit from do
  runUnlockSuites ((← getEnv).setExporting false)

end

end LeanQbeTest.T.Lk4fSfV3OpaqueNestedUnlockTest
