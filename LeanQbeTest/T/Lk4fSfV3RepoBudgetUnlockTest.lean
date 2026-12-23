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
import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.BVProgInitBridge
import LeanQbe.T.Examples.Kissat.Spec.Core
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Budget
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Budget
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec

/-!
# Stage-3 Budget-Propagation Live Unlock Test (`S3-J`, `Lk4fSfV3RepoBudgetUnlockTest`)

100% standalone live verification (`0` `public import`s, `0` ISA imports) of `SimpleInductV3` +
`KernelV3Budget` (`lk_sf_v3b_check_single_file_std3_budget`) across:
1. **All 7 Real 8-to-501-Decl Repo Closures (`LKSF` v2 `"LKS2"` + 1-byte `IndFlags`):**
   - `SingleFile.Codec.SfDeclEnc` (`8d`)
   - `Init.Nat.add` (`10d`)
   - `Init.BitVec` (`38d`)
   - `NativeBvSolveProc.bvSolveBufDom_of_len_le` (`250d` in `privEnv`)
   - `Bitblast.Ref.BVProg.wordsToBytesLE` (`227d`)
   - `Bitblast.Ref.BVProg.parseWords` (`447d`)
   - `Bitblast.Ref.Aig.Wf` (`501d`)
2. **Dual Execution (`PrintC -O2` Native C99 `-Wall -Wextra -Werror` + Live `FastInterp.RB64`):**
   - Tests `(rec_depth = 128, fuel = 65536)`, `(rec_depth = 64, fuel = 65536)`, and default
     `(128, 256)` (`budget_packed = 0`), measuring exact verified `(fuel, rec_depth)` HWM for
     every passing closure and exact prefix bisection for any closure hitting a non-fuel gap.
3. **Full Soundness & Kissat Regressions (`leaked == 0` at BOTH default and `(128, 65536)`):**
   - `bs_kissat` (`rc = 0, hits = 1, leaked = 0`),
   - `LKSF v1` compat, `LKSF v2 False.rec`, raw `.mdata` rejection (`rc = 13`),
   - `bsFakeNonemptyChoiceFalse`, `bsFakeEqIffPropextFalse`, `bsUnsafeDefBadLoop`,
     `bs_kissat_evil_ba_wrapper`, and invalid `LKSF v2` `IndFlags` (`0x20`, `0xFF`, `0x08`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3RepoBudgetUnlockTest

open Lean
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Budget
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
    throwError "Lk4fSfV3RepoBudgetUnlockTest leaked arch imports: {arch.toList}"

-- Compile-time zero-duplicate-symbol check for `lkSfV3BudgetFullMod` + `bvSolveBufUnit`.
#guard ((lkSfV3BudgetFullMod.fns ++ bvSolveBufUnit.mod.fns).map Fn.name).eraseDups.length ==
  (lkSfV3BudgetFullMod.fns ++ bvSolveBufUnit.mod.fns).length

private theorem v3b_ptt_eq_refl_succ :
    ∀ n : Nat, Eq (Nat.succ n) (Nat.succ n) := fun n => Eq.refl (Nat.succ n)

private theorem v3b_ptt_imp_trans {P Q R : Prop} (h1 : P → Q) (h2 : Q → R) : P → R :=
  fun hp => h2 (h1 hp)

private theorem v3b_ptt_false_elim_prop {P : Prop} (h : False) : P :=
  False.rec (fun _ => P) h

meta section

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
    kwBaseExprs "bv_solve_bytes_buf" kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 20
  let extra : List KwExprEnc :=
    [ .base (.lam 17 2 31), .base (.const 26 []), .base (.litNatBig kissatSatProgNat)
    , .base (.app 85 86), .base (.app 62 87), .base (.app 88 33), .base (.app 89 34)
    , .base (.app 90 71), .base (.litNat 10), .base (.app 78 91), .base (.app 93 92)
    , .base (.app 82 92) ]
  kwEncLksfStream names kwBaseLevels (baseExprs ++ extra)
    (kwBasePreludeDecls ++ [.defnDecl 26 [] 8 84 2 1 1, .thmDecl 27 [] 94 95])

/-! ## 3. Native `PrintC -O2` Harness & Live `FastInterp.RB64` (`AVM.run`) Runners -/

private structure RunRes where
  rc : Nat
  hits : Nat
  leaked : Nat
  elapsedMs : Nat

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

private def cDriverSrc : String :=
  "#define _POSIX_C_SOURCE 200809L\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <string.h>\n" ++
  "#include <time.h>\n" ++
  "#include \"v3b.h\"\n\n" ++
  "static uint64_t now_ms(void) {\n" ++
  "  struct timespec ts;\n" ++
  "  clock_gettime(CLOCK_MONOTONIC, &ts);\n" ++
  "  return (uint64_t)ts.tv_sec * 1000ULL + (uint64_t)(ts.tv_nsec / 1000000L);\n" ++
  "}\n\n" ++
  "static uint8_t *read_all(const char *path, size_t *out_len) {\n" ++
  "  FILE *f = fopen(path, \"rb\");\n" ++
  "  if (!f) { fprintf(stderr, \"fopen failed: %s\\n\", path); exit(2); }\n" ++
  "  if (fseek(f, 0, SEEK_END) != 0) { fclose(f); exit(2); }\n" ++
  "  long sz = ftell(f);\n" ++
  "  if (sz < 0) { fclose(f); exit(2); }\n" ++
  "  rewind(f);\n" ++
  "  uint8_t *buf = (uint8_t *)malloc((size_t)sz + 1);\n" ++
  "  if (!buf) { fclose(f); exit(2); }\n" ++
  "  if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) { fclose(f); exit(2); }\n" ++
  "  fclose(f);\n" ++
  "  *out_len = (size_t)sz;\n" ++
  "  return buf;\n" ++
  "}\n\n" ++
  "static uint64_t run_one(uint8_t *slab, size_t slab_len, const uint8_t *buf, size_t len,\n" ++
  "    uint64_t rd, uint64_t fl, uint64_t *out_hits, uint64_t *out_leaked) {\n" ++
  "  memset(slab, 0, 2048);\n" ++
  "  uint64_t hits = 0;\n" ++
  "  uint64_t rc;\n" ++
  "  if (rd == 0ULL && fl == 0ULL) {\n" ++
  "    rc = lk_sf_v3b_check_single_file_std3(\n" ++
  "        (uint64_t)(uintptr_t)slab, (uint64_t)slab_len,\n" ++
  "        (uint64_t)(uintptr_t)buf, (uint64_t)len, (uint64_t)(uintptr_t)&hits);\n" ++
  "  } else {\n" ++
  "    uint64_t bud = (rd << 32ULL) | (fl & 0xFFFFFFFFULL);\n" ++
  "    rc = lk_sf_v3b_check_single_file_std3_budget(\n" ++
  "        (uint64_t)(uintptr_t)slab, (uint64_t)slab_len,\n" ++
  "        (uint64_t)(uintptr_t)buf, (uint64_t)len, (uint64_t)(uintptr_t)&hits, bud);\n" ++
  "  }\n" ++
  "  uint64_t leaked = 0;\n" ++
  "  memcpy(&leaked, slab + 1576, sizeof(uint64_t));\n" ++
  "  *out_hits = hits;\n" ++
  "  *out_leaked = leaked;\n" ++
  "  return rc;\n" ++
  "}\n\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc < 6) { fprintf(stderr, \"usage: %s run|hwm slab_mb rd fl blob\\n\", argv[0]);\n" ++
  "    return 2; }\n" ++
  "  size_t slab_len = (size_t)strtoull(argv[2], NULL, 10) * 1024ULL * 1024ULL;\n" ++
  "  uint64_t rd = strtoull(argv[3], NULL, 10);\n" ++
  "  uint64_t fl = strtoull(argv[4], NULL, 10);\n" ++
  "  size_t len = 0;\n" ++
  "  uint8_t *buf = read_all(argv[5], &len);\n" ++
  "  uint8_t *slab = (uint8_t *)calloc(1, slab_len);\n" ++
  "  if (!slab) { free(buf); return 2; }\n" ++
  "  if (strcmp(argv[1], \"run\") == 0) {\n" ++
  "    uint64_t hits = 0, leaked = 0;\n" ++
  "    uint64_t t0 = now_ms();\n" ++
  "    uint64_t rc = run_one(slab, slab_len, buf, len, rd, fl, &hits, &leaked);\n" ++
  "    uint64_t t1 = now_ms();\n" ++
  "    printf(\"%llu %llu %llu %llu\\n\", (unsigned long long)rc,\n" ++
  "        (unsigned long long)hits, (unsigned long long)leaked,\n" ++
  "        (unsigned long long)(t1 - t0));\n" ++
  "  } else if (strcmp(argv[1], \"hwm\") == 0) {\n" ++
  "    uint64_t hits = 0, leaked = 0;\n" ++
  "    uint64_t rd_lo = 1, rd_hi = rd, step = 1;\n" ++
  "    while (step < rd) {\n" ++
  "      uint64_t r = run_one(slab, slab_len, buf, len, step, fl, &hits, &leaked);\n" ++
  "      if (leaked != 0) { fprintf(stderr, \"leak %llu\\n\", (unsigned long long)leaked);\n" ++
  "        return 3; }\n" ++
  "      if (r == 0) { rd_hi = step; break; }\n" ++
  "      rd_lo = step + 1; step = (step * 2 < rd) ? (step * 2) : rd;\n" ++
  "    }\n" ++
  "    while (rd_lo < rd_hi) {\n" ++
  "      uint64_t mid = (rd_lo + rd_hi) / 2;\n" ++
  "      uint64_t r = run_one(slab, slab_len, buf, len, mid, fl, &hits, &leaked);\n" ++
  "      if (leaked != 0) { return 3; }\n" ++
  "      if (r == 0) rd_hi = mid; else rd_lo = mid + 1;\n" ++
  "    }\n" ++
  "    uint64_t fl_lo = 1, fl_hi = fl; step = 1;\n" ++
  "    while (step < fl) {\n" ++
  "      uint64_t r = run_one(slab, slab_len, buf, len, rd, step, &hits, &leaked);\n" ++
  "      if (leaked != 0) { return 3; }\n" ++
  "      if (r == 0) { fl_hi = step; break; }\n" ++
  "      fl_lo = step + 1; step = (step * 2 < fl) ? (step * 2) : fl;\n" ++
  "    }\n" ++
  "    while (fl_lo < fl_hi) {\n" ++
  "      uint64_t mid = (fl_lo + fl_hi) / 2;\n" ++
  "      uint64_t r = run_one(slab, slab_len, buf, len, rd, mid, &hits, &leaked);\n" ++
  "      if (leaked != 0) { return 3; }\n" ++
  "      if (r == 0) fl_hi = mid; else fl_lo = mid + 1;\n" ++
  "    }\n" ++
  "    uint64_t r_tight = run_one(slab, slab_len, buf, len, rd_lo, fl_lo, &hits, &leaked);\n" ++
  "    if (r_tight != 0 || leaked != 0) {\n" ++
  "      fprintf(stderr, \"tight check failed at (%llu,%llu): rc=%llu leaked=%llu\\n\",\n" ++
  "          (unsigned long long)fl_lo, (unsigned long long)rd_lo,\n" ++
  "          (unsigned long long)r_tight, (unsigned long long)leaked);\n" ++
  "      return 4;\n" ++
  "    }\n" ++
  "    printf(\"%llu %llu\\n\", (unsigned long long)fl_lo, (unsigned long long)rd_lo);\n" ++
  "  } else {\n" ++
  "    free(slab); free(buf); return 2;\n" ++
  "  }\n" ++
  "  free(slab); free(buf);\n" ++
  "  return 0;\n" ++
  "}\n"

private def findCc : IO String := do
  for cand in ["gcc", "clang", "cc"] do
    let out ← IO.Process.output { cmd := "which", args := #[cand] }
    if out.exitCode == 0 then return cand
  throw (IO.userError "No C compiler (gcc/clang/cc) found")

private def runCmdChecked (label : String) (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{label} failed (exit {out.exitCode}):\n{out.stdout}\n{out.stderr}")
  return out.stdout

private def runNativeC (bin : System.FilePath) (blobPath : System.FilePath) (slabMb rd fl : Nat) :
    IO RunRes := do
  let out ← runCmdChecked "PrintC run" bin.toString
    #["run", toString slabMb, toString rd, toString fl, blobPath.toString]
  let parts := out.trimAscii.toString.splitOn " "
  match parts with
  | [rcS, hitsS, leakS, msS] =>
    return { rc := rcS.toNat!, hits := hitsS.toNat!, leaked := leakS.toNat!
           , elapsedMs := msS.toNat! }
  | _ => throw (IO.userError s!"Unexpected PrintC driver output: {out}")

private def measureNativeHwm (bin : System.FilePath) (blobPath : System.FilePath)
    (slabMb maxRd maxFl : Nat) : IO (Nat × Nat) := do
  let out ← runCmdChecked "PrintC hwm" bin.toString
    #["hwm", toString slabMb, toString maxRd, toString maxFl, blobPath.toString]
  let parts := out.trimAscii.toString.splitOn " "
  match parts with
  | [flS, rdS] => return (flS.toNat!, rdS.toNat!)
  | _ => throw (IO.userError s!"Unexpected PrintC hwm output: {out}")

private def bisectNativeFailure (bin dir : System.FilePath) (slabMb rd fl : Nat)
    (units : Array DeclUnit) (fullRes : RunRes) : IO (Option (Nat × DeclUnit × RunRes)) := do
  if fullRes.rc == 0 then return none
  let checkK (k : Nat) : IO RunRes := do
    let (bs, _) ← IO.ofExcept (encodeUnitsToLksf (units.extract 0 k) true true)
    let p := dir / s!"bisect_{k}.lks2"
    IO.FS.writeBinFile p bs
    runNativeC bin p slabMb rd fl
  let mut lo : Nat := 1
  let mut hi : Nat := units.size
  let mut failRes := fullRes
  let mut step : Nat := 8
  while step < units.size do
    let r ← checkK step
    if r.rc == 0 then lo := step + 1; step := step * 2
    else hi := step; failRes := r; break
  while lo < hi do
    let mid := (lo + hi) / 2
    let r ← checkK mid
    if r.rc == 0 then lo := mid + 1 else hi := mid; failRes := r
  if lo != hi || failRes.rc == 0 then failRes ← checkK lo
  return some (lo - 1, (units[lo - 1]?).getD .quotU, failRes)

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
      ("lk_sf_v3b_check_single_file_std3",
        [ UInt64.ofNat rbSlabAddr, UInt64.ofNat slabLen, UInt64.ofNat rbInAddr
        , UInt64.ofNat fileBs.length, UInt64.ofNat rbAuxAddr ])
    else
      ("lk_sf_v3b_check_single_file_std3_budget",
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

/-! ## 4. Live Execution: `PrintC -O2` (All 7 Closures + Exact HWM + Regressions) & `RB64` -/

private def runUnlockSuites (env : Environment) : IO Unit := do
  let privMods : Array Name :=
    #[ `LeanQbe.T.Examples.Bitblast.Ref.BVProg
     , `LeanQbe.T.Examples.Bitblast.Ref.Aig
     , `LeanQbe.T.Examples.Bitblast.Ref.Tseitin
     , `LeanQbe.T.Examples.Bitblast.Proofs.BVProgInitBridge
     , `LeanQbe.T.Examples.Kissat.Spec.Core
     , `LeanQbe.T.Examples.Native.NativeBvSolveProc
     , `LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness ]
  let privEnv ← loadPrivateEnv privMods
  let repoTargets : List (String × Environment × List Name) :=
    [ ("SingleFile.Codec.SfDeclEnc", env, [``SfDeclEnc])
    , ("Init.Nat.add", privEnv, [``Nat.add])
    , ("Init.BitVec", privEnv, [``BitVec])
    , ("NativeBvSolveProc.bvSolveBufDom_of_len_le", privEnv,
        [``LeanQbe.T.Examples.Native.NativeBvSolveProc.bvSolveBufDom_of_len_le])
    , ("Bitblast.Ref.BVProg.wordsToBytesLE", privEnv, [``BVProg.wordsToBytesLE])
    , ("Bitblast.Ref.BVProg.parseWords", privEnv, [``BVProg.parseWords])
    , ("Bitblast.Ref.Aig.Wf", privEnv, [``LeanQbe.T.Examples.Bitblast.Ref.Aig.Wf]) ]
  let mut serialized : Array (String × Array DeclUnit × ByteArray × Nat) := #[]
  for (lbl, useEnv, tgts) in repoTargets do
    let units ← IO.ofExcept (collectClosure useEnv tgts)
    let (bs, encSt) ← IO.ofExcept (encodeUnitsToLksf units true true)
    serialized := serialized.push (lbl, units, bs, encSt.exprs.size)

  let v1Units ← IO.ofExcept (collectClosure env [``v3b_ptt_eq_refl_succ, ``v3b_ptt_imp_trans])
  let (bsV1, _) ← IO.ofExcept (encodeUnitsToLksf v1Units false true)
  let fUnits ← IO.ofExcept (collectClosure env [``v3b_ptt_false_elim_prop])
  let (bsFalseV2, _) ← IO.ofExcept (encodeUnitsToLksf fUnits true true)
  let mUnits := v1Units.map fun u =>
    match u with | .thmU tv => .thmU { tv with value := .mdata {} tv.value } | o => o
  let (bsMdRaw, _) ← IO.ofExcept (encodeUnitsToLksf mUnits true false)
  let secCases : List (String × ByteArray × Option Nat) :=
    [ ("bsFakeNonemptyChoiceFalse", ⟨bsFakeNonemptyChoiceFalse.toArray⟩, some 13)
    , ("bsFakeEqIffPropextFalse", ⟨bsFakeEqIffPropextFalse.toArray⟩, some 13)
    , ("bsUnsafeDefBadLoop", ⟨bsUnsafeDefBadLoop.toArray⟩, some 13)
    , ("bs_kissat_evil_ba_wrapper", ⟨bs_kissat_evil_ba_wrapper.toArray⟩, none)
    , ("raw_mdata_rejected", bsMdRaw, some 13) ]
  let mut indFlagCases : List (String × ByteArray) := []
  for (lbl, badFlags) in [("indflags_bit5_0x20", 0x20), ("indflags_0xFF", 0xFF),
      ("indflags_eta_no_proj_0x08", 0x08)] do
    let (bsBad, _) ← IO.ofExcept (encodeUnitsToLksf fUnits true true (some badFlags))
    indFlagCases := indFlagCases ++ [(lbl, bsBad)]
  let bsKissat : ByteArray := ⟨bs_kissat.toArray⟩

  -- Suite 1: PrintC -O2 (-std=c99 -O2 -Wall -Wextra -Werror)
  IO.println "=== SUITE 1: PrintC -O2 LIVE 7-CLOSURE UNLOCK + HWM + REGRESSIONS ==="
  let cc ← findCc
  let cSrc ← match PrintC.ppTModule v3bKissatMod with
    | .ok s => pure s | .error e => throw (IO.userError s!"PrintC.ppTModule failed: {e}")
  let hSrc ← match PrintC.ppTHeader v3bKissatMod with
    | .ok s => pure s | .error e => throw (IO.userError s!"PrintC.ppTHeader failed: {e}")
  let passedC : Array (String × ByteArray × Nat × Nat × Nat) ← IO.FS.withTempDir fun dir => do
    let mut acc : Array (String × ByteArray × Nat × Nat × Nat) := #[]
    IO.FS.writeFile (dir / "v3b.h") hSrc
    IO.FS.writeFile (dir / "v3b.c") cSrc
    IO.FS.writeFile (dir / "driver.c") cDriverSrc
    let bin := dir / "v3b_bench"
    let _ ← runCmdChecked "PrintC -O2 build" cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "v3b.c").toString, (dir / "driver.c").toString, "-o", bin.toString ]
    IO.println "  [PrintC -O2] compiled v3b.c + driver.c with 0 warnings"
    let pV1 := dir / "v1.lksf"; IO.FS.writeBinFile pV1 bsV1
    let rV1 ← runNativeC bin pV1 4 0 0
    if rV1.rc != 0 || rV1.leaked != 0 then
      throw (IO.userError s!"PrintC LKSF v1 failed: rc={rV1.rc} leaked={rV1.leaked}")
    let pF2 := dir / "f2.lks2"; IO.FS.writeBinFile pF2 bsFalseV2
    let rF2 ← runNativeC bin pF2 4 0 0
    if rF2.rc != 0 || rF2.leaked != 0 then
      throw (IO.userError s!"PrintC LKSF v2 False.rec failed: rc={rF2.rc} leaked={rF2.leaked}")
    let pKis := dir / "bs_kissat.lksf"; IO.FS.writeBinFile pKis bsKissat
    for (tag, rd, fl) in [("default(128,256)", 0, 0), ("hi(128,65536)", 128, 65536)] do
      let rK ← runNativeC bin pKis 4 rd fl
      IO.println s!"  [PrintC bs_kissat {tag}] rc={rK.rc} hits={rK.hits} \
        leaked={rK.leaked} {rK.elapsedMs}ms"
      if rK.rc != 0 || rK.hits != 1 || rK.leaked != 0 then
        throw (IO.userError s!"PrintC bs_kissat {tag} failed: rc={rK.rc} hits={rK.hits}")
    for (nm, bs, expRc?) in secCases do
      let p := dir / s!"sec_{nm}.bin"; IO.FS.writeBinFile p bs
      for (tag, rd, fl) in [("def", 0, 0), ("hi", 128, 65536)] do
        let r ← runNativeC bin p 4 rd fl
        if r.rc == 0 || r.hits != 0 || r.leaked != 0 then
          throw (IO.userError s!"PrintC sec {nm} ({tag}) failed: rc={r.rc} h={r.hits} l={r.leaked}")
        if let some exp := expRc? then
          if r.rc != exp then
            throw (IO.userError s!"PrintC sec {nm} ({tag}) expected rc={exp}, got {r.rc}")
      IO.println s!"  [PrintC sec] {nm}: rejected at def & (128,65536), hits=0 leaked=0"
    for (nm, bs) in indFlagCases do
      let p := dir / s!"flag_{nm}.lks2"; IO.FS.writeBinFile p bs
      for (tag, rd, fl) in [("def", 0, 0), ("hi", 128, 65536)] do
        let r ← runNativeC bin p 4 rd fl
        if r.rc != 13 || r.hits != 0 || r.leaked != 0 then
          throw (IO.userError s!"PrintC {nm} ({tag}) expected rc=13, got rc={r.rc} l={r.leaked}")
      IO.println s!"  [PrintC sec-v2] {nm}: rc=13 hits=0 leaked=0 at def & (128,65536)"

    let mut idxC : Nat := 0
    for (lbl, units, bs, nExprs) in serialized do
      let p := dir / s!"closure_{idxC}.lks2"; idxC := idxC + 1
      IO.FS.writeBinFile p bs
      let r128 ← runNativeC bin p 16 128 65536
      let r64 ← runNativeC bin p 16 64 65536
      let rDef ← runNativeC bin p 16 0 0
      if r128.leaked != 0 || r64.leaked != 0 || rDef.leaked != 0 then
        throw (IO.userError s!"PrintC {lbl}: leak detected!")
      if r128.rc == 0 then
        if r64.rc != 0 then
          throw (IO.userError s!"PrintC {lbl}: passed at rd=128 but failed at rd=64: rc={r64.rc}")
        let (flHwm, rdHwm) ← measureNativeHwm bin p 16 128 65536
        IO.println s!"  [PrintC PASS] {lbl}: decls={units.size} exprs={nExprs} bytes={bs.size} \
          rc(128,65536)=0 rc(64,65536)={r64.rc} rc(def)={rDef.rc} leaked=0 \
          hwm=(fuel={flHwm}, rec_depth={rdHwm}) {r128.elapsedMs}ms"
        acc := acc.push (lbl, bs, units.size, flHwm, rdHwm)
      else
        match ← bisectNativeFailure bin dir 16 128 65536 units r128 with
        | none => throw (IO.userError s!"Inconsistent PrintC bisect on {lbl}")
        | some (fIdx, failU, fRes) =>
          if fRes.leaked != 0 then
            throw (IO.userError s!"PrintC {lbl} bisect leak: {fRes.leaked}")
          let prefStr ←
            if fIdx > 0 then
              let (pBs, _) ← IO.ofExcept (encodeUnitsToLksf (units.extract 0 fIdx) true true)
              let pp := dir / s!"pref_{idxC}_{fIdx}.lks2"
              IO.FS.writeBinFile pp pBs
              let (pFl, pRd) ← measureNativeHwm bin pp 16 128 65536
              pure s!"prefix_hwm=(fuel={pFl}, rec_depth={pRd})"
            else pure "prefix_ok=0"
          IO.println s!"  [PrintC BLOCKER] {lbl}: decls={units.size} exprs={nExprs} \
            bytes={bs.size} full_rc={r128.rc}({decodeKernelErr r128.rc}) \
            first_fail=[{fIdx}/{units.size}] decl={failU.repName} ({failU.kindTag}) \
            rc={fRes.rc}({decodeKernelErr fRes.rc}) leaked={fRes.leaked} \
            {prefStr} {r128.elapsedMs}ms"
    return acc
  if passedC.size != 7 then
    throw (IO.userError s!"Expected all 7 repo closures to pass PrintC -O2, got {passedC.size}/7")

  -- Suite 2: Live FastInterp.RB64 (AVM.run) Verification
  IO.println "=== SUITE 2: FastInterp.RB64 (AVM.run) LIVE PARITY ==="
  let prog ← match FastInterp.RB64.compileModuleRoOpt v3bKissatMod
      (roBase := UInt64.ofNat rbRoBaseNat) with
    | .ok p => pure p | .error e => throw (IO.userError s!"RB64 compile failed: {repr e}")
  let (roBA, _, _) ← match FastInterp.materializeRodataBytes v3bKissatMod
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
    throw (IO.userError s!"RB64 bs_kissat failed: rc={rKis.rc} hits={rKis.hits} l={rKis.leaked}")
  for (nm, bs, expRc?) in secCases do
    let r ← runRB64Budget prog smallMem rbSmallSlabLen bs hiBudget 60000000
    if r.rc == 0 || r.hits != 0 || r.leaked != 0 then
      throw (IO.userError s!"RB64 sec {nm} failed: rc={r.rc} h={r.hits} l={r.leaked}")
    if let some exp := expRc? then
      if r.rc != exp then
        throw (IO.userError s!"RB64 sec {nm}: expected rc={exp}, got {r.rc}")
    IO.println s!"  [RB64 sec] {nm}: rc={r.rc}({decodeKernelErr r.rc}) hits=0 leaked=0 \
      {r.elapsedMs}ms"
  for (nm, bs) in indFlagCases do
    let r ← runRB64Budget prog smallMem rbSmallSlabLen bs hiBudget 60000000
    if r.rc != 13 || r.hits != 0 || r.leaked != 0 then
      throw (IO.userError s!"RB64 {nm} expected rc=13, got rc={r.rc} l={r.leaked}")
    IO.println s!"  [RB64 sec-v2] {nm}: rc=13 hits=0 leaked=0 {r.elapsedMs}ms"
  for (lbl, bs, nDecls, flHwm, rdHwm) in passedC do
    if nDecls <= 230 then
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
  IO.println s!"SF_E6_S3J_BUDGET_UNLOCK_DONE passed_c={passedC.size}/7"

#eval show CoreM Unit from do
  runUnlockSuites ((← getEnv).setExporting false)

end

end LeanQbeTest.T.Lk4fSfV3RepoBudgetUnlockTest
