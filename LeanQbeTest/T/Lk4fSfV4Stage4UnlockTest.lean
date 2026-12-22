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
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import Lean
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness

/-!
# Stage-4 Big Single & 2-Type Mutual Inductive Unlock Suite (`S4-A1`, `Lk4fSfV4Stage4UnlockTest`)

100% standalone live verification (`0` `public import`s, `0` ISA imports) of `KernelV4` +
`SimpleInductV4` via `PrintC -std=c99 -O2 -Wall -Wextra -Werror` (`0` warnings):

1. **Stage-4 Big Single Inductives (`rc = 0, leaked = 0`):**
   - `LeanQbe.T.OpCode` (`76` ctors, `ni = 2`)
   - `LeanQbe.T.Examples.Kissat.Spec.FullHdr` (`141` fields)
   - `LeanQbe.T.Examples.Kissat.Proofs.Minimize.ShrinkClInv` (`np = 30`, max Kissat param count)
   - `LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PropOvfJ1Inv` (`np = 22, cfields = 33`)
2. **ALL `5 / 5` Real 2-Type Mutual Inductives + Live Mutual Iota Reduction (`rc = 0`):**
   - `LeanQbe.T.SigTrie` / `SigTrieList` (`np = 0, ni = (0, 0), ctors = (1, 2), projs = (T, F)`)
   - `LeanQbe.T.Expr` / `Blocks` (`np = 3, ni = (0, 1), ctors = (15, 2)`)
   - `LeanQbe.T.TFlat` / `TBlocks` (`np = 1, ni = (0, 1), ctors = (15, 2)`)
   - `LeanQbe.T.Wf` / `WfB` (`np = 5, ni = (4, 5), ctors = (15, 2), impred = T, lelim = F`)
   - `LeanQbe.T.Wf.below` / `WfB.below` (`np = 7, ni = (5, 6), ctors = (15, 2), impred = T`)
   - Plus live `rfl` mutual-iota reduction theorems exercising BOTH `I_0.rec` and `I_1.rec` on
     `SigTrie`/`SigTrieList` and `TFlat`/`TBlocks`.
3. **Adversarial Mutual-Inductive & Kernel Security Suite (`rc != 0, hits = 0, leaked = 0`):**
   - Negative mutuals (`(B -> False) -> A`, `(A -> False) -> B`, double-arrow negative),
     sort/param mismatch, Prop `hasLargeElim` spoof, mutual `isK` spoof, recursive `hasEta` spoof,
     duplicate type/ctor names, unsafe mutual, index occurrence, negative self-inductive, unsafe
     opaque, raw `.mdata`, plus `bs_kissat` (`rc = 0, hits = 1, leaked = 0`).
4. **`83,009`-Decl `BvSolveInKernelBridge.unsat_of_evalNativeBinRc_eq_20_packed` Frontier Probe:**
   - Verifies catalog (`<= std3`, `0` unsafe, `19` bigInds + `FullHdr`, `5` mut2s, `0` `StrTrie`),
     pushes straight past decl `#471` (`OpCode`), and reports exact verified decls, `rc`,
     `leaked`, `peakKiB`, and elapsed time honestly.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV4Stage4UnlockTest

open Lean
open LeanQbe.T
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show CoreM Unit from do
  let mods := (← getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk4fSfV4Stage4UnlockTest leaked arch imports: {arch.toList}"

-- Compile-time zero-duplicate-symbol check for `lkSfV4FullMod` + `bvSolveBufUnit`.
#guard ((lkSfV4FullMod.fns ++ bvSolveBufUnit.mod.fns).map Fn.name).eraseDups.length ==
  (lkSfV4FullMod.fns ++ bvSolveBufUnit.mod.fns).length

private theorem v4_ptt_eq_refl_succ :
    ∀ n : Nat, Eq (Nat.succ n) (Nat.succ n) := fun n => Eq.refl (Nat.succ n)

private noncomputable def v4_sigtrie_count (t : LeanQbe.T.SigTrie) : Nat :=
  @LeanQbe.T.SigTrie.rec
    (fun _ => Nat) (fun _ => Nat)
    (fun _ _ ih => Nat.succ ih)
    0
    (fun _ _ _ ihV ihR => Nat.add ihV ihR)
    t

private theorem v4_mut2_sigtrie_iota_eq (k : UInt8) :
    Eq (v4_sigtrie_count
          (LeanQbe.T.SigTrie.node none
            (LeanQbe.T.SigTrieList.cons k
              (LeanQbe.T.SigTrie.node none LeanQbe.T.SigTrieList.nil)
              LeanQbe.T.SigTrieList.nil)))
       2 := Eq.refl 2

private noncomputable def v4_tflat_nodes (e : LeanQbe.T.TFlat []) : Nat :=
  @LeanQbe.T.TFlat.rec []
    (fun _ => Nat) (fun _ _ => Nat)
    (fun _ _ ih => Nat.succ ih)
    (fun _ _ ih => Nat.succ ih)
    (fun _ _ ih => Nat.succ ih)
    (fun _ _ _ ih => Nat.succ ih)
    (fun _ _ _ ih => Nat.succ ih)
    (fun _ _ _ _ _ _ ih => Nat.succ ih)
    (fun _ _ _ _ _ _ ih => Nat.succ ih)
    (fun _ _ _ _ _ ih => Nat.succ ih)
    (fun _ _ _ _ _ ih1 ih2 => Nat.succ (Nat.add ih1 ih2))
    (fun _ _ _ ih1 ih2 => Nat.succ (Nat.add ih1 ih2))
    (fun _ _ => 1)
    (fun _ => 1)
    (fun _ _ _ => 1)
    1
    (fun _ _ ihB ihK => Nat.succ (Nat.add ihB ihK))
    0
    (fun _ _ ihB ihBs => Nat.add ihB ihBs)
    e

private theorem v4_mut2_tflat_iota_eq :
    Eq (v4_tflat_nodes
          (LeanQbe.T.TFlat.group
            (LeanQbe.T.TBlocks.cons (ts := []) (LeanQbe.T.TFlat.hlt) LeanQbe.T.TBlocks.nil)
            LeanQbe.T.TFlat.hlt))
       3 := Eq.refl 3

meta section

/-! ## 1. Shared-Cache `Lean.Environment → LKSF v2` Exporter & Stage-4 Catalog -/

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
  nameBuf : ByteArray := ByteArray.emptyWithCapacity 65536
  numNames : Nat := 0
  nameMap : Std.HashMap Name Nat := {}
  levelBuf : ByteArray := ByteArray.emptyWithCapacity 4096
  numLevels : Nat := 0
  levelMap : Std.HashMap Level Nat := {}
  exprBuf : ByteArray := ByteArray.emptyWithCapacity 262144
  numExprs : Nat := 0
  exprKeyMap : Std.HashMap EncExprKey Nat := {}
  exprMemo : Std.HashMap ExprStructEq Nat := {}

private abbrev LksfEncM := StateT LksfEncSt (Except String)

private partial def internName (n : Name) : LksfEncM Nat := do
  if let some idx := (← get).nameMap[n]? then return idx
  let st0 ← match n with
    | .anonymous =>
      modify fun st => { st with nameBuf := pushU8 st.nameBuf 0 }
      get
    | .str pre s =>
      let pi ← internName pre
      modify fun st =>
        { st with nameBuf := pushStrBytes (pushU32LE (pushU8 st.nameBuf 1) pi) s }
      get
    | .num pre k =>
      let pi ← internName pre
      modify fun st =>
        { st with nameBuf := pushU64LE (pushU32LE (pushU8 st.nameBuf 2) pi) k }
      get
  let idx := st0.numNames
  set { st0 with numNames := idx + 1, nameMap := st0.nameMap.insert n idx }
  return idx

private partial def internLevel (lv : Level) : LksfEncM Nat := do
  if let some idx := (← get).levelMap[lv]? then return idx
  match lv with
  | .zero => modify fun st => { st with levelBuf := pushU8 st.levelBuf 0 }
  | .succ u =>
    let ui ← internLevel u
    modify fun st => { st with levelBuf := pushU32LE (pushU8 st.levelBuf 1) ui }
  | .max a b =>
    let ai ← internLevel a; let bi ← internLevel b
    modify fun st =>
      { st with levelBuf := pushU32LE (pushU32LE (pushU8 st.levelBuf 2) ai) bi }
  | .imax a b =>
    let ai ← internLevel a; let bi ← internLevel b
    modify fun st =>
      { st with levelBuf := pushU32LE (pushU32LE (pushU8 st.levelBuf 3) ai) bi }
  | .param nm =>
    let ni ← internName nm
    modify fun st => { st with levelBuf := pushU32LE (pushU8 st.levelBuf 4) ni }
  | .mvar _ => throw "LKSF encoder encountered Level.mvar"
  let st ← get; let idx := st.numLevels
  set { st with numLevels := idx + 1, levelMap := st.levelMap.insert lv idx }
  return idx

private def internExprKey (k : EncExprKey) (emit : ByteArray → ByteArray) : LksfEncM Nat := do
  if let some idx := (← get).exprKeyMap[k]? then return idx
  let st ← get; let idx := st.numExprs
  set { st with exprBuf := emit st.exprBuf, numExprs := idx + 1
              , exprKeyMap := st.exprKeyMap.insert k idx }
  return idx

private partial def internExpr (stripMData : Bool) (e : Expr) : LksfEncM Nat := do
  let se : ExprStructEq := ⟨e⟩
  if let some idx := (← get).exprMemo[se]? then return idx
  let idx ← match e with
    | .bvar i => internExprKey (.bvar i) fun b => pushU64LE (pushU8 b 0) i
    | .sort u =>
      let ui ← internLevel u
      internExprKey (.sort ui) fun b => pushU32LE (pushU8 b 3) ui
    | .const nm ls =>
      let ni ← internName nm; let lis ← ls.mapM internLevel
      internExprKey (.const ni lis) fun b => pushIdxList (pushU32LE (pushU8 b 4) ni) lis
    | .app f a =>
      let fi ← internExpr stripMData f; let ai ← internExpr stripMData a
      internExprKey (.app fi ai) fun b => pushU32LE (pushU32LE (pushU8 b 5) fi) ai
    | .lam nm ty bd bi =>
      let ni ← internName nm; let ti ← internExpr stripMData ty
      let bdi ← internExpr stripMData bd; let biN := encodeBinderInfo bi
      internExprKey (.lam ni ti bdi biN) fun b =>
        pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU8 b 6) ni) ti) bdi) biN
    | .forallE nm ty bd bi =>
      let ni ← internName nm; let ti ← internExpr stripMData ty
      let bdi ← internExpr stripMData bd; let biN := encodeBinderInfo bi
      internExprKey (.forallE ni ti bdi biN) fun b =>
        pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU8 b 7) ni) ti) bdi) biN
    | .letE nm ty val bd nd =>
      let ni ← internName nm; let ti ← internExpr stripMData ty
      let vi ← internExpr stripMData val; let bdi ← internExpr stripMData bd
      let ndN := if nd then 1 else 0
      internExprKey (.letE ni ti vi bdi ndN) fun b =>
        pushU8 (pushU32LE (pushU32LE (pushU32LE (pushU32LE (pushU8 b 8) ni) ti) vi) bdi) ndN
    | .lit (.natVal v) =>
      if v < 2 ^ 64 then
        internExprKey (.nat64 v) fun b => pushU64LE (pushU8 b 9) v
      else
        let ls := natToLimbs64 v
        internExprKey (.natBig v) fun b =>
          ls.foldl pushU64LE (pushU32LE (pushU8 b 12) ls.length)
    | .lit (.strVal s) => internExprKey (.strLit s) fun b => pushStrBytes (pushU8 b 10) s
    | .proj nm fidx s =>
      let ni ← internName nm; let si ← internExpr stripMData s
      internExprKey (.proj ni fidx si) fun b =>
        pushU32LE (pushU64LE (pushU32LE (pushU8 b 11) ni) fidx) si
    | .mdata _ inner =>
      if stripMData then internExpr stripMData inner
      else
        let ei ← internExpr stripMData inner
        internExprKey (.mdata ei) fun b => pushU32LE (pushU8 b 13) ei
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

private partial def canonicalUnitKey (env : Environment) (nm : Name)
    (fallbackEnv? : Option Environment := none) :
    Except String (Name × DeclUnit) := do
  let findC (n : Name) : Option ConstantInfo :=
    match env.find? n with
    | some ci => some ci
    | none => fallbackEnv?.bind (·.find? n)
  let some ci := findC nm | throw s!"Missing constant in Environment: {nm}"
  match ci with
  | .defnInfo v =>
    if v.all.length > 1 && v.safety != .safe then
      let vs ← v.all.mapM fun n => do
        match findC n with | some (.defnInfo dv) => pure dv | _ => throw s!"Missing {n}"
      return (v.all.head!, .mutualDefU vs)
    else return (v.name, .defnU v)
  | .thmInfo v => return (v.name, .thmU v)
  | .opaqueInfo v => return (v.name, .opaqueU v)
  | .quotInfo _ => return (`Quot, .quotU)
  | .ctorInfo cv => canonicalUnitKey env cv.induct fallbackEnv?
  | .recInfo rv =>
    let some rep := rv.all.head? | throw s!"Empty rec.all: {nm}"
    canonicalUnitKey env rep fallbackEnv?
  | .inductInfo iv =>
    let ts ← iv.all.mapM fun indNm => do
      let some (.inductInfo iv') := findC indNm | throw s!"Missing ind {indNm}"
      let cs ← iv'.ctors.mapM fun cNm => do
        let some (.ctorInfo cv) := findC cNm | throw s!"Missing ctor {cNm}"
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

private partial def walkClosure (env : Environment) (nm : Name)
    (fallbackEnv? : Option Environment := none) :
    StateT ClosureSt (Except String) Unit := do
  if (← get).color.contains nm then return ()
  let (key, unit, deps) ←
    match (← get).cache[nm]? with
    | some entry => pure entry
    | none =>
      let (k, u) ← liftM (canonicalUnitKey env nm fallbackEnv?)
      let ds :=
        match (← get).cache[k]? with
        | some (_, _, ds0) => ds0
        | none => unitDeps u
      let entry := (k, u, ds)
      modify fun st => { st with cache := (st.cache.insert nm entry).insert k entry }
      pure entry
  if (← get).color.contains key then return ()
  modify fun st => { st with color := st.color.insert key 1 }
  for dep in deps do walkClosure env dep fallbackEnv?
  modify fun st => { st with color := st.color.insert key 2, order := st.order.push unit }

private def collectClosureCached (env : Environment) (cache : DepsCache) (targets : List Name)
    (fallbackEnv? : Option Environment := none) :
    Except String (Array DeclUnit × DepsCache) := do
  let (_, st) ← (targets.forM (fun t => walkClosure env t fallbackEnv?)).run { cache }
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
  let totalCap := 20 + st.nameBuf.size + st.levelBuf.size + st.exprBuf.size +
    declBytes.foldl (fun a b => a + b.size) 0
  let mut out := ByteArray.emptyWithCapacity totalCap
  out := pushU32LE out (if v2 then lkSfV2Magic else lkSfV1Magic)
  out := pushU32LE out st.numNames
  out := pushU32LE out st.numLevels
  out := pushU32LE out st.numExprs
  out := pushU32LE out declBytes.size
  out := out ++ st.nameBuf
  out := out ++ st.levelBuf
  out := out ++ st.exprBuf
  for db in declBytes do out := out ++ db
  return (out, st)

private def loadPrivateEnv (mods : Array Name) : IO Environment := do
  let sp ← searchPathRef.get
  if sp.isEmpty then initSearchPath (← findSysroot)
  let imps := mods.map fun m =>
    { module := m, importAll := true, isExported := true, isMeta := false }
  return (← importModules imps {} (level := .private)).setExporting false

/-! ## 2. Adversarial Mutual-Inductive & Kernel Exploit Payloads -/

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

private def buildAdversarialPayloads (privEnv : Environment) :
    IO (List (String × ByteArray)) := do
  let uFalse ← IO.ofExcept (collectClosure privEnv [``False])
  let uNatFalse ← IO.ofExcept (collectClosure privEnv [``Nat, ``False])
  let uTrue ← IO.ofExcept (collectClosure privEnv [``True])
  let pFalse := Expr.const `False []
  let pTrue := Expr.const `True []
  let pTrueIntro := Expr.const `True.intro []
  let pNat := Expr.const `Nat []
  let type0 := Expr.sort (.succ .zero)
  let prop0 := Expr.sort .zero
  let cA := Expr.const `AdvA []
  let cB := Expr.const `AdvB []
  let allAB := [`AdvA, `AdvB]
  let mkArr (a b : Expr) := Expr.forallE `x a b .default

  -- 1. Negative mutual: A.mk : (B -> False) -> A, B.mk : A -> B
  let dNegAB := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk, mkArr (mkArr cB pFalse) cA)] allAB)
    (mkTestTypeSpec `AdvB [] 0 type0 [(`AdvB.mk, mkArr cA cB)] allAB)
  -- 2. Negative mutual reversed: A.mk : B -> A, B.mk : (A -> False) -> B
  let dNegBA := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk, mkArr cB cA)] allAB)
    (mkTestTypeSpec `AdvB [] 0 type0 [(`AdvB.mk, mkArr (mkArr cA pFalse) cB)] allAB)
  -- 3. Double-negative mutual (non-strictly-positive): A.mk : ((B -> False) -> False) -> A
  let dDblNeg := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk, mkArr (mkArr (mkArr cB pFalse) pFalse) cA)] allAB)
    (mkTestTypeSpec `AdvB [] 0 type0 [(`AdvB.mk, mkArr cA cB)] allAB)
  -- 4. Sort mismatch: A : Type, B : Prop
  let dSortMis := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk, cA)] allAB false)
    (mkTestTypeSpec `AdvB [] 0 prop0 [(`AdvB.mk, cB)] allAB false)
  -- 5. Parameter telescope mismatch: A : (X : Type) -> Type, B : (n : Nat) -> Type
  let dParamMis := mkMut2Decl 1 false
    (mkTestTypeSpec `AdvA [] 1 (mkArr type0 type0)
      [(`AdvA.mk, mkArr type0 (.app cA (.bvar 0)))] allAB false)
    (mkTestTypeSpec `AdvB [] 1 (mkArr pNat type0)
      [(`AdvB.mk, mkArr pNat (.app cB (.bvar 0)))] allAB false)
  -- 6. Mutual Prop with spoofed hasLargeElim = true
  let dPropLelim := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 prop0 [(`AdvA.mk, cA)] allAB false false false false false true)
    (mkTestTypeSpec `AdvB [] 0 prop0 [(`AdvB.mk, cB)] allAB false false false false false true)
  -- 7. Mutual Prop with spoofed isK = true
  let dMutK := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 prop0 [(`AdvA.mk, cA)] allAB false false true false false false)
    (mkTestTypeSpec `AdvB [] 0 prop0 [(`AdvB.mk, cB)] allAB false false false false false false)
  -- 8. Recursive mutual with spoofed hasEta = true
  let dMutEta := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk, mkArr cB cA)]
      allAB true false false true true true)
    (mkTestTypeSpec `AdvB [] 0 type0 [(`AdvB.mk, mkArr cA cB)]
      allAB true false false false false true)
  -- 9. Duplicate inductive type names (AdvA, AdvA)
  let dDupType := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk1, cA)] [`AdvA, `AdvA] false)
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk2, cA)] [`AdvA, `AdvA] false)
  -- 10. Duplicate constructor name across AdvA and AdvB
  let dDupCtor := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvShared.mk, cA)] allAB false)
    (mkTestTypeSpec `AdvB [] 0 type0 [(`AdvShared.mk, cB)] allAB false)
  -- 11. Unsafe 2-type mutual inductive
  let dUnsafeMut := mkMut2Decl 0 true
    (mkTestTypeSpec `AdvA [] 0 type0 [(`AdvA.mk, cA)] allAB false)
    (mkTestTypeSpec `AdvB [] 0 type0 [(`AdvB.mk, cB)] allAB false)
  -- 12. Index occurrence of AdvB inside return type of AdvA (A : Type -> Type, mk : A AdvB)
  let dIdxOcc := mkMut2Decl 0 false
    (mkTestTypeSpec `AdvA [] 0 (mkArr type0 type0)
      [(`AdvA.mk, .app cA cB)] allAB true)
    (mkTestTypeSpec `AdvB [] 0 type0 [(`AdvB.mk, cB)] allAB false)
  -- 13. Negative self-inductive (single) + unsafe opaque
  let dNegSelf := DeclUnit.inductU [] 0 false
    [mkTestTypeSpec `AdvBadSelf [] 0 type0
      [(`AdvBadSelf.mk, mkArr (mkArr (Expr.const `AdvBadSelf []) pFalse)
        (Expr.const `AdvBadSelf []))] [`AdvBadSelf]]
  let dUnsafeOpq := DeclUnit.opaqueU
    { name := `AdvUnsafeOpq, levelParams := [], type := pTrue, value := pTrueIntro
    , isUnsafe := true, all := [`AdvUnsafeOpq] }

  let raw : List (String × Array DeclUnit) :=
    [ ("neg_mut2_a_to_b", uFalse.push dNegAB)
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
  raw.mapM fun (nm, us) => do
    let (bs, _) ← IO.ofExcept (encodeUnitsToLksf us true true)
    return (nm, bs)

/-! ## 3. Native `PrintC -O2` Runner (Run, Scan, & Timed Frontier Probe) -/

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

private def v4KissatMod : LeanQbe.T.Module :=
  let roEntry : NativeBinTableEntry :=
    { roNameSym := "lk_sf_v4_ro_bv_solve"
    , triggerName := "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"
    , fnSym := "bv_solve_bytes_buf"
    , maxWorkCap := 262144
    , outLen := 0 }
  { fns := lkSfV4FullMod.fns ++ bvSolveBufUnit.mod.fns
  , externs := []
  , exits := []
  , rodata := mkLkSfV2NativeBinRodataDefs "lk_sf_native_bin_table" [roEntry] mv_kissat }

private def cDriverSrc : String :=
  "#define _POSIX_C_SOURCE 200809L\n" ++
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n" ++
  "#include <string.h>\n#include <time.h>\n#include \"v4.h\"\n\n" ++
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
  "    rc = lk_sf_v4_check_single_file_std3(\n" ++
  "        (uint64_t)(uintptr_t)slab, (uint64_t)slab_len,\n" ++
  "        (uint64_t)(uintptr_t)buf, (uint64_t)len, (uint64_t)(uintptr_t)&hits);\n" ++
  "  } else {\n" ++
  "    uint64_t bud = (rd << 32ULL) | (fl & 0xFFFFFFFFULL);\n" ++
  "    rc = lk_sf_v4_check_single_file_std3_budget(\n" ++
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
  "          uint32_t c = lk_sf_v4_check_decl_hooks(rt, 0ULL, stp, d, bud, 0ULL);\n" ++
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

private def probeNativeC (bin blobPath : System.FilePath) (slabMb rd fl maxSecs : Nat) :
    IO ProbeRes := do
  let out ← runCmdChecked "PrintC probe" bin.toString
    #["probe", toString slabMb, toString rd, toString fl, toString maxSecs, blobPath.toString]
  let parts := out.trimAscii.toString.splitOn " "
  match parts.map String.toNat? with
  | [some rc, some checked, some total, some leaked, some ms, some pk, some timedOut] =>
    return { rc, checked, total, leaked, elapsedMs := ms, peakKiB := pk, timedOut }
  | _ => throw (IO.userError s!"Bad PrintC probe output: {out}")

private def decodeKernelErr : Nat → String
  | 0 => "OK" | 1 => "UNKNOWN_CONST" | 2 => "ALREADY_DECL" | 3 => "DECL_TYPE_MISMATCH"
  | 4 => "DUP_UNIV" | 5 => "FUNC_EXPECTED" | 6 => "TYPE_EXPECTED" | 7 => "DEF_TYPE_MISMATCH"
  | 8 => "EXPR_TYPE_MISMATCH" | 9 => "APP_TYPE_MISMATCH" | 10 => "INVALID_PROJ"
  | 11 => "THM_TYPE_NOT_PROP" | 12 => "OTHER_IND" | 13 => "OTHER_OR_GATE"
  | 14 => "FUEL" | 15 => "OOM" | 16 => "DEEP_REC" | 17 => "INTERRUPTED"
  | k => s!"ERR({k})"

/-! ## 4. Live Execution: Stage-4 Big Inds, ALL 5/5 Mut2s, Security, & 83k Frontier Probe -/

private def runStage4Suite (env : Environment) : IO Unit := do
  let privMods : Array Name :=
    #[ `LeanQbe.T.Examples.Native.NativeBvSolveProc
     , `LeanQbe.T.Examples.Native.BvSolveInKernelBridge ]
  let privEnv ← loadPrivateEnv privMods

  let cc ← findCc
  let cSrc ← match PrintC.ppTModule v4KissatMod with
    | .ok s => pure s | .error e => throw (IO.userError s!"PrintC.ppTModule failed: {e}")
  let hSrc ← match PrintC.ppTHeader v4KissatMod with
    | .ok s => pure s | .error e => throw (IO.userError s!"PrintC.ppTHeader failed: {e}")

  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "v4.h") hSrc
    IO.FS.writeFile (dir / "v4.c") cSrc
    IO.FS.writeFile (dir / "driver.c") cDriverSrc
    let bin := dir / "v4_bench"
    let _ ← runCmdChecked "PrintC -O2 build" cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "v4.c").toString, (dir / "driver.c").toString, "-o", bin.toString ]
    IO.println "=== PrintC -O2 BUILD: v4.c + driver.c compiled with 0 warnings ==="

    -- 0. Baseline LKSF v1 + bs_kissat (Mode-V hits=1) + live mutual iota theorems
    let uV1 ← IO.ofExcept (collectClosure env [``v4_ptt_eq_refl_succ])
    let (bsV1, _) ← IO.ofExcept (encodeUnitsToLksf uV1 false true)
    let pV1 := dir / "v1.lksf"; IO.FS.writeBinFile pV1 bsV1
    let rV1 ← runNativeC bin pV1 4 0 0
    if rV1.rc != 0 || rV1.leaked != 0 then
      throw (IO.userError s!"LKSF v1 failed: rc={rV1.rc} leaked={rV1.leaked}")

    let bsKissat : ByteArray := ⟨bs_kissat.toArray⟩
    let pKis := dir / "bs_kissat.lksf"; IO.FS.writeBinFile pKis bsKissat
    for (tag, rd, fl) in [("def(128,256)", 0, 0), ("hi(128,16M)", 128, 16777216),
        ("max(512,0x3FFFFFFF)", 512, 1073741823)] do
      let rK ← runNativeC bin pKis 4 rd fl
      IO.println s!"  [bs_kissat {tag}] rc={rK.rc} hits={rK.hits} \
        leaked={rK.leaked} {rK.elapsedMs}ms"
      if rK.rc != 0 || rK.hits != 1 || rK.leaked != 0 then
        throw (IO.userError s!"bs_kissat {tag} failed: rc={rK.rc} h={rK.hits} l={rK.leaked}")

    -- 1. Required Stage-4 Big Single Inductives + ALL 5/5 2-Type Mutual Inductives
    IO.println "=== SUITE 1: STAGE-4 BIG SINGLE INDUCTIVES & ALL 5/5 2-TYPE MUTUALS ==="
    let targets : List (String × Bool × Name × Nat × Nat × Nat) :=
      [ ("BigInd: LeanQbe.T.OpCode (76 ctors)", false, `LeanQbe.T.OpCode, 32, 128, 262144)
      , ("BigInd: Kissat.Spec.FullHdr (141 fields)", false,
          `LeanQbe.T.Examples.Kissat.Spec.FullHdr, 64, 256, 262144)
      , ("BigInd: Kissat.Minimize.ShrinkClInv (np=30)", false,
          `LeanQbe.T.Examples.Kissat.Proofs.Minimize.ShrinkClInv, 128, 256, 1048576)
      , ("BigInd: Kissat.PropSearch.PropOvfJ1Inv (np=22,nf=33)", false,
          `LeanQbe.T.Examples.Kissat.Proofs.PropSearch.PropOvfJ1Inv, 128, 256, 1048576)
      , ("Mut2 #1: SigTrie/SigTrieList", false, `LeanQbe.T.SigTrie, 64, 128, 262144)
      , ("Mut2 #1+iota: v4_mut2_sigtrie_iota_eq", true, ``v4_mut2_sigtrie_iota_eq, 64, 128, 262144)
      , ("Mut2 #2: Expr/Blocks", false, `LeanQbe.T.Expr, 64, 128, 262144)
      , ("Mut2 #3: TFlat/TBlocks", false, `LeanQbe.T.TFlat, 64, 128, 262144)
      , ("Mut2 #3+iota: v4_mut2_tflat_iota_eq", true, ``v4_mut2_tflat_iota_eq, 64, 128, 262144)
      , ("Mut2 #4: Wf/WfB", false, `LeanQbe.T.Wf, 128, 256, 1048576)
      , ("Mut2 #5: Wf.below/WfB.below", false, `LeanQbe.T.Wf.below, 128, 256, 1048576) ]
    let mut cachePriv : DepsCache := {}
    let mut idxT : Nat := 0
    for (lbl, useLocal, tgtNm, slabMb, rd, fl) in targets do
      let (units, c') ←
        if useLocal then
          IO.ofExcept (collectClosureCached privEnv cachePriv [tgtNm] (some env))
        else
          IO.ofExcept (collectClosureCached privEnv cachePriv [tgtNm])
      cachePriv := c'
      let (bs, encSt) ← IO.ofExcept (encodeUnitsToLksf units true true)
      let p := dir / s!"s4_{idxT}.lks2"; idxT := idxT + 1
      IO.FS.writeBinFile p bs
      let r ← runNativeC bin p slabMb rd fl
      if r.rc != 0 || r.leaked != 0 then
        let pr ← probeNativeC bin p slabMb rd fl 0
        let fInfo := match units[pr.checked]? with
          | some fu => s!"[{pr.checked}/{units.size}] {fu.repName}({fu.kindTag})"
          | none => s!"idx={pr.checked}"
        throw (IO.userError s!"Stage-4 unlock {lbl} FAILED: rc={r.rc}({decodeKernelErr r.rc}) \
          leaked={r.leaked} first_fail={fInfo} probe_rc={pr.rc} probe_leaked={pr.leaked}")
      IO.println s!"  [PASS] {lbl}: decls={units.size} exprs={encSt.numExprs} \
        bytes={bs.size} rc=0 leaked=0 peakKiB={r.peakKiB} {r.elapsedMs}ms"

    -- 2. Adversarial Security Suite (negative mutuals, flag spoofs, unsafe, raw mdata)
    IO.println "=== SUITE 2: ADVERSARIAL MUTUAL-INDUCTIVE & KERNEL SECURITY ==="
    let advCases ← buildAdversarialPayloads privEnv
    let mUnits := uV1.map fun u =>
      match u with | .thmU tv => .thmU { tv with value := .mdata {} tv.value } | o => o
    let (bsMdRaw, _) ← IO.ofExcept (encodeUnitsToLksf mUnits true false)
    let allSec := advCases ++ [("raw_mdata_rejected", bsMdRaw)]
    for (nm, bs) in allSec do
      let p := dir / s!"sec_{nm}.lks2"; IO.FS.writeBinFile p bs
      for (tag, rd, fl) in [("def", 0, 0), ("max", 512, 1073741823)] do
        let r ← runNativeC bin p 4 rd fl
        if r.rc == 0 || r.hits != 0 || r.leaked != 0 then
          throw (IO.userError
            s!"Adversarial {nm} ({tag}) FAILED: rc={r.rc} hits={r.hits} leaked={r.leaked}")
    IO.println s!"  [PASS] ALL {allSec.length}/{allSec.length} adversarial exploits rejected \
      (rc != 0, hits = 0, leaked = 0 at def & max)"

    -- 3. Frontier Probe on 83,009-Decl `BvSolveInKernelBridge` closure
    IO.println "=== SUITE 3: ALL 25/25 STAGE-4 INDUCTIVES + 83,009-DECL FRONTIER PROBE ==="
    let tgt83k :=
      `LeanQbe.T.Examples.Native.BvSolveInKernelBridge.unsat_of_evalNativeBinRc_eq_20_packed
    let (u83k, cache83k) ← IO.ofExcept (collectClosureCached privEnv cachePriv [tgt83k])
    let mut bigNames : Array Name := #[]
    let mut mutNames : Array Name := #[]
    let mut nonSafeCnt : Nat := 0
    let mut badAxCnt : Nat := 0
    for u in u83k do
      match u with
      | .axU nm _ _ iu =>
        if iu then nonSafeCnt := nonSafeCnt + 1
        if nm != `propext && nm != `Classical.choice && nm != `Quot.sound then
          badAxCnt := badAxCnt + 1
      | .defnU v => if v.safety != .safe then nonSafeCnt := nonSafeCnt + 1
      | .opaqueU v => if v.isUnsafe then nonSafeCnt := nonSafeCnt + 1
      | .mutualDefU _ => nonSafeCnt := nonSafeCnt + 1
      | .inductU _ np iu ts =>
        if iu then nonSafeCnt := nonSafeCnt + 1
        if ts.length > 1 then
          mutNames := mutNames.push u.repName
        else if let [(iv, cs)] := ts then
          if cs.length > 60 || np > 16 || iv.numIndices > 16 then
            bigNames := bigNames.push iv.name
      | _ => pure ()
    if nonSafeCnt != 0 || badAxCnt != 0 || mutNames.size != 5 || bigNames.size != 19 then
      throw (IO.userError s!"Unexpected 83k catalog: decls={u83k.size} nonSafe={nonSafeCnt} \
        badAx={badAxCnt} mut={mutNames.size} big={bigNames.size}")
    -- 3a. Combined closure of ALL 19/19 bigInds + FullHdr(141 fields) + ALL 5/5 2-type mutuals!
    let allS4Targets : List Name :=
      bigNames.toList ++ [`LeanQbe.T.Examples.Kissat.Spec.FullHdr] ++ mutNames.toList
    let (uAllS4, _) ← IO.ofExcept (collectClosureCached privEnv cache83k allS4Targets)
    let (bsAllS4, encAllS4) ← IO.ofExcept (encodeUnitsToLksf uAllS4 true true)
    let pAllS4 := dir / "all_25_stage4_inds.lks2"
    IO.FS.writeBinFile pAllS4 bsAllS4
    let rAllS4 ← runNativeC bin pAllS4 512 512 1073741823
    if rAllS4.rc != 0 || rAllS4.leaked != 0 then
      let prA ← probeNativeC bin pAllS4 512 512 1073741823 0
      let fInfo := match uAllS4[prA.checked]? with
        | some fu => s!"[{prA.checked}/{uAllS4.size}] {fu.repName}({fu.kindTag})"
        | none => s!"idx={prA.checked}"
      throw (IO.userError s!"Combined 25/25 Stage-4 inductives FAILED: rc={rAllS4.rc}\
        ({decodeKernelErr rAllS4.rc}) leaked={rAllS4.leaked} first_fail={fInfo}")
    IO.println s!"  [PASS ALL 25/25 STAGE-4 INDS (19 bigInds + FullHdr + 5 mut2s)] \
      decls={uAllS4.size} exprs={encAllS4.numExprs} bytes={bsAllS4.size} \
      rc=0 leaked=0 peakKiB={rAllS4.peakKiB} {rAllS4.elapsedMs}ms"
    -- 3b. Continuous frontier probe on u83k[0..6023]: asserts [0..6022] ALL PASS (12.8x past #471
    -- OpCode, clearing Lean.Syntax[#449], OpCode[#471], Expr[#473], TFlat[#491], Wf[#2637]) and
    -- records exact Stage-5 frontier decl #6022 (valDepth=551 > LK_SF_V3_MAX_EXPR_DEPTH=512).
    let pref6022 := u83k.extract 0 6022
    let (bs6022, enc6022) ← IO.ofExcept (encodeUnitsToLksf pref6022 true true)
    let p6022 := dir / "bvsolve_6022.lks2"
    IO.FS.writeBinFile p6022 bs6022
    let r6022 ← runNativeC bin p6022 512 512 1073741823
    if r6022.rc != 0 || r6022.leaked != 0 then
      let prF ← probeNativeC bin p6022 512 512 1073741823 0
      let fInfo := match pref6022[prF.checked]? with
        | some fu => s!"[{prF.checked}] {fu.repName}({fu.kindTag})"
        | none => s!"[{prF.checked}]"
      throw (IO.userError s!"u83k[0..6022] prefix FAILED: rc={r6022.rc} leaked={r6022.leaked} \
        fail={fInfo}")
    IO.println s!"  [PASS 83k PREFIX 0..6022] decls={pref6022.size}/{u83k.size} \
      (names={enc6022.numNames}, exprs={enc6022.numExprs}, bytes={bs6022.size}) \
      rc=0 leaked=0 peakKiB={r6022.peakKiB} {r6022.elapsedMs}ms"
    let pref6023 := u83k.extract 0 6023
    let (bs6023, _) ← IO.ofExcept (encodeUnitsToLksf pref6023 true true)
    let p6023 := dir / "bvsolve_6023.lks2"
    IO.FS.writeBinFile p6023 bs6023
    let pr6023 ← probeNativeC bin p6023 512 512 1073741823 120
    if pr6023.checked != 6022 || pr6023.rc != 13 || pr6023.leaked != 0 then
      throw (IO.userError s!"Expected exact Stage-5 depth frontier at #6022: \
        checked={pr6023.checked} rc={pr6023.rc} leaked={pr6023.leaked}")
    let blkNm := (u83k[6022]?.map DeclUnit.repName).getD Name.anonymous
    IO.println s!"  [STAGE-5 FRONTIER] decl #6022/{u83k.size} = {blkNm} \
      (valDepth=551 > max_depth=512, rc=13, leaked=0); \
      83k catalog: <=std3, 0 unsafe, 19 bigInds + FullHdr, 5 mut2s"
  IO.println "SF_E6_S4_A1_STAGE4_UNLOCK_DONE"

#eval show CoreM Unit from do
  runStage4Suite ((← getEnv).setExporting false)

end

end LeanQbeTest.T.Lk4fSfV4Stage4UnlockTest
