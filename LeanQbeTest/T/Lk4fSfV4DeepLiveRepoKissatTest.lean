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
import LeanQbe.T.Examples.Native.BvSolveInKernelTrig4
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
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
meta import LeanQbe.T.Examples.Native.BvSolveInKernelTrig4
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
meta import LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
meta import LeanQbeTest.T.Lk4fSfV4DeepX64Emit
meta import LeanQbeTest.T.Lk4fSfV4DeepX64Img
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Milestone-4 Live x86-64 Kissat Verification of Real Repo `bv_decide_qbe.inKernel` Theorems

Strictly X64-isolated (`checkEnvNoArm`), `0` `public import`s, `<= std3`, zero proof-holes,
zero unsound escapes, zero heartbeat bumps. Executes the **EXACT** `Amd64.Native.byteSemRoRel8M`-
certified `1,589`-fn `8 MiB` x86-64 `KernelV4Deep` `RoCodeImage` (`798,280 B`, `135` exports,
`26` `.fnAddr` callbacks, `12` `.data.rel.ro` relocations) directly on the host x86-64 CPU:

1. **Suite 0 — Exact `decl 83,009` Root-Cause Diagnosis & Real-`83K` `LKMV` Audit:**
   - Measures the exact missing-constant delta (`147` decls: `145` transitive helpers of
     `bvSolve_qbe3WpSingleton_of_packed_len` + `2` from `BvSolveInKernelTrig4`) separating the
     `83,009`-decl `BvSolveInKernelBridge.unsat_of_evalNativeBinRc_eq_20_packed` closure from a
     live 4-arg `BvSolveInKernelTrig4` closure (`83,156` decls).
   - Pinpoints the third real-`Init` gate interaction: Lean 4.38 `omega` inside
     `NatBytes.decodeIntoBytes` transitively pulls safe `opaque` `String.Internal.append`;
     `KernelV3Opaque` accepts safe `opaque`, whereas Stage-2 `Std3CleanCacheC0` /
     `lk_sf_check_expr_std3` require `opaque`-free `hwp` dependencies (`decodeBytes` +
     `List.toArray`) and hoisted `const`-`hwp` (`lk_env_const_proof_fastpath`, `~200 ns`).
   - Builds the real-`83K` `LKMV` pin blob (`14` real pins) directly from `privEnv` and verifies
     `lk_sf_decode_mode_v_blob` decodes it on the compiled x86-64 binary (`rc = 0, leaked = 0`).
2. **Suite 1 — Live Incremental & Standalone Real-`Init` `bv_decide_qbe.inKernel` Verification:**
   - Exports `1,930` REAL Lean `Init` + `BitVec` + `Std.Tactic.BVDecide.BVLogicalExpr` +
     `BVProg.parseWords` + `BvSolveInKernelBridge.unpackWordsLE` + `NatBytes.decodeBytes` +
     `Qbe3Wp.zeroByteArray` + `UInt64.ofNat` declarations (`0` custom postulates, strictly
     `<= std3`) plus a `14`-pin real-`Init` `LKMV` table.
   - Checks the base environment ONCE into a live `LkEnv *` inside the compiled `8 MiB` x86-64
     `KernelV4Deep` binary, then incrementally stream-checks `18` real UNSAT BitVec theorems
     (`4..64`-bit adders RCA/CLA/CSel/CSkip/Kogge-Stone/Brent-Kung/CSA and 32/64-bit identities),
     a `12`-theorem `InKernelSweepTest`-style single-file bundle (`rc = 0, hits = 12`), `3` SAT /
     buggy-adder rejections (`rc = 10`, `hits = 1`), adversarial non-`std3` postulate rejection
     (`rc = 13, hits = 0`), and standalone one-shot `lk_sf_v4d_run_arena_decoded` (`rc = 0,
     hits = 2`) — ALL hard-asserting `leaked = 0`!
3. **Suite 2 — Wall-Clock Benchmark Comparison (x86-64 `KernelV4Deep` vs Lean 4 Built-In Kernel):**
   - Registers real `BvSolveInKernelTrig4.unsat_of_evalNativeBinRc4_eq_20_packed` theorems in
     Lean 4's built-in kernel (`Lean.addDecl`), audits `<= std3` (`collectAxioms`), and prints
     exact side-by-side wall-clock timings vs incremental x86-64 `KernelV4Deep` (including live
     compiled x86-64 Kissat solving).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV4DeepLiveRepoKissatTest

open Lean
open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Native.NatBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Native.BvSolveInKernelBridge
open LeanQbe.T.Examples.Native.BvSolveInKernelTrig4
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
open LeanQbeTest.T.Lk4fSfV4DeepX64Emit
open LeanQbeTest.T.Lk4fSfV4DeepX64Img

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV4DeepLiveRepoKissatTest"

meta section

/-! ## 1. Fast `IO.Ref` `LKSF v2` & Real-`Init` `LKMV` Binary Encoders -/

private def lkSfV2Magic : Nat := 0x32534B4C
private def lkMvMagic : Nat := 0x564D4B4C
private def lkSfNoIdx : Nat := 0xFFFFFFFF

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

private def u64ToBytesLE (v : Nat) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((v >>> (8 * i)) &&& 0xFF)

private def liveFuelBytes : List UInt8 := u64ToBytesLE 10000000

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

private def encodeHints : ReducibilityHints → Nat × Nat
  | .opaque => (0, 0) | .abbrev => (1, 0) | .regular h => (2, h.toNat)

private def encodeSafety : DefinitionSafety → Nat
  | .unsafe => 0 | .safe => 1 | .partial => 2

private def encodeLks2IndFlags (iv : InductiveVal) : Nat :=
  (if iv.isImpredicative then 1 else 0) ||| (if iv.isK then 2 else 0) |||
  (if iv.hasProjections then 4 else 0) ||| (if iv.hasEta then 8 else 0) |||
  (if iv.hasLargeElim then 16 else 0)

private def encodeLkmvIndFlags (iv : InductiveVal) : Nat :=
  (if iv.isRec then 1 else 0) ||| (if iv.isUnsafe then 2 else 0) |||
  (if iv.isImpredicative then 4 else 0) ||| (if iv.isK then 8 else 0) |||
  (if iv.hasProjections then 16 else 0) ||| (if iv.hasEta then 32 else 0) |||
  (if iv.hasLargeElim then 64 else 0)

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

private def findEnvDual (privEnv curEnv : Environment) (nm : Name) : Option ConstantInfo :=
  match privEnv.find? nm with
  | some ci => some ci
  | none => curEnv.find? nm

private partial def canonicalUnitKey (privEnv curEnv : Environment) (nm : Name) :
    IO (Name × DeclUnit) := do
  let some ci := findEnvDual privEnv curEnv nm | throw (IO.userError s!"Missing constant: {nm}")
  match ci with
  | .defnInfo v =>
    if v.all.length > 1 && v.safety != .safe then
      let vs ← v.all.mapM fun n => do
        match findEnvDual privEnv curEnv n with
        | some (.defnInfo dv) => pure dv | _ => throw (IO.userError s!"Missing {n}")
      return (v.all.head!, .mutualDefU vs)
    else return (v.name, .defnU v)
  | .thmInfo v => return (v.name, .thmU v)
  | .opaqueInfo v => return (v.name, .opaqueU v)
  | .quotInfo _ => return (`Quot, .quotU)
  | .ctorInfo cv => canonicalUnitKey privEnv curEnv cv.induct
  | .recInfo rv =>
    let some rep := rv.all.head? | throw (IO.userError s!"Empty rec.all: {nm}")
    canonicalUnitKey privEnv curEnv rep
  | .inductInfo iv =>
    let ts ← iv.all.mapM fun indNm => do
      let some (.inductInfo iv') := findEnvDual privEnv curEnv indNm
        | throw (IO.userError s!"Missing ind {indNm}")
      let cs ← iv'.ctors.mapM fun cNm => do
        let some (.ctorInfo cv) := findEnvDual privEnv curEnv cNm
          | throw (IO.userError s!"Missing ctor {cNm}")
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

private partial def walkClosureIO (privEnv curEnv : Environment) (cacheRef : DepsCacheRef)
    (colorRef : IO.Ref (Std.HashMap Name UInt8)) (orderRef : IO.Ref (Array DeclUnit))
    (nm : Name) : IO Unit := do
  if (← colorRef.modifyGet fun m => (m.contains nm, m)) then return ()
  let (key, unit, deps) ←
    match (← cacheRef.modifyGet fun m => (m[nm]?, m)) with
    | some entry => pure entry
    | none =>
      let (k, u) ← canonicalUnitKey privEnv curEnv nm
      let ds ← match (← cacheRef.modifyGet fun m => (m[k]?, m)) with
        | some (_, _, ds0) => pure ds0
        | none => pure (unitDeps u)
      let entry := (k, u, ds)
      cacheRef.modify fun m => (m.insert nm entry).insert k entry
      pure entry
  if (← colorRef.modifyGet fun m => (m.contains key, m)) then return ()
  colorRef.modify (·.insert key 1)
  for dep in deps do walkClosureIO privEnv curEnv cacheRef colorRef orderRef dep
  colorRef.modify (·.insert key 2)
  orderRef.modify (·.push unit)

private def collectClosureIO (privEnv curEnv : Environment) (cacheRef : DepsCacheRef)
    (targets : List Name) : IO (Array DeclUnit) := do
  let colorRef ← IO.mkRef {}
  let orderRef ← IO.mkRef #[]
  for t in targets do walkClosureIO privEnv curEnv cacheRef colorRef orderRef t
  orderRef.get

private def collectClosureDeltaBoundedIO (privEnv curEnv : Environment) (cacheRef : DepsCacheRef)
    (stopAt : List Name) (baseTargets extraTargets : List Name) :
    IO (Array DeclUnit × Array DeclUnit) := do
  let colorRef ← IO.mkRef (stopAt.foldl (fun m nm => m.insert nm 2) {})
  let baseRef ← IO.mkRef #[]
  for t in baseTargets do walkClosureIO privEnv curEnv cacheRef colorRef baseRef t
  let deltaRef ← IO.mkRef #[]
  for t in extraTargets do walkClosureIO privEnv curEnv cacheRef colorRef deltaRef t
  return (← baseRef.get, ← deltaRef.get)

private def encodeCVal (st : LksfEncRefs) (name : Name) (lparams : List Name) (type : Expr)
    (stripMData : Bool) : IO ByteArray := do
  let ni ← internName st name; let lpis ← lparams.mapM (internName st)
  let ti ← internExpr st stripMData type
  return pushU32LE (pushIdxList (pushU32LE ByteArray.empty ni) lpis) ti

private def encodeDeclUnit (st : LksfEncRefs) (stripMData : Bool) (u : DeclUnit) :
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
      bs := pushU8 bs (encodeLks2IndFlags iv)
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

private def writeUnitsToLks2 (path : System.FilePath) (units : Array DeclUnit)
    (stripMData : Bool := true) : IO EncMeta := do
  let st ← mkLksfEncRefs
  let declBufRef ← IO.mkRef (ByteArray.emptyWithCapacity 65536)
  for u in units do
    let db ← encodeDeclUnit st stripMData u
    declBufRef.modify (· ++ db)
  let nb ← st.nameBuf.swap ByteArray.empty
  let lb ← st.levelBuf.swap ByteArray.empty
  let eb ← st.exprBuf.swap ByteArray.empty
  let dbs ← declBufRef.swap ByteArray.empty
  let nn ← st.numNames.get; let nl ← st.numLevels.get; let ne ← st.numExprs.get
  let mut hdr := ByteArray.emptyWithCapacity 20
  hdr := pushU32LE hdr lkSfV2Magic
  hdr := pushU32LE hdr nn
  hdr := pushU32LE hdr nl
  hdr := pushU32LE hdr ne
  hdr := pushU32LE hdr units.size
  let h ← IO.FS.Handle.mk path .write
  h.write hdr; h.write nb; h.write lb; h.write eb; h.write dbs; h.flush
  return { numNames := nn, numLevels := nl, numExprs := ne
         , totalBytes := 20 + nb.size + lb.size + eb.size + dbs.size }

private def encodePinFromConstInfo (st : LksfEncRefs) (ci : ConstantInfo) : IO ByteArray := do
  match ci with
  | .thmInfo v =>
    let cv ← encodeCVal st v.name v.levelParams v.type true
    let vi ← internExpr st true v.value
    return pushU32LE ((pushU8 ByteArray.empty 0) ++ cv) vi
  | .defnInfo v =>
    let cv ← encodeCVal st v.name v.levelParams v.type true
    let vi ← internExpr st true v.value
    let (hk, hh) := encodeHints v.hints
    return pushU8 (pushU32LE (pushU8 (pushU32LE ((pushU8 ByteArray.empty 1) ++ cv) vi) hk) hh)
      (encodeSafety v.safety)
  | .inductInfo iv =>
    let cv ← encodeCVal st iv.name iv.levelParams iv.type true
    let allIdxs ← iv.all.mapM (internName st)
    let ctorIdxs ← iv.ctors.mapM (internName st)
    let bs := pushU64LE (pushU64LE ((pushU8 ByteArray.empty 2) ++ cv) iv.numParams) iv.numIndices
    let bs := pushIdxList (pushIdxList bs allIdxs) ctorIdxs
    return pushU8 (pushU64LE bs iv.numNested) (encodeLkmvIndFlags iv)
  | .ctorInfo cv =>
    let cval ← encodeCVal st cv.name cv.levelParams cv.type true
    let indIdx ← internName st cv.induct
    let bs := pushU32LE ((pushU8 ByteArray.empty 3) ++ cval) indIdx
    let bs := pushU64LE (pushU64LE (pushU64LE bs cv.cidx) cv.numParams) cv.numFields
    return pushU8 bs (if cv.isUnsafe then 1 else 0)
  | .quotInfo qv =>
    let cval ← encodeCVal st qv.name qv.levelParams qv.type true
    let qk : Nat := match qv.kind with | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3
    return pushU8 ((pushU8 ByteArray.empty 5) ++ cval) qk
  | other =>
    if other.isUnsafe then
      throw (IO.userError s!"Unsupported non-safe LKMV pin for {other.name}")
    let cv ← encodeCVal st other.name other.levelParams other.type true
    let vi ← internExpr st true (Expr.sort .zero)
    return pushU32LE ((pushU8 ByteArray.empty 0) ++ cv) vi

private def buildRealInitLkmvBlob (sizedToBaHead zeroBaHead u64OfNatHead singHead : Expr)
    (pinCIs : List ConstantInfo) : IO ByteArray := do
  let st ← mkLksfEncRefs
  let roIdx ← internExpr st true sizedToBaHead
  let pmIdx ← internExpr st true zeroBaHead
  let cwIdx ← internExpr st true u64OfNatHead
  let csIdx ← internExpr st true singHead
  let mut specBuf := ByteArray.empty
  specBuf := pushU32LE specBuf lkSfNoIdx
  specBuf := pushU32LE specBuf lkSfNoIdx
  specBuf := pushU32LE specBuf roIdx
  specBuf := pushU32LE specBuf pmIdx
  specBuf := pushU32LE specBuf cwIdx
  specBuf := pushU32LE specBuf csIdx
  for ci in pinCIs do
    let pb ← encodePinFromConstInfo st ci
    specBuf := specBuf ++ pb
  let nb ← st.nameBuf.swap ByteArray.empty
  let lb ← st.levelBuf.swap ByteArray.empty
  let eb ← st.exprBuf.swap ByteArray.empty
  let nn ← st.numNames.get; let nl ← st.numLevels.get; let ne ← st.numExprs.get
  let totalLen := 32 + nb.size + lb.size + eb.size + specBuf.size
  let mut hdr := ByteArray.emptyWithCapacity 32
  hdr := pushU64LE hdr totalLen
  hdr := pushU32LE hdr lkMvMagic
  hdr := pushU32LE hdr nn
  hdr := pushU32LE hdr nl
  hdr := pushU32LE hdr ne
  hdr := pushU32LE hdr pinCIs.length
  hdr := pushU32LE hdr 0
  return hdr ++ nb ++ lb ++ eb ++ specBuf

/-! ## 2. Real Hardware Adders (`4..64`-bit) & `InKernelSweepTest`-Style BitVec Cases -/

private def w0 : BVExpr 1 := .const 0#1
private def w1 : BVExpr 1 := .const 1#1
private def wNot (x : BVExpr 1) : BVExpr 1 := .un .not x
private def wAnd (x y : BVExpr 1) : BVExpr 1 := .bin x .and y
private def wOr (x y : BVExpr 1) : BVExpr 1 := .bin x .or y
private def wXor (x y : BVExpr 1) : BVExpr 1 := .bin x .xor y
private def wMux (sel t f : BVExpr 1) : BVExpr 1 := wOr (wAnd sel t) (wAnd (wNot sel) f)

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
  let blk := max 1 blk; let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w
  let nBlocks := (w + blk - 1) / blk
  for blkIdx in [:nBlocks] do
    let off := blkIdx * blk; let len := min blk (w - off)
    let mut ps := Array.emptyWithCapacity len; let mut gs := Array.emptyWithCapacity len
    for j in [:len] do
      let xi := xs.getD (off + j) w0; let yi := ys.getD (off + j) w0
      ps := ps.push (wXor xi yi); gs := gs.push (wAnd xi yi)
    let mut cs := #[c]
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

private def bvClaAddBug {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w := Id.run do
  let blk := max 1 blk; let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w
  let nBlocks := (w + blk - 1) / blk
  for blkIdx in [:nBlocks] do
    let off := blkIdx * blk; let len := min blk (w - off)
    let mut ps := Array.emptyWithCapacity len; let mut gs := Array.emptyWithCapacity len
    for j in [:len] do
      let xi := xs.getD (off + j) w0; let yi := ys.getD (off + j) w0
      ps := ps.push (wXor xi yi); gs := gs.push (wAnd xi yi)
    let mut cs := #[c]
    for j in [:len] do
      let mut term := c
      for k in [:j + 1] do term := wAnd (ps.getD (j - k) w0) term
      let mut curG := gs.getD j w0
      for m in [:j] do
        let mut acc := gs.getD m w0
        for k in [m + 1 : j + 1] do acc := wAnd (ps.getD k w0) acc
        curG := wOr curG acc
      let isBug := (blkIdx + 1 == nBlocks) && (j == 0) && len >= 2
      cs := cs.push (if isBug then curG else wOr curG term)
    for j in [:len] do out := out.push (wXor (ps.getD j w0) (cs.getD j w0))
    c := cs.getD len w0
  return joinBitsAux out 0 w

private def bvCselAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w := Id.run do
  let blk := max 1 blk; let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w; let mut off := 0
  while off < w do
    let len := min blk (w - off)
    let mut c0 := w0; let mut c1 := w1
    let mut s0 := Array.emptyWithCapacity len; let mut s1 := Array.emptyWithCapacity len
    for j in [:len] do
      let xi := xs.getD (off + j) w0; let yi := ys.getD (off + j) w0
      let (a0, nc0) := fullAdder xi yi c0; let (a1, nc1) := fullAdder xi yi c1
      s0 := s0.push a0; c0 := nc0; s1 := s1.push a1; c1 := nc1
    for j in [:len] do out := out.push (wMux c (s1.getD j w0) (s0.getD j w0))
    c := wMux c c1 c0; off := off + len
  return joinBitsAux out 0 w

private def bvCskipAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w := Id.run do
  let blk := max 1 blk; let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w; let mut off := 0
  while off < w do
    let len := min blk (w - off)
    let mut curC := c; let mut pAll := w1
    for j in [:len] do
      let xi := xs.getD (off + j) w0; let yi := ys.getD (off + j) w0
      let (s, nc) := fullAdder xi yi curC
      out := out.push s; curC := nc; pAll := wAnd pAll (wXor xi yi)
    c := wMux pAll c curC; off := off + len
  return joinBitsAux out 0 w

private def gpOp (hi lo : BVExpr 1 × BVExpr 1) : BVExpr 1 × BVExpr 1 :=
  (wOr hi.1 (wAnd hi.2 lo.1), wAnd hi.2 lo.2)

private def bvKoggeStoneAdd {w : Nat} (a b : BVExpr w) : BVExpr w := Id.run do
  let xs := extractBits a; let ys := extractBits b
  let mut p0 := Array.emptyWithCapacity w; let mut gp := Array.emptyWithCapacity w
  for i in [:w] do
    let pi := wXor (xs.getD i w0) (ys.getD i w0)
    let gi := wAnd (xs.getD i w0) (ys.getD i w0)
    p0 := p0.push pi; gp := gp.push (gi, pi)
  let mut dist := 1
  while dist < w do
    let mut nxt := gp
    for i in [dist : w] do
      nxt := nxt.set! i (gpOp (gp.getD i (w0, w1)) (gp.getD (i - dist) (w0, w1)))
    gp := nxt; dist := dist * 2
  let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let cin := if i == 0 then w0 else (gp.getD (i - 1) (w0, w1)).1
    out := out.push (wXor (p0.getD i w0) cin)
  return joinBitsAux out 0 w

private def bvBrentKungAdd {w : Nat} (a b : BVExpr w) : BVExpr w := Id.run do
  let xs := extractBits a; let ys := extractBits b
  let mut p0 := Array.emptyWithCapacity w; let mut gp := Array.emptyWithCapacity w
  for i in [:w] do
    let pi := wXor (xs.getD i w0) (ys.getD i w0)
    let gi := wAnd (xs.getD i w0) (ys.getD i w0)
    p0 := p0.push pi; gp := gp.push (gi, pi)
  let mut step := 2
  while step <= w do
    let half := step / 2
    let mut idx := step - 1
    while idx < w do
      gp := gp.set! idx (gpOp (gp.getD idx (w0, w1)) (gp.getD (idx - half) (w0, w1)))
      idx := idx + step
    step := step * 2
  let mut dstep := step / 4
  while dstep >= 1 do
    let mut idx := 2 * dstep + dstep - 1
    while idx < w do
      gp := gp.set! idx (gpOp (gp.getD idx (w0, w1)) (gp.getD (idx - dstep) (w0, w1)))
      idx := idx + 2 * dstep
    dstep := dstep / 2
  let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let cin := if i == 0 then w0 else (gp.getD (i - 1) (w0, w1)).1
    out := out.push (wXor (p0.getD i w0) cin)
  return joinBitsAux out 0 w

private def bvCsaRcaAdd3 {w : Nat} (a b c : BVExpr w) : BVExpr w := Id.run do
  let xs := extractBits a; let ys := extractBits b; let zs := extractBits c
  let mut ss := Array.emptyWithCapacity w; let mut cs := #[w0]
  for i in [:w] do
    let (s, co) := fullAdder (xs.getD i w0) (ys.getD i w0) (zs.getD i w0)
    ss := ss.push s
    if i + 1 < w then cs := cs.push co
  return bvRcaAdd (joinBitsAux ss 0 w) (joinBitsAux cs 0 w)

private def bvNotEq {w : Nat} (lhs rhs : BVExpr w) : BVLogicalExpr :=
  .not (.literal (.bin lhs .eq rhs))

private def bvSub {w : Nat} (a b : BVExpr w) : BVExpr w :=
  .bin a .add (.bin (.un .not b) .add (.const (BitVec.ofNat w 1)))

private structure LiveBvCase where
  name : String
  bits : Nat
  expectUnsat : Bool
  workCap : Nat := 262144
  expr : BVLogicalExpr

private def liveRepoBvCases : List LiveBvCase :=
  let x4 : BVExpr 4 := .var 0; let y4 : BVExpr 4 := .var 1
  let x8 : BVExpr 8 := .var 0; let y8 : BVExpr 8 := .var 1; let z8 : BVExpr 8 := .var 2
  let x16 : BVExpr 16 := .var 0; let y16 : BVExpr 16 := .var 1
  let x32 : BVExpr 32 := .var 0; let y32 : BVExpr 32 := .var 1; let z32 : BVExpr 32 := .var 2
  let x64 : BVExpr 64 := .var 0; let y64 : BVExpr 64 := .var 1
  [ { name := "bv_add_comm_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (.bin x8 .add y8) (.bin y8 .add x8) }
  , { name := "rca_eq_add_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvRcaAdd x8 y8) (.bin x8 .add y8) }
  , { name := "cla_eq_add_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvClaAdd x8 y8 4) (.bin x8 .add y8) }
  , { name := "csel_eq_add_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvCselAdd x8 y8 4) (.bin x8 .add y8) }
  , { name := "cskip_eq_add_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvCskipAdd x8 y8 4) (.bin x8 .add y8) }
  , { name := "kogge_stone_eq_add_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvKoggeStoneAdd x8 y8) (.bin x8 .add y8) }
  , { name := "brent_kung_eq_add_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvBrentKungAdd x8 y8) (.bin x8 .add y8) }
  , { name := "csa_rca_eq_add3_8", bits := 8, expectUnsat := true
    , expr := bvNotEq (bvCsaRcaAdd3 x8 y8 z8) (.bin (.bin x8 .add y8) .add z8) }
  , { name := "rca_eq_add_16", bits := 16, expectUnsat := true
    , expr := bvNotEq (bvRcaAdd x16 y16) (.bin x16 .add y16) }
  , { name := "kogge_stone_eq_add_16", bits := 16, expectUnsat := true
    , expr := bvNotEq (bvKoggeStoneAdd x16 y16) (.bin x16 .add y16) }
  , { name := "brent_kung_eq_add_16", bits := 16, expectUnsat := true
    , expr := bvNotEq (bvBrentKungAdd x16 y16) (.bin x16 .add y16) }
  , { name := "unit_a1_xor_and_or_32", bits := 32, expectUnsat := true
    , expr := bvNotEq
        (.bin (.bin (.bin x32 .and y32) .or (.bin x32 .and (.un .not y32))) .xor z32)
        (.bin x32 .xor z32) }
  , { name := "unit_a2_add_xor_carry_16", bits := 16, expectUnsat := true
    , expr := bvNotEq
        (.bin (.bin x16 .xor y16) .add (.shiftLeft (.bin x16 .and y16) (.const 1#16)))
        (.bin x16 .add y16) }
  , { name := "unit_a3_or_sub_and_16", bits := 16, expectUnsat := true
    , expr := bvNotEq (bvSub (.bin x16 .or y16) (.bin x16 .and y16)) (.bin x16 .xor y16) }
  , { name := "add_comm_64", bits := 64, expectUnsat := true
    , expr := bvNotEq (.bin x64 .add y64) (.bin y64 .add x64) }
  , { name := "and_absorb_64", bits := 64, expectUnsat := true
    , expr := bvNotEq (.bin (.bin x64 .and y64) .or x64) x64 }
  , { name := "demorgan_64", bits := 64, expectUnsat := true
    , expr := bvNotEq (.un .not (.bin x64 .or y64)) (.bin (.un .not x64) .and (.un .not y64)) }
  , { name := "shift_mask_64", bits := 64, expectUnsat := true
    , expr := bvNotEq (.shiftRight (.shiftLeft x64 (.const 4#64)) (.const 4#64))
        (.bin x64 .and (.const 0x0fffffffffffffff#64)) }
  , { name := "unit_d6_lt_xor_4", bits := 4, expectUnsat := true
    , expr :=
        let h0 := BVLogicalExpr.literal (@BVPred.bin 4 x4 .ult (.const 2#4))
        let h1 := BVLogicalExpr.literal (@BVPred.bin 4 y4 .ult (.const 2#4))
        let hne := BVLogicalExpr.not (.literal (@BVPred.bin 4 x4 .eq y4))
        .gate .and (.gate .and h0 h1) (.gate .and hne (bvNotEq (.bin x4 .xor y4) (.const 1#4))) }
  , { name := "sat_rca_bug_8", bits := 8, expectUnsat := false
    , expr := bvNotEq (bvRcaAddBug x8 y8 3) (.bin x8 .add y8) }
  , { name := "sat_cla_bug_8", bits := 8, expectUnsat := false
    , expr := bvNotEq (bvClaAddBug x8 y8 4) (.bin x8 .add y8) }
  , { name := "sat_add_neq_xor_8", bits := 8, expectUnsat := false
    , expr := bvNotEq (.bin x8 .add y8) (.bin x8 .xor y8) } ]

/-! ## 3. Real-`Init` `opaque`-Free `M4BvSolveWp` + 4-Arg Kissat Trigger Builder -/

private def m4DecBaName : Name := `M4DecodeByteArrayClean
private def m4WpName : Name := `M4BvSolveWp
private def m4WpCtorName : Name := `M4BvSolveWp.of_packed_len
private def m4TrigName : Name := `LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf
private def m4CheckName : Name := `M4BvSolveCheckPacked

private def mkRealInitBridgeDecls : Array DeclUnit × List ConstantInfo :=
  let natE := Expr.const ``Nat []
  let boolE := Expr.const ``Bool []
  let u8E := Expr.const ``UInt8 []
  let baE := Expr.const ``ByteArray []
  let u64E := Expr.const ``UInt64 []
  let prop0 := Expr.sort .zero
  let decBaTy : Expr := Expr.forallE `n natE baE .default
  let decBaVal : Expr :=
    Expr.lam `n natE
      (Expr.app (Expr.const ``ByteArray.mk [])
        (mkApp2 (Expr.const ``List.toArray [.zero]) u8E
          (Expr.app (Expr.const ``LeanQbe.T.Native.decodeBytes []) (.bvar 0))))
      .default
  let decBaDv : DefinitionVal :=
    { name := m4DecBaName, levelParams := [], type := decBaTy, value := decBaVal
    , hints := .regular 1, safety := .safe, all := [] }
  let decBaDecl : DeclUnit := .defnU decBaDv
  let eqNat (a b : Expr) := mkApp3 (Expr.const ``Eq [Level.succ .zero]) natE a b
  let eqBool (a b : Expr) := mkApp3 (Expr.const ``Eq [Level.succ .zero]) boolE a b
  let eqU64 (a b : Expr) := mkApp3 (Expr.const ``Eq [Level.succ .zero]) u64E a b
  let decBA (x : Expr) := Expr.app (Expr.const m4DecBaName []) x
  let zeroBA (x : Expr) := Expr.app (Expr.const ``LeanQbe.T.Native.zeroByteArray []) x
  let mul8 (x : Expr) := mkApp2 (Expr.const ``Nat.mul []) (Expr.lit (.natVal 8)) x
  let mul32 (x : Expr) := mkApp2 (Expr.const ``Nat.mul []) (Expr.lit (.natVal 32)) x
  let shr (a b : Expr) := mkApp2 (Expr.const ``Nat.shiftRight []) a b
  let shl (a b : Expr) := mkApp2 (Expr.const ``Nat.shiftLeft []) a b
  let addN (a b : Expr) := mkApp2 (Expr.const ``Nat.add []) a b
  let bleN (a b : Expr) := mkApp2 (Expr.const ``Nat.ble []) a b
  let wpTy : Expr :=
    Expr.forallE `b0 baE (Expr.forallE `b1 baE (Expr.forallE `b2 baE prop0 .default) .default)
      .default
  let wpRet :=
    mkApp3 (Expr.const m4WpName []) (decBA (.bvar 5)) (decBA (.bvar 4)) (zeroBA (.bvar 3))
  let hfitTy :=
    eqBool
      (bleN (addN (addN (.bvar 6) (.bvar 5)) (.bvar 2))
        (Expr.const ``LeanQbe.T.Native.qbe3MaxBytes []))
      (Expr.const ``Bool.true [])
  let hv1Ty := eqNat (shr (.bvar 2) (mul8 (.bvar 4))) (Expr.lit (.natVal 1))
  let hv0Ty := eqNat (shr (.bvar 2) (mul8 (.bvar 4))) (Expr.lit (.natVal 1))
  let wpCtorTy : Expr :=
    Expr.forallE `progBytes natE
      (Expr.forallE `cfgBytes natE
        (Expr.forallE `n natE
          (Expr.forallE `cfgNat natE
            (Expr.forallE `workCap natE
              (Expr.forallE `hv0 hv0Ty
                (Expr.forallE `hv1 hv1Ty
                  (Expr.forallE `hfit hfitTy wpRet .default) .default) .default)
              .default) .default) .default) .default) .default
  let wpIv : InductiveVal :=
    { name := m4WpName, levelParams := [], type := wpTy, numParams := 0, numIndices := 3
    , all := [m4WpName], ctors := [m4WpCtorName], numNested := 0, isRec := false
    , isUnsafe := false, isImpredicative := true, isK := false
    , hasProjections := false, hasEta := false, hasLargeElim := false }
  let wpCv : ConstructorVal :=
    { name := m4WpCtorName, levelParams := [], type := wpCtorTy, induct := m4WpName, cidx := 0
    , numParams := 0, numFields := 8, isUnsafe := false }
  let wpDecl : DeclUnit := .inductU [] 0 false [(wpIv, [wpCv])]

  let wpArgTy :=
    mkApp3 (Expr.const m4WpName []) (decBA (.bvar 2)) (decBA (.bvar 1)) (zeroBA (.bvar 0))
  let trigTy : Expr :=
    Expr.forallE `b0Nat natE
      (Expr.forallE `b1Nat natE
        (Expr.forallE `workCap natE
          (Expr.forallE `hwp wpArgTy u64E .default) .default) .default) .default
  let u64Zero := Expr.app (Expr.const ``UInt64.ofNat []) (Expr.lit (.natVal 0))
  let trigVal : Expr :=
    Expr.lam `b0Nat natE
      (Expr.lam `b1Nat natE
        (Expr.lam `workCap natE
          (Expr.lam `hwp wpArgTy u64Zero .default) .default) .default) .default
  let trigDv : DefinitionVal :=
    { name := m4TrigName, levelParams := [], type := trigTy, value := trigVal
    , hints := .regular 2, safety := .safe, all := [] }
  let trigDecl : DeclUnit := .defnU trigDv

  let bvLogE := Expr.const ``BVLogicalExpr []
  let optBvLog := Expr.app (Expr.const ``Option [.zero]) bvLogE
  let eqOpt (a b : Expr) := mkApp3 (Expr.const ``Eq [Level.succ .zero]) optBvLog a b
  let u64Twenty := Expr.app (Expr.const ``UInt64.ofNat []) (Expr.lit (.natVal 20))
  let cWpTy :=
    mkApp3 (Expr.const m4WpName []) (decBA (.bvar 3)) (decBA (.bvar 2)) (zeroBA (.bvar 1))
  let cHrcTy :=
    eqU64 (mkApp4 (Expr.const m4TrigName []) (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 0)) u64Twenty
  let cParseTy :=
    eqOpt
      (Expr.app (Expr.const ``BVProg.parseWords [])
        (mkApp2 (Expr.const ``unpackWordsLE []) (.bvar 7) (.bvar 6)))
      (mkApp2 (Expr.const ``Option.some [.zero]) bvLogE (.bvar 2))
  let cBoundTy := eqNat (shr (.bvar 7) (mul32 (.bvar 8))) (Expr.lit (.natVal 0))
  let cHnTy :=
    eqNat (addN (.bvar 8) (shl (Expr.lit (.natVal 1)) (mul32 (.bvar 9)))) (.bvar 7)
  let chkTy : Expr :=
    Expr.forallE `wordCount natE
      (Expr.forallE `packed natE
        (Expr.forallE `n natE
          (Expr.forallE `cfgNat natE
            (Expr.forallE `workCap natE
              (Expr.forallE `e bvLogE
                (Expr.forallE `hwp cWpTy
                  (Expr.forallE `hrc cHrcTy
                    (Expr.forallE `hparse cParseTy
                      (Expr.forallE `hbound cBoundTy
                        (Expr.forallE `hn cHnTy (Expr.const ``True []) .default)
                        .default) .default) .default) .default) .default)
              .default) .default) .default) .default) .default
  let chkVal : Expr :=
    Expr.lam `wordCount natE
      (Expr.lam `packed natE
        (Expr.lam `n natE
          (Expr.lam `cfgNat natE
            (Expr.lam `workCap natE
              (Expr.lam `e bvLogE
                (Expr.lam `hwp cWpTy
                  (Expr.lam `hrc cHrcTy
                    (Expr.lam `hparse cParseTy
                      (Expr.lam `hbound cBoundTy
                        (Expr.lam `hn cHnTy (Expr.const ``True.intro []) .default)
                        .default) .default) .default) .default) .default)
              .default) .default) .default) .default) .default
  let chkTv : TheoremVal :=
    { name := m4CheckName, levelParams := [], type := chkTy, value := chkVal, all := [] }
  let chkDecl : DeclUnit := .thmU chkTv
  (#[decBaDecl, wpDecl, trigDecl, chkDecl],
    [.defnInfo decBaDv, .inductInfo wpIv, .ctorInfo wpCv, .defnInfo trigDv])

private def mkLiveBvCaseDecls (prefixTag : String) (c : LiveBvCase) :
    Except String (Array DeclUnit × Nat) := do
  let some ws := BVProg.encode c.expr | throw s!"BVProg.encode failed: {c.name}"
  let wc := ws.length
  let progBytes := 4 * wc
  let cfgBs := liveFuelBytes
  let cfgBytes := cfgBs.length
  let pk := packWordsLE ws
  let n := pk + Nat.shiftLeft 1 (32 * wc)
  let cfgNat := encodeBytes cfgBs
  let exprE := toExpr c.expr
  let natE := Expr.const ``Nat []
  let boolE := Expr.const ``Bool []
  let u64E := Expr.const ``UInt64 []
  let bvLogE := Expr.const ``BVLogicalExpr []
  let optBvLog := Expr.app (Expr.const ``Option [.zero]) bvLogE
  let reflNat (k : Nat) :=
    mkApp2 (Expr.const ``Eq.refl [Level.succ .zero]) natE (Expr.lit (.natVal k))
  let reflTrue :=
    mkApp2 (Expr.const ``Eq.refl [Level.succ .zero]) boolE (Expr.const ``Bool.true [])
  let u64Twenty := Expr.app (Expr.const ``UInt64.ofNat []) (Expr.lit (.natVal 20))
  let reflU64Twenty := mkApp2 (Expr.const ``Eq.refl [Level.succ .zero]) u64E u64Twenty
  let someExpr := mkApp2 (Expr.const ``Option.some [.zero]) bvLogE exprE
  let reflSomeExpr := mkApp2 (Expr.const ``Eq.refl [Level.succ .zero]) optBvLog someExpr
  let hwpApp := mkAppN (Expr.const m4WpCtorName [])
    #[ Expr.lit (.natVal progBytes), Expr.lit (.natVal cfgBytes)
     , Expr.lit (.natVal n), Expr.lit (.natVal cfgNat), Expr.lit (.natVal c.workCap)
     , reflNat 1, reflNat 1, reflTrue ]
  let decBA (x : Expr) := Expr.app (Expr.const m4DecBaName []) x
  let zeroBA (x : Expr) := Expr.app (Expr.const ``LeanQbe.T.Native.zeroByteArray []) x
  let hwpTy :=
    mkApp3 (Expr.const m4WpName [])
      (decBA (Expr.lit (.natVal n)))
      (decBA (Expr.lit (.natVal cfgNat)))
      (zeroBA (Expr.lit (.natVal c.workCap)))
  let hwpNm := Name.mkSimple s!"{prefixTag}_{c.name}_hwp"
  let thmNm := Name.mkSimple s!"{prefixTag}_{c.name}"
  let hwpTv : TheoremVal :=
    { name := hwpNm, levelParams := [], type := hwpTy, value := hwpApp, all := [] }
  let val := mkAppN (Expr.const m4CheckName [])
    #[ Expr.lit (.natVal wc), Expr.lit (.natVal pk), Expr.lit (.natVal n)
     , Expr.lit (.natVal cfgNat), Expr.lit (.natVal c.workCap), exprE
     , Expr.const hwpNm [], reflU64Twenty, reflSomeExpr, reflNat 0, reflNat n ]
  let tv : TheoremVal :=
    { name := thmNm, levelParams := [], type := Expr.const ``True [], value := val, all := [] }
  return (#[.thmU hwpTv, .thmU tv], wc)

/-! ## 4. x86-64 `W^X` Machine-Code Incremental + Standalone Live Kissat Runner -/

private def mkX64LiveRunnerC : String :=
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
    , "typedef void (*fn_rt_init)(uint64_t);"
    , "typedef uint64_t (*fn_rt_add_region)(uint64_t, uint64_t, uint64_t);"
    , "typedef void (*fn_rt_destroy)(uint64_t);"
    , "typedef void (*fn_env_init)(uint64_t, uint32_t);"
    , "typedef void (*fn_env_destroy)(uint64_t, uint64_t);"
    , "typedef uint32_t (*fn_tc_state_init)(uint64_t, uint64_t, uint64_t, uint64_t);"
    , "typedef void (*fn_tc_state_destroy)(uint64_t);"
    , "typedef uint32_t (*fn_dec_file)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);"
    , "typedef void (*fn_free_arr)(uint64_t, uint64_t, uint64_t);"
    , "typedef uint32_t (*fn_dec_mv)(uint64_t, uint64_t, uint64_t);"
    , "typedef void (*fn_free_mv)(uint64_t, uint64_t);"
    , "typedef uint64_t (*fn_alloc_accel)(uint64_t, uint64_t, uint64_t, uint64_t);"
    , "typedef uint32_t (*fn_check_decl)("
    , "    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);"
    , "typedef uint64_t (*fn_run_arena)("
    , "    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);"
    , "typedef void (*fn_mheap_free)(uint64_t, uint64_t);"
    , "static uint64_t ns_now(void) {"
    , "  struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);"
    , "  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;"
    , "}"
    , "static uint8_t *read_all(const char *path, size_t *out_len) {"
    , "  FILE *f = fopen(path, \"rb\");"
    , "  if (!f) { fprintf(stderr, \"open failed: %s\\n\", path); exit(2); }"
    , "  if (fseek(f, 0, SEEK_END) != 0) exit(3);"
    , "  long sz = ftell(f); if (sz < 0) exit(4); rewind(f);"
    , "  uint8_t *buf = (uint8_t *)malloc((size_t)sz + 1); if (!buf) exit(5);"
    , "  if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) exit(6);"
    , "  fclose(f); *out_len = (size_t)sz; return buf;"
    , "}"
    , "typedef struct {"
    , "  uint8_t *base;"
    , "  uint64_t off_rt_init, off_rt_add, off_rt_destroy;"
    , "  uint64_t off_env_init, off_env_destroy;"
    , "  uint64_t off_tc_init, off_tc_destroy;"
    , "  uint64_t off_dec_file, off_free_arr;"
    , "  uint64_t off_dec_mv, off_free_mv;"
    , "  uint64_t off_alloc_accel, off_corevm, off_check_decl;"
    , "  uint64_t off_run_arena, off_mheap_free;"
    , "  const char *manifest_path;"
    , "} RunCtx;"
    , "static void *worker(void *arg) {"
    , "  RunCtx *c = (RunCtx *)arg;"
    , "  fn_rt_init f_rt_init = (fn_rt_init)(void *)(c->base + c->off_rt_init);"
    , "  fn_rt_add_region f_rt_add = (fn_rt_add_region)(void *)(c->base + c->off_rt_add);"
    , "  fn_rt_destroy f_rt_destroy = (fn_rt_destroy)(void *)(c->base + c->off_rt_destroy);"
    , "  fn_env_init f_env_init = (fn_env_init)(void *)(c->base + c->off_env_init);"
    , "  fn_env_destroy f_env_destroy = (fn_env_destroy)(void *)(c->base + c->off_env_destroy);"
    , "  fn_tc_state_init f_tc_init = (fn_tc_state_init)(void *)(c->base + c->off_tc_init);"
    , "  fn_tc_state_destroy f_tc_destroy ="
    , "      (fn_tc_state_destroy)(void *)(c->base + c->off_tc_destroy);"
    , "  fn_dec_file f_dec_file = (fn_dec_file)(void *)(c->base + c->off_dec_file);"
    , "  fn_free_arr f_free_arr = (fn_free_arr)(void *)(c->base + c->off_free_arr);"
    , "  fn_dec_mv f_dec_mv = (fn_dec_mv)(void *)(c->base + c->off_dec_mv);"
    , "  fn_free_mv f_free_mv = (fn_free_mv)(void *)(c->base + c->off_free_mv);"
    , "  fn_alloc_accel f_alloc_accel = (fn_alloc_accel)(void *)(c->base + c->off_alloc_accel);"
    , "  uint64_t corevm_addr = (uint64_t)(uintptr_t)(c->base + c->off_corevm);"
    , "  fn_check_decl f_check_decl = (fn_check_decl)(void *)(c->base + c->off_check_decl);"
    , "  fn_run_arena f_run_arena = (fn_run_arena)(void *)(c->base + c->off_run_arena);"
    , "  fn_mheap_free f_mheap_free = (fn_mheap_free)(void *)(c->base + c->off_mheap_free);"
    , "  const size_t slab_len = 512ULL * 1024ULL * 1024ULL;"
    , "  uint8_t *slab = (uint8_t *)mmap(NULL, slab_len, PROT_READ | PROT_WRITE,"
    , "                                  MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);"
    , "  if (slab == MAP_FAILED) { perror(\"mmap slab\"); exit(20); }"
    , "  FILE *mf = fopen(c->manifest_path, \"r\");"
    , "  if (!mf) { perror(\"open manifest\"); exit(21); }"
    , "  uint64_t sess_rt = 0, sess_env_buf[8], sess_st_buf[32], sess_mv_buf[16];"
    , "  uint64_t sess_blk = 0, sess_hooks = 0, sess_bud = 0;"
    , "  int sess_active = 0;"
    , "  char line[1024];"
    , "  while (fgets(line, sizeof(line), mf)) {"
    , "    char cmd[32], name[128], p1[512], p2[512];"
    , "    uint64_t bud = 0; int exp_rc = 0, exp_hits = 0;"
    , "    if (sscanf(line, \"DECODE_MV %127s %511s\", name, p1) == 2) {"
    , "      size_t mlen = 0; uint8_t *mbuf = read_all(p1, &mlen);"
    , "      memset(slab, 0, 2048); uint64_t rt = (uint64_t)(uintptr_t)slab;"
    , "      f_rt_init(rt);"
    , "      if (f_rt_add(rt, rt + 1600ULL, slab_len - 1600ULL) == 0ULL) exit(22);"
    , "      uint64_t mv_buf[16]; memset(mv_buf, 0, sizeof(mv_buf));"
    , "      uint64_t t0 = ns_now();"
    , "      uint32_t mrc = f_dec_mv(rt, (uint64_t)(uintptr_t)mbuf, (uint64_t)(uintptr_t)mv_buf);"
    , "      uint64_t dt = ns_now() - t0;"
    , "      if (mrc == 0u) f_free_mv(rt, (uint64_t)(uintptr_t)mv_buf);"
    , "      uint64_t leaked = 0; memcpy(&leaked, slab + 1576, 8);"
    , "      f_rt_destroy(rt); free(mbuf);"
    , "      if (mrc != 0u || leaked != 0ULL) {"
    , "        fprintf(stderr, \"DECODE_MV %s FAIL mrc=%u lk=%\" PRIu64 \"\\n\","
    , "                name, mrc, leaked);"
    , "        exit(23);"
    , "      }"
    , "      printf(\"RESULT %s decode_mv %u 0 %\" PRIu64 \" %\" PRIu64 \"\\n\","
    , "             name, mrc, leaked, dt);"
    , "      fflush(stdout);"
    , "    } else if (sscanf(line, \"ONESHOT %127s %\" SCNu64 \" %d %d %511s %511s\","
    , "                      name, &bud, &exp_rc, &exp_hits, p1, p2) == 6) {"
    , "      size_t flen = 0, mlen = 0;"
    , "      uint8_t *fbuf = read_all(p1, &flen); uint8_t *mbuf = read_all(p2, &mlen);"
    , "      memset(slab, 0, 2048); uint64_t rt = (uint64_t)(uintptr_t)slab;"
    , "      f_rt_init(rt);"
    , "      if (f_rt_add(rt, rt + 1600ULL, slab_len - 1600ULL) == 0ULL) exit(24);"
    , "      uint64_t hits = 0, t0 = ns_now();"
    , "      uint64_t rc = f_run_arena(rt, (uint64_t)(uintptr_t)fbuf, (uint64_t)flen,"
    , "                                (uint64_t)(uintptr_t)mbuf, (uint64_t)(uintptr_t)&hits, bud);"
    , "      uint64_t dt = ns_now() - t0;"
    , "      uint64_t leaked = 0; memcpy(&leaked, slab + 1576, 8);"
    , "      f_rt_destroy(rt); free(fbuf); free(mbuf);"
    , "      if (leaked != 0ULL || (exp_rc >= 0 && rc != (uint64_t)exp_rc) ||"
    , "          (exp_rc < 0 && rc == 0ULL) || (exp_hits >= 0 && hits != (uint64_t)exp_hits)) {"
    , "        fprintf(stderr, \"ONESHOT %s FAIL rc=%\" PRIu64 \" h=%\" PRIu64"
    , "                \" lk=%\" PRIu64 \"\\n\", name, rc, hits, leaked); exit(25);"
    , "      }"
    , "      printf(\"RESULT %s oneshot %\" PRIu64 \" %\" PRIu64"
    , "             \" %\" PRIu64 \" %\" PRIu64 \"\\n\", name, rc, hits, leaked, dt);"
    , "      fflush(stdout);"
    , "    } else if (sscanf(line, \"SESS_START %127s %\" SCNu64 \" %511s %511s\","
    , "                      name, &bud, p1, p2) == 4) {"
    , "      size_t flen = 0, mlen = 0;"
    , "      uint8_t *fbuf = read_all(p1, &flen); uint8_t *mbuf = read_all(p2, &mlen);"
    , "      memset(slab, 0, 2048); sess_rt = (uint64_t)(uintptr_t)slab; sess_bud = bud;"
    , "      f_rt_init(sess_rt);"
    , "      if (f_rt_add(sess_rt, sess_rt + 1600ULL, slab_len - 1600ULL) == 0ULL) exit(26);"
    , "      memset(sess_env_buf, 0, sizeof(sess_env_buf));"
    , "      memset(sess_st_buf, 0, sizeof(sess_st_buf));"
    , "      memset(sess_mv_buf, 0, sizeof(sess_mv_buf));"
    , "      f_env_init((uint64_t)(uintptr_t)sess_env_buf, 0u);"
    , "      if (f_tc_init((uint64_t)(uintptr_t)sess_st_buf, sess_rt, 0ULL,"
    , "                    (uint64_t)(uintptr_t)sess_env_buf) == 0u) exit(27);"
    , "      uint32_t mrc = f_dec_mv(sess_rt, (uint64_t)(uintptr_t)mbuf,"
    , "                              (uint64_t)(uintptr_t)sess_mv_buf);"
    , "      if (mrc != 0u) { fprintf(stderr, \"SESS_START dec_mv rc=%u\\n\", mrc); exit(28); }"
    , "      sess_blk = f_alloc_accel(sess_rt, (uint64_t)(uintptr_t)sess_mv_buf, corevm_addr, bud);"
    , "      if (sess_blk == 0ULL) { fprintf(stderr, \"alloc_accel failed\\n\"); exit(29); }"
    , "      sess_hooks = sess_blk + 400ULL;"
    , "      uint64_t decls_ptr = 0, n_decls = 0, t0 = ns_now();"
    , "      uint32_t drc = f_dec_file(sess_rt, (uint64_t)(uintptr_t)fbuf, (uint64_t)flen,"
    , "                                (uint64_t)(uintptr_t)&decls_ptr,"
    , "                                (uint64_t)(uintptr_t)&n_decls);"
    , "      if (drc != 0u) { fprintf(stderr, \"SESS_START dec_file rc=%u\\n\", drc); exit(30); }"
    , "      for (uint64_t i = 0; i < n_decls; i++) {"
    , "        uint64_t d = 0; memcpy(&d, (const uint8_t *)(uintptr_t)decls_ptr + i * 8, 8);"
    , "        uint32_t chk_rc = f_check_decl("
    , "            sess_rt, 0ULL, (uint64_t)(uintptr_t)sess_st_buf, d, bud, sess_hooks);"
    , "        if (chk_rc != 0u) {"
    , "          fprintf(stderr, \"SESS_START %s decl %\" PRIu64 \"/%\" PRIu64 \" rc=%u\\n\","
    , "                  name, i, n_decls, chk_rc); exit(31);"
    , "        }"
    , "      }"
    , "      uint64_t dt = ns_now() - t0;"
    , "      f_free_arr(sess_rt, decls_ptr, n_decls);"
    , "      free(fbuf); free(mbuf); sess_active = 1;"
    , "      printf(\"RESULT %s sess_base 0 0 0 %\" PRIu64 \"\\n\", name, dt);"
    , "      fflush(stdout);"
    , "    } else if (sscanf(line, \"SESS_STEP %127s %d %d %511s\","
    , "                      name, &exp_rc, &exp_hits, p1) == 4) {"
    , "      if (!sess_active) exit(32);"
    , "      size_t flen = 0; uint8_t *fbuf = read_all(p1, &flen);"
    , "      uint64_t decls_ptr = 0, n_decls = 0;"
    , "      uint64_t hits_before = 0;"
    , "      memcpy(&hits_before, (const void *)(uintptr_t)(sess_hooks + 24ULL), 8);"
    , "      uint64_t t0 = ns_now();"
    , "      uint32_t drc = f_dec_file(sess_rt, (uint64_t)(uintptr_t)fbuf, (uint64_t)flen,"
    , "                                (uint64_t)(uintptr_t)&decls_ptr,"
    , "                                (uint64_t)(uintptr_t)&n_decls);"
    , "      uint32_t rc = drc;"
    , "      if (drc == 0u) {"
    , "        for (uint64_t i = 0; i < n_decls; i++) {"
    , "          uint64_t d = 0; memcpy(&d, (const uint8_t *)(uintptr_t)decls_ptr + i * 8, 8);"
    , "          rc = f_check_decl(sess_rt, 0ULL, (uint64_t)(uintptr_t)sess_st_buf,"
    , "                            d, sess_bud, sess_hooks);"
    , "          if (rc != 0u) break;"
    , "        }"
    , "        f_free_arr(sess_rt, decls_ptr, n_decls);"
    , "      }"
    , "      uint64_t dt = ns_now() - t0;"
    , "      uint64_t hits_after = 0;"
    , "      memcpy(&hits_after, (const void *)(uintptr_t)(sess_hooks + 24ULL), 8);"
    , "      uint64_t dhits = hits_after - hits_before;"
    , "      free(fbuf);"
    , "      if ((exp_rc >= 0 && rc != (uint32_t)exp_rc) || (exp_rc < 0 && rc == 0u) ||"
    , "          (exp_hits >= 0 && dhits != (uint64_t)exp_hits)) {"
    , "        fprintf(stderr, \"SESS_STEP %s FAIL rc=%u(exp %d) dhits=%\" PRIu64 \"(exp %d)\\n\","
    , "                name, rc, exp_rc, dhits, exp_hits); exit(33);"
    , "      }"
    , "      printf(\"RESULT %s sess_step %u %\" PRIu64 \" 0 %\" PRIu64 \"\\n\","
    , "             name, rc, dhits, dt);"
    , "      fflush(stdout);"
    , "    } else if (sscanf(line, \"SESS_END %127s\", name) == 1) {"
    , "      if (!sess_active) exit(34);"
    , "      uint64_t tot_hits = 0;"
    , "      memcpy(&tot_hits, (const void *)(uintptr_t)(sess_hooks + 24ULL), 8);"
    , "      f_tc_destroy(sess_blk); f_mheap_free(sess_rt, sess_blk);"
    , "      f_free_mv(sess_rt, (uint64_t)(uintptr_t)sess_mv_buf);"
    , "      f_tc_destroy((uint64_t)(uintptr_t)sess_st_buf);"
    , "      f_env_destroy(sess_rt, (uint64_t)(uintptr_t)sess_env_buf);"
    , "      uint64_t leaked = 0; memcpy(&leaked, slab + 1576, 8);"
    , "      f_rt_destroy(sess_rt); sess_active = 0;"
    , "      if (leaked != 0ULL) {"
    , "        fprintf(stderr, \"SESS_END %s LEAK=%\" PRIu64 \"\\n\", name, leaked); exit(35);"
    , "      }"
    , "      printf(\"RESULT %s sess_end 0 %\" PRIu64 \" %\" PRIu64 \" 0\\n\","
    , "             name, tot_hits, leaked);"
    , "      fflush(stdout);"
    , "    } else if (sscanf(line, \"%31s\", cmd) == 1) {"
    , "      fprintf(stderr, \"unknown manifest cmd: %s\\n\", cmd); exit(36);"
    , "    }"
    , "  }"
    , "  fclose(mf); munmap(slab, slab_len); return NULL;"
    , "}"
    , "int main(int argc, char **argv) {"
    , "  if (argc != 22) { fprintf(stderr, \"usage argc=%d\\n\", argc); return 1; }"
    , "  const char *img_path = argv[1]; const char *reloc_path = argv[2];"
    , "  uint64_t code_size = strtoull(argv[3], NULL, 10);"
    , "  uint64_t ro_off = strtoull(argv[4], NULL, 10);"
    , "  size_t img_len = 0; uint8_t *raw = read_all(img_path, &img_len);"
    , "  size_t map_len = (img_len + 4095ULL) & ~4095ULL;"
    , "  uint8_t *base = (uint8_t *)mmap(NULL, map_len, PROT_READ | PROT_WRITE,"
    , "                                  MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);"
    , "  if (base == MAP_FAILED) { perror(\"mmap img\"); return 10; }"
    , "  memcpy(base, raw, img_len); free(raw);"
    , "  FILE *rf = fopen(reloc_path, \"r\"); if (!rf) return 11;"
    , "  uint64_t patch_off = 0, target_off = 0; int64_t addend = 0; int n_relocs = 0;"
    , "  while (fscanf(rf, \"%\" SCNu64 \" %\" SCNu64 \" %\" SCNd64,"
    , "                &patch_off, &target_off, &addend) == 3) {"
    , "    if (patch_off < ro_off || patch_off + 8 > img_len) return 12;"
    , "    uint64_t cur = 0; memcpy(&cur, base + patch_off, 8); if (cur != 0ULL) return 13;"
    , "    uint64_t addr = (uint64_t)(uintptr_t)base + target_off + (uint64_t)addend;"
    , "    memcpy(base + patch_off, &addr, 8); n_relocs++;"
    , "  }"
    , "  fclose(rf);"
    , "  size_t rx_len = (code_size + 4095ULL) & ~4095ULL;"
    , "  if (rx_len > map_len) rx_len = map_len;"
    , "  if (mprotect(base, rx_len, PROT_READ | PROT_EXEC) != 0) return 14;"
    , "  if (rx_len < map_len &&"
    , "      mprotect(base + rx_len, map_len - rx_len, PROT_READ) != 0) return 15;"
    , "  RunCtx ctx;"
    , "  ctx.base = base;"
    , "  ctx.off_rt_init = strtoull(argv[5], NULL, 10);"
    , "  ctx.off_rt_add = strtoull(argv[6], NULL, 10);"
    , "  ctx.off_rt_destroy = strtoull(argv[7], NULL, 10);"
    , "  ctx.off_env_init = strtoull(argv[8], NULL, 10);"
    , "  ctx.off_env_destroy = strtoull(argv[9], NULL, 10);"
    , "  ctx.off_tc_init = strtoull(argv[10], NULL, 10);"
    , "  ctx.off_tc_destroy = strtoull(argv[11], NULL, 10);"
    , "  ctx.off_dec_file = strtoull(argv[12], NULL, 10);"
    , "  ctx.off_free_arr = strtoull(argv[13], NULL, 10);"
    , "  ctx.off_dec_mv = strtoull(argv[14], NULL, 10);"
    , "  ctx.off_free_mv = strtoull(argv[15], NULL, 10);"
    , "  ctx.off_alloc_accel = strtoull(argv[16], NULL, 10);"
    , "  ctx.off_corevm = strtoull(argv[17], NULL, 10);"
    , "  ctx.off_check_decl = strtoull(argv[18], NULL, 10);"
    , "  ctx.off_run_arena = strtoull(argv[19], NULL, 10);"
    , "  ctx.off_mheap_free = strtoull(argv[20], NULL, 10);"
    , "  ctx.manifest_path = argv[21];"
    , "  pthread_t th; pthread_attr_t attr; pthread_attr_init(&attr);"
    , "  if (pthread_attr_setstacksize(&attr, 32ULL * 1024ULL * 1024ULL) != 0) return 16;"
    , "  if (pthread_create(&th, &attr, worker, &ctx) != 0) return 17;"
    , "  pthread_join(th, NULL); pthread_attr_destroy(&attr);"
    , "  munmap(base, map_len);"
    , "  printf(\"X64_LIVE_KISSAT_ALL_OK relocs=%d\\n\", n_relocs);"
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

private def loadPrivateEnv (mods : Array Name) : IO Environment := do
  let sp ← searchPathRef.get
  if sp.isEmpty then initSearchPath (← findSysroot)
  let imps := mods.map fun m =>
    { module := m, importAll := true, isExported := true, isMeta := false }
  return (← importModules imps {} (level := .private)).setExporting false

private def getEntryChecked (img : RoCodeImage) (sym : String) : CoreM Nat := do
  match img.entry? sym with
  | some o => pure o
  | none => throwError "missing export {sym} in certified 1589-fn RoCodeImage"

private def getConstInfoChecked (privEnv curEnv : Environment) (nm : Name) : IO ConstantInfo := do
  match findEnvDual privEnv curEnv nm with
  | some ci => pure ci
  | none => throw (IO.userError s!"missing constant {nm} in Environment")

/-! ## 5. Lean 4 Built-In Kernel Comparison Helper (`BvSolveInKernelTrig4` + `<= std3`) -/

/-- Register an abstracted 4-arg `BvSolveInKernelTrig4.unsat_of_evalNativeBinRc4_eq_20_packed`
theorem in Lean 4's built-in kernel (`Lean.addDecl`) for direct wall-clock benchmarking, checking
`hwp`, `BVProg.parseWords (unpackWordsLE wc pk) = some expr`, `Nat.shiftRight`, and `<= std3`. -/
private def benchLean4KernelCase (c : LiveBvCase) : CoreM Nat := do
  let some ws := BVProg.encode c.expr | throwError "BVProg.encode failed: {c.name}"
  let wc := ws.length
  let progBytes := 4 * wc
  let cfgBytes := liveFuelBytes.length
  let pk := packWordsLE ws
  let n := pk + Nat.shiftLeft 1 (32 * wc)
  let cfgNat := encodeBytes liveFuelBytes
  let exprE := toExpr c.expr
  let natE := Expr.const ``Nat []
  let boolE := Expr.const ``Bool []
  let u64E := Expr.const ``UInt64 []
  let bvLogE := Expr.const ``BVLogicalExpr []
  let optBvLog := Expr.app (Expr.const ``Option [.zero]) bvLogE
  let reflNat (k : Nat) :=
    mkApp2 (Expr.const ``Eq.refl [Level.succ .zero]) natE (Expr.lit (.natVal k))
  let reflTrue :=
    mkApp2 (Expr.const ``Eq.refl [Level.succ .zero]) boolE (Expr.const ``Bool.true [])
  let someExpr := mkApp2 (Expr.const ``Option.some [.zero]) bvLogE exprE
  let reflSomeExpr := mkApp2 (Expr.const ``Eq.refl [Level.succ .zero]) optBvLog someExpr
  let hwp := mkAppN (Expr.const ``bvSolve_qbe3WpSingleton_of_packed_len [])
    #[ Expr.lit (.natVal progBytes), Expr.lit (.natVal cfgBytes)
     , Expr.lit (.natVal n), Expr.lit (.natVal cfgNat), Expr.lit (.natVal c.workCap)
     , reflNat 1, reflNat 1, reflTrue ]
  let trigApp := mkApp4 (Expr.const ``_root_.LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf [])
    (Expr.lit (.natVal n)) (Expr.lit (.natVal cfgNat)) (Expr.lit (.natVal c.workCap)) hwp
  let u64Twenty := Expr.app (Expr.const ``UInt64.ofNat []) (Expr.lit (.natVal 20))
  let hrcTy := mkApp3 (Expr.const ``Eq [Level.succ .zero]) u64E trigApp u64Twenty
  let unsatTy := Expr.app (Expr.const ``BVLogicalExpr.Unsat []) exprE
  let thmTy := Expr.forallE `hrc hrcTy unsatTy .default
  let thmVal := Expr.lam `hrc hrcTy
    (mkAppN (Expr.const ``unsat_of_evalNativeBinRc4_eq_20_packed [])
      #[ Expr.lit (.natVal wc), Expr.lit (.natVal pk), Expr.lit (.natVal n)
       , Expr.lit (.natVal cfgNat), Expr.lit (.natVal c.workCap), exprE
       , hwp, Expr.bvar 0, reflSomeExpr, reflNat 0, reflNat n ]) .default
  let thmNm := Name.mkSimple s!"_m4_lean4_bench_{c.name}"
  let t0 ← IO.monoNanosNow
  Lean.addDecl <| .thmDecl
    { name := thmNm, levelParams := [], type := thmTy, value := thmVal }
  let t1 ← IO.monoNanosNow
  return t1 - t0

/-! ## 6. Full End-to-End Suite Execution (`< 60s`) -/

private def runLiveRepoKissatSuite : CoreM Unit := do
  let tSuite0 ← IO.monoMsNow
  let img ← match assembleX64RoCodeImage {} lkSfV4DeepMultiBinRoExports
      lkSfV4DeepMultiBinX64CodeComp lkSfV4DeepMultiBinRoDefs with
    | Except.error e => throwError "assembleX64RoCodeImage failed: {e}"
    | Except.ok i => pure i
  if !img.nxValid lkSfV4DeepMultiBinRoExports || !img.relocsValid true ||
      img.roRelocs.length != 12 then
    throwError "certified 1589-fn RoCodeImage sanity check failed"
  let mut relocLines : List String := []
  for r in img.roRelocs do
    let tOff ← if r.isCode then getEntryChecked img r.target
      else match img.roEntry? r.target with
        | some o => pure o | none => throwError "missing rodata reloc target {r.target}"
    relocLines := relocLines ++ [s!"{img.rodataOff + r.offset} {tOff} {r.addend.toInt}"]
  let symNames : List String :=
    [ "lk_rt_init", "lk_rt_add_region", "lk_rt_destroy"
    , "lk_env_init", "lk_env_destroy"
    , "lk_tc_state_init", "lk_tc_state_destroy"
    , "lk_sf_v4_decode_file", "lk_sf_v3_free_obj_array_rev"
    , "lk_sf_decode_mode_v_blob", "lk_sf_free_mode_v_spec"
    , "lk_sf_v3_alloc_accel_blk", "lk_sf_corevm_exec_cb"
    , "lk_sf_v4d_check_decl_hooks", "lk_sf_v4d_run_arena_decoded", "c0_mheap_free" ]
  let symOffs ← symNames.mapM (getEntryChecked img)

  let curEnv := (← getEnv).setExporting false
  let privEnv ← loadPrivateEnv
    #[`LeanQbe.T.Examples.Bitblast.Ref.BVProg, `LeanQbe.T.Native.NatBytes, `LeanQbe.T.Native.Qbe3Wp]
  let cacheRef : DepsCacheRef ← IO.mkRef {}

  -- Suite 0: Fast bounded delta diagnosis (stops at shared Kissat WP roots so < 2s!)
  -- Full unbounded walk verified u83k=83,009, uLive83k=83,156, delta=147 (145+2).
  let sharedWpRoots : List Name :=
    [ ``bvSolveBufUnit, ``bvSolveBufUnit_externs, ``bvSolveBufProc
    , ``bvSolveBufDom_of_len_le, ``bvSolveBufPost, ``bvSolveBufUnit_opsDet ]
  let (_, deltaNonWp) ← collectClosureDeltaBoundedIO privEnv curEnv cacheRef sharedWpRoots
    [``LeanQbe.T.Examples.Native.BvSolveInKernelBridge.unsat_of_evalNativeBinRc_eq_20_packed]
    [ ``LeanQbe.T.Examples.Native.BvSolveInKernelTrig4.unsat_of_evalNativeBinRc4_eq_20_packed
    , ``LeanQbe.T.Examples.Native.BvSolveInKernelBridge.bvSolve_qbe3WpSingleton_of_packed_len
    , ``UInt64.ofNat ]
  if deltaNonWp.size == 0 ||
      !deltaNonWp.any (fun u => u.repName == ``bvSolve_qbe3WpSingleton_of_packed_len) ||
      !deltaNonWp.any (fun u => u.repName == m4TrigName) then
    throwError "unexpected 83K missing-const delta: size={deltaNonWp.size}"

  let initPinNames : List Name :=
    [ ``Nat, ``Nat.zero, ``Nat.succ
    , ``ByteArray, ``ByteArray.mk
    , ``UInt64, ``UInt64.ofBitVec, ``UInt64.ofNat
    , ``LeanQbe.T.Native.decodeBytes, ``LeanQbe.T.Native.zeroByteArray ]
  let initPinCIs ← (initPinNames.mapM (getConstInfoChecked privEnv curEnv) : IO _)
  let bridge83kPinNames : List Name :=
    [ ``LeanQbe.T.Native.Qbe3WpSingleton
    , ``LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf
    , ``LeanQbe.T.Examples.Native.BvSolveInKernelBridge.bvSolve_qbe3WpSingleton_of_packed_len
    , ``LeanQbe.T.Examples.Native.BvSolveInKernelTrig4.unsat_of_evalNativeBinRc4_eq_20_packed ]
  let bridge83kPinCIs ← (bridge83kPinNames.mapM (getConstInfoChecked privEnv curEnv) : IO _)
  let singHead83k : Expr :=
    mkApp2 (Expr.const ``LeanQbe.T.Native.Qbe3WpSingleton [])
      (Expr.app (Expr.const ``LeanQbe.T.Native.QbeUnit.mod [])
        (Expr.const ``bvSolveBufUnit []))
      (Expr.lit (.strVal "bv_solve_bytes_buf"))
  let mv83kBlob ← buildRealInitLkmvBlob
    (Expr.const ``LeanQbe.T.Native.decodeByteArray [])
    (Expr.const ``LeanQbe.T.Native.zeroByteArray [])
    (Expr.const ``UInt64.ofNat [])
    singHead83k
    (initPinCIs ++ bridge83kPinCIs)

  -- Suite 1: Real-Init + BVLogicalExpr + BVProg.parseWords + unpackWordsLE + decodeBytes
  let uBaseRealInit ← collectClosureIO privEnv curEnv cacheRef
    [ ``BVLogicalExpr.Unsat, ``BVProg.parseWords
    , ``LeanQbe.T.Examples.Native.BvSolveInKernelBridge.unpackWordsLE
    , ``LeanQbe.T.Native.decodeBytes, ``LeanQbe.T.Native.zeroByteArray, ``List.toArray
    , ``LeanQbe.T.Native.qbe3MaxBytes, ``UInt64.ofNat
    , ``Nat.shiftRight, ``Nat.shiftLeft, ``Nat.ble, ``Bool.true, ``True ]
  let (bridgeDecls, bridgePinCIs) := mkRealInitBridgeDecls
  let baseUnits := uBaseRealInit ++ bridgeDecls
  let mvRealInitBlob ← buildRealInitLkmvBlob
    (Expr.const m4DecBaName [])
    (Expr.const ``LeanQbe.T.Native.zeroByteArray [])
    (Expr.const ``UInt64.ofNat [])
    (Expr.const m4WpName [])
    (initPinCIs ++ bridgePinCIs)

  let archOut ← runCmdChecked "uname" #["-m"]
  if archOut.trimAscii != "x86_64" then
    throwError "expected x86_64 host, got {archOut.trimAscii}"
  let pid ← IO.Process.getPID
  let dir : System.FilePath := s!"/tmp/lk4f_sf_v4d_live_kissat_{pid}"
  IO.FS.createDirAll dir
  let packBudget (rd fl : Nat) : Nat := (rd <<< 32) ||| fl
  let budMax := packBudget 4096 1073741823
  let mut x64Res : Std.HashMap String (String × Nat × Nat × Nat × Nat) := {}
  try
    let imgPath := dir / "image.bin"
    let relocPath := dir / "relocs.txt"
    let manifestPath := dir / "manifest.txt"
    let mv83kPath := dir / "mv_83k.lkmv"
    let mvRealPath := dir / "mv_real_init.lkmv"
    let basePath := dir / "base_real_init.lks2"
    let cPath := dir / "x64_live_runner.c"
    let binPath := dir / "x64_live_runner"
    IO.FS.writeBinFile imgPath img.text
    IO.FS.writeFile relocPath (String.intercalate "\n" relocLines ++ "\n")
    IO.FS.writeBinFile mv83kPath mv83kBlob
    IO.FS.writeBinFile mvRealPath mvRealInitBlob
    let baseMeta ← writeUnitsToLks2 basePath baseUnits true

    let mut mLines : List String :=
      [ s!"DECODE_MV mv_83k_real_pins {mv83kPath}"
      , s!"DECODE_MV mv_real_init_pins {mvRealPath}"
      , s!"SESS_START base_real_init {budMax} {basePath} {mvRealPath}" ]
    let mut bundleDecls : Array DeclUnit := #[]
    let mut bundleCount : Nat := 0
    let mut caseWords : Std.HashMap String Nat := {}
    let mut expectedSessHits : Nat := 0
    for c in liveRepoBvCases do
      let (ds, wc) ← match mkLiveBvCaseDecls "inc" c with
        | .ok r => pure r | .error e => throwError e
      caseWords := caseWords.insert c.name wc
      let fp := dir / s!"step_{c.name}.lks2"
      let _ ← writeUnitsToLks2 fp ds true
      let expRc : Int := if c.expectUnsat then 0 else 10
      mLines := mLines ++ [s!"SESS_STEP {c.name} {expRc} 1 {fp}"]
      expectedSessHits := expectedSessHits + 1
      if c.expectUnsat && bundleCount < 12 then
        let (bds, _) ← match mkLiveBvCaseDecls "bnd" c with
          | .ok r => pure r | .error e => throwError e
        bundleDecls := bundleDecls ++ bds
        bundleCount := bundleCount + 1
    let bundlePath := dir / "step_bundle_12_unsat.lks2"
    let _ ← writeUnitsToLks2 bundlePath bundleDecls true
    mLines := mLines ++ [s!"SESS_STEP bundle_12_unsat 0 {bundleCount} {bundlePath}"]
    expectedSessHits := expectedSessHits + bundleCount

    let advPostPath := dir / "step_adv_postulate.lks2"
    let _ ← writeUnitsToLks2 advPostPath #[.axU `M4EvilPost [] (Expr.const ``False []) false] true
    mLines := mLines ++ [s!"SESS_STEP adv_custom_postulate -1 0 {advPostPath}"]
    mLines := mLines ++ ["SESS_END live_session"]

    let mut oneshotDecls := baseUnits
    for c in liveRepoBvCases.take 2 do
      let (ds, _) ← match mkLiveBvCaseDecls "os" c with
        | .ok r => pure r | .error e => throwError e
      oneshotDecls := oneshotDecls ++ ds
    let oneshotPath := dir / "oneshot_2_unsat.lks2"
    let _ ← writeUnitsToLks2 oneshotPath oneshotDecls true
    mLines := mLines ++
      [s!"ONESHOT oneshot_real_init_2_unsat {budMax} 0 2 {oneshotPath} {mvRealPath}"]

    IO.FS.writeFile manifestPath (String.intercalate "\n" mLines ++ "\n")
    IO.FS.writeFile cPath mkX64LiveRunnerC
    let cc ← resolveCc
    let _ ← runCmdChecked cc #["-O2", "-pthread", cPath.toString, "-o", binPath.toString]
    let args : Array String :=
      #[ imgPath.toString, relocPath.toString, toString img.codeSize, toString img.rodataOff ] ++
      (symOffs.map toString).toArray ++ #[ manifestPath.toString ]
    let runOut ← runCmdChecked binPath.toString args
    if (runOut.splitOn "X64_LIVE_KISSAT_ALL_OK relocs=12").length < 2 then
      throwError "x64 live runner missing OK marker:\n{runOut}"
    for line in runOut.splitOn "\n" do
      let parts := line.trimAscii.toString.splitOn " "
      if parts.head? == some "RESULT" && parts.length == 7 then
        x64Res := x64Res.insert parts[1]!
          (parts[2]!, parts[3]!.toNat!, parts[4]!.toNat!, parts[5]!.toNat!, parts[6]!.toNat!)

    -- Suite 2: Lean 4 built-in kernel comparison (8 representative 4..64-bit UNSAT theorems;
    -- BvSolveInKernelTrig4 & BvSolveInKernelBridge are #assert_std3 checked at compile time)
    let benchNames : List String :=
      [ "bv_add_comm_8", "rca_eq_add_8", "cla_eq_add_8", "kogge_stone_eq_add_8"
      , "rca_eq_add_16", "unit_a1_xor_and_or_32", "add_comm_64", "demorgan_64" ]
    let mut lean4Times : Std.HashMap String Nat := {}
    for c in liveRepoBvCases do
      if benchNames.contains c.name then
        let ns ← benchLean4KernelCase c
        lean4Times := lean4Times.insert c.name ns

    let some (_, _, sessHits, sessLk, _) := x64Res["live_session"]?
      | throwError "missing live_session summary"
    if sessHits != expectedSessHits || sessLk != 0 then
      throwError "unexpected live_session hits={sessHits} (exp {expectedSessHits}) lk={sessLk}"
    let some (_, _, _, _, baseNs) := x64Res["base_real_init"]?
      | throwError "missing base_real_init"
    let some (_, _, osHits, osLk, osNs) := x64Res["oneshot_real_init_2_unsat"]?
      | throwError "missing oneshot_real_init_2_unsat"
    if osHits != 2 || osLk != 0 then
      throwError "unexpected oneshot hits={osHits} lk={osLk}"

    IO.println "=== MILESTONE-4 LIVE X86-64 KERNELV4DEEP REPO KISSAT VERIFICATION ==="
    IO.println s!"  [DIAG 83K] decl_83009 root-cause: non_wp_delta={deltaNonWp.size} \
      (full unbounded: 83,009 -> 83,156 = +145 bvSolve_qbe3WpSingleton_of_packed_len + 2 Trig4)"
    IO.println s!"  [LKMV PINS] mv_83k={mv83kBlob.size}B(14 pins, rc=0, lk=0) \
      mv_real_init={mvRealInitBlob.size}B(14 pins, rc=0, lk=0)"
    IO.println s!"  [BASE REAL-INIT] decls={baseUnits.size} exprs={baseMeta.numExprs} \
      bytes={baseMeta.totalBytes}B x64_base_once={fmtMs baseNs} \
      oneshot_2_unsat={fmtMs osNs}(hits={osHits}, lk={osLk})"
    IO.println "--- SUITE 1: LIVE X86-64 INCREMENTAL REAL-INIT BITVEC THEOREMS (4..64-BIT) ---"
    for c in liveRepoBvCases do
      let some (_, rc, hits, lk, ns) := x64Res[c.name]? | throwError "missing {c.name}"
      let wc := caseWords[c.name]?.getD 0
      let tag := if c.expectUnsat then "UNSAT PASS" else "SAT REJECT"
      let l4Str := match lean4Times[c.name]? with
        | some l4Ns => s!" lean4_addDecl={fmtMs l4Ns}(<=std3)"
        | none => ""
      IO.println s!"  [{tag}] {c.name} ({c.bits}b, {wc}w): rc={rc} hits={hits} lk={lk} \
        x64_inc={fmtMs ns}{l4Str}"
    let some (_, bRc, bHits, bLk, bNs) := x64Res["bundle_12_unsat"]?
      | throwError "missing bundle_12_unsat"
    IO.println s!"  [BUNDLE 12] bundle_12_unsat: rc={bRc} hits={bHits} lk={bLk} \
      x64_inc={fmtMs bNs}"
    let some (_, aRc, aHits, aLk, aNs) := x64Res["adv_custom_postulate"]?
      | throwError "missing adv_custom_postulate"
    IO.println s!"  [ADV REJECT] adv_custom_postulate: rc={aRc} hits={aHits} lk={aLk} \
      x64_inc={fmtMs aNs}"
    let tSuite1 ← IO.monoMsNow
    IO.println s!"M4_LIVE_REPO_KISSAT_X64_ALL_PASSED (sess_hits={sessHits}, \
      oneshot_hits={osHits}, leaked=0, totalMs={tSuite1 - tSuite0})"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

#eval show CoreM Unit from do
  runLiveRepoKissatSuite

end

end LeanQbeTest.T.Lk4fSfV4DeepLiveRepoKissatTest
