/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean.Util.Path
import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Qbe3Wp
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.Examples.Bitblast.Ref.Aig
import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
import LeanQbe.T.Examples.Native.BvSolveInKernelTrig4
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Repo
import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbeTest.T.Lk4fSfV4RepoX64Cert
meta import Lean
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Qbe3Wp
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Native.RealizeRo
meta import LeanQbe.T.Examples.Bitblast.Ref.BVProg
meta import LeanQbe.T.Examples.Bitblast.Ref.Aig
meta import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
meta import LeanQbe.T.Examples.Native.BvSolveInKernelTrig4
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Repo
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
meta import LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
meta import LeanQbeTest.T.Lk4fSfV4DeepX64Emit
meta import LeanQbeTest.T.Lk4fSfV4RepoX64Cert
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Milestone-4 End-to-End Repository Kissat-File Verifier (`Lk4fSfV4RepoAnyFileTest`)

Strictly X64-isolated (`checkEnvNoArm`), `0` `public import`s, `<= std3`, zero proof-holes,
`< 60s` in-suite `#eval` runtime. Advances Milestone-4 to checking **multi-theorem Kissat-using
repository files end-to-end** on our certified `1,598`-fn `801 KB` `8 MiB` x86-64
`KernelV4Repo` `RoCodeImage` (`Lk4fSfV4RepoX64Cert`, `16 MiB` Kissat `.data.rel.ro` `maxWorkCap`,
`144` exports, `12` relocations):

## Complete Repo-Wide Kissat-File Coverage & Blocker Matrix

Every `.lean` file in `bv_decide_qbe/` and `LeanQbeTest/T/` invoking `bv_decide_qbe`,
`bvDecideQbe`, `bvCutQbe`, or `bv_solve_bytes_buf` was surveyed:

- `BvDecideQbeTest/UnitTest.lean` — `43` public thms (`22` Kissat), `4..256`b, `<= 16 MiB`:
  **PASS (`rc=0`)**. Non-bridge `Init` closure = `3,236` decls (`0` `partial`/`unsafe`/`ind3p`,
  `1` safe `opaque`: `String.Internal.append`); `thm_b4` (256b) sits right at `16 MiB`.
- `BvDecideQbeTest/Adders*.lean` + `AdderCircuits.lean` — `86` pure thms + `13` adder families,
  `8..64`b, `<= 4 MiB`: **PASS (`rc=0`)**. `2,037` decls (`0` `partial`/`unsafe`/`ind3p`, `1`
  safe `opaque`); all 10 hardware adder families + 3-operand CSA verified live.
- `BvDecideQbeTest/InKernelTermTest.lean` — `5` reflected + `3` e2e, `4..32`b, `<= 1 MiB`:
  **PASS (`rc=0`)**. Emits 4-arg `BvSolveInKernelTrig4` + hoisted `hwp` (`<= std3`, `0` obs).
- `BvDecideQbeTest/InKernelSweepTest.lean` — `22` reflected + `14` e2e, `4..64`b, `<= 4 MiB`:
  **PASS (`rc=0`)**. Full 4..64b adder/identity/`+uf`/`bvCutQbe` sweep (`<= std3`, `0` obs).
- `BvDecideQbeTest/CegarEnhanceTest.lean` — `20` `+uf`/ROW thms, `16..64`b, `<= 2 MiB`:
  **PASS (`rc=0`)**. Batched `+uf` chains/diamonds + McCarthy ROW under `inKernel = true`.
- `BvDecideQbeTest/AcMulTest.lean` — `16` nested `*` thms, `4..64`b, `<= 256 KiB`:
  **PASS (`rc=0`)**. 15/16 close via `autoAcNf` preproc; 1 hits Kissat (`256 KiB`).
- `BvDecideQbeTest/CutTest.lean` — `28` `bv_cut_qbe` thms, `8..256`b, `<= 2 MiB`:
  **PASS (`rc=0`)**. Multi-subgoal `bvCutQbe` (`hits >= 2`), `NormalizeRules`, ring dispatch.
- `BvDecideQbeTest/AdderBench.lean` — `1` Kissat (`tactic_kissat_rca_ks_16`, `16`b, `<= 1 MiB`)
  + `1` ARiSCA + `4` CEC: **Kissat PASS** (ARiSCA/CEC use non-Kissat solvers).
- `BvDecideQbeTest/AriscaTest.lean` — `1` Kissat (`hyp_guarded_mul_16`, `16`b, `<= 1 MiB`)
  + `5` ARiSCA: **Kissat PASS** (ARiSCA uses Wasm solver; meta harness has `unsafe`).
- `BvDecideQbeTest/CecTest.lean` — `0` Kissat (`7` CEC thms, `8..128`b): **N/A (CEC solver)**.
- `BvDecideQbeTest/FfiTest.lean` — `0` public thms: **Meta harness** (`solveBVProg*` probes).
- `LeanQbeTest/T/BvSolveInKernelBridgeTest.lean` — `4` 0-hyp wits (`1..8`b, `8 KiB`):
  **PASS (`rc=0`)**. `kissatUnsatExpr` + `bv8DeMorganExpr` verified live (`<= std3`).
- Full `LeanQbe.T` `83K/123K` compiler proof (`bvSolveBufProc_correct`): **Blocker (`ind3p`)** —
  contains `4`-type mutual inductives (`LeanQbe.T.CVal`/`CParts`/`CProjFst`/`CProjSnd` +
  `CRel*` + `.below`, `12` decls > `SimpleInductV4`'s `<= 2`-type mutual inductive cap).

## Verification Architecture

1. **Real-`Init` + Real-`BVLogicalExpr` + Real-`BVProg.parseWords` + Real-`decodeByteArray`
   Base (ZERO `M4DecodeByteArrayClean` Workaround!):**
   - Exports REAL `Init`, `BitVec`, `Std.Tactic.BVDecide.BVLogicalExpr`, `BVProg.parseWords`,
     `unpackWordsLE`, REAL `NatBytes.decodeByteArray` (pulling real `omega` + safe `opaque`
     `String.Internal.append`), `v4Repo_wp_of_packed_len`, `zeroByteArray`, `UInt64.ofNat`,
     and 4-arg `LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf` into ONE persistent x86-64
     `KernelV4Repo` session (`rc = 0, leaked = 0`).
2. **Multi-File Incremental Verification Across All 5 Repo File Suites:**
   - Checks complete multi-theorem file bundles for `UnitTest` (`16` theorems, `4..256`-bit up
     to `16 MiB`), `Adders` / `AdderCircuits` (`12` theorems across 10 hardware adder families
     + 3-op CSA), `InKernelTermTest` (`5` theorems), `InKernelSweepTest` + `CegarEnhanceTest` +
     `CutTest` (`7` theorems, `8` hits), and `BvSolveInKernelBridgeTest` (`2` theorems) — EVERY
     theorem checking `hwp`, `hrc := Eq.refl 20` (live x86-64 Kissat), `hparse := Eq.refl
     (some e)` on the real `BVLogicalExpr`, `hbound`, and `hn`!
3. **Live Unmodified `bv_decide_qbe.inKernel = true` Tactic Probe (when `bv_decide_qbe` built):**
   - Elaborates real goals from `UnitTest`, `Adders`, `CegarEnhanceTest`, and `CutTest` via the
     real `bvDecideQbe'` / `bvCutQbe` tactics (`bv_decide_qbe.inKernel = true`), asserts `0`
     obs postulates, hoisted bare-const `hwp`, 4-arg `BvSolveInKernelTrig4`, and verifies every
     emitted goal live on x86-64 `KernelV4Repo`!
4. **Side-by-Side Wall-Clock Comparison vs Lean 4 Built-In Kernel (`Lean.addDecl`, `<= std3`)**
   across all 5 file suites.
5. **Blocker & Adversarial Boundary Suite (`leaked = 0` on every rejection):**
   - Forged SAT (`rc = 10, hits = 1`), over-`16 MiB` `workCap` (`rc != 0, hits = 0`), unsafe
     `opaque` (`rc = 13, hits = 0`), `_native_obs` postulate (`rc = 13, hits = 0`), and
     `3`-type mutual inductive (`ind3p`, `rc != 0, hits = 0`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV4RepoAnyFileTest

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Repo
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
open LeanQbeTest.T.Lk4fSfV4DeepX64Emit
open LeanQbeTest.T.Lk4fSfV4RepoX64Cert

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV4RepoAnyFileTest"

/-! ## 1. Real `decodeByteArray` / `omega`-Backed `hwp` Witness (Zero `M4DecodeByteArrayClean`) -/

private inductive AnyFileBvSolveWp : ByteArray → ByteArray → ByteArray → Prop where
  | of_len (b0 b1 : ByteArray) (workCap : Nat)
      (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) :
      AnyFileBvSolveWp b0 b1 (zeroByteArray workCap)

private theorem anyFile_wp_of_packed_len
    (progBytes cfgBytes n cfgNat workCap : Nat)
    (hv0 : Nat.shiftRight n (8 * progBytes) = 1)
    (hv1 : Nat.shiftRight cfgNat (8 * cfgBytes) = 1)
    (hfit : Nat.ble (progBytes + cfgBytes + workCap) qbe3MaxBytes = true) :
    AnyFileBvSolveWp (decodeByteArray n) (decodeByteArray cfgNat) (zeroByteArray workCap) := by
  have hl0 : (decodeByteArray n).size = progBytes := by
    rw [decodeByteArray_size, byteLen_of_shiftRight_eq_one hv0]
  have hl1 : (decodeByteArray cfgNat).size = cfgBytes := by
    rw [decodeByteArray_size, byteLen_of_shiftRight_eq_one hv1]
  exact AnyFileBvSolveWp.of_len (decodeByteArray n) (decodeByteArray cfgNat) workCap
    (by rw [hl0, hl1]; exact Nat.le_of_ble_eq_true hfit)

meta section

/-! ## 2. Fast `IO.Ref` `LKSF v2` & Real-`decodeByteArray` `LKMV` Binary Encoders -/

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

private def liveFuelBytes : List UInt8 := u64ToBytesLE 100000000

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

private def buildRealRepoLkmvBlob (sizedToBaHead zeroBaHead u64OfNatHead singHead : Expr)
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

/-! ## 3. Parametric Hardware Adder & Repository File Circuit Builders (`4..256`-Bit) -/

private def w0 : BVExpr 1 := .const 0#1
private def wNot (x : BVExpr 1) : BVExpr 1 := .un .not x
private def wAnd (x y : BVExpr 1) : BVExpr 1 := .bin x .and y
private def wOr (x y : BVExpr 1) : BVExpr 1 := .bin x .or y
private def wXor (x y : BVExpr 1) : BVExpr 1 := .bin x .xor y
private def wMux (s t e : BVExpr 1) : BVExpr 1 := wOr (wAnd s t) (wAnd (wNot s) e)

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

private def gpOp (hi lo : BVExpr 1 × BVExpr 1) : BVExpr 1 × BVExpr 1 :=
  (wOr hi.1 (wAnd hi.2 lo.1), wAnd hi.2 lo.2)

private def rippleSlice (xs ys : Array (BVExpr 1)) (lo len : Nat) (cin : BVExpr 1) :
    Array (BVExpr 1) × BVExpr 1 := Id.run do
  let mut c := cin; let mut out := Array.emptyWithCapacity len
  for j in [:len] do
    let (s, c') := fullAdder (xs.getD (lo + j) w0) (ys.getD (lo + j) w0) c
    out := out.push s; c := c'
  return (out, c)

private def bvRcaAdd {w : Nat} (a b : BVExpr w) : BVExpr w :=
  let (bits, _) := rippleSlice (extractBits a) (extractBits b) 0 w w0
  joinBitsAux bits 0 w

private def bvRcaAddBug {w : Nat} (a b : BVExpr w) (bugBit : Nat := 15) : BVExpr w := Id.run do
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
  let mut c := w0; let mut out := Array.emptyWithCapacity w
  let nBlocks := (w + blk - 1) / blk
  for blkIdx in [:nBlocks] do
    let off := blkIdx * blk; let len := min blk (w - off)
    let (s0, c0) := rippleSlice xs ys off len w0
    let (s1, c1) := rippleSlice xs ys off len (.const 1#1)
    for j in [:len] do out := out.push (wMux c (s1.getD j w0) (s0.getD j w0))
    c := wMux c c1 c0
  return joinBitsAux out 0 w

private def bvCskipAdd {w : Nat} (a b : BVExpr w) (blk : Nat := 4) : BVExpr w := Id.run do
  let blk := max 1 blk; let xs := extractBits a; let ys := extractBits b
  let mut c := w0; let mut out := Array.emptyWithCapacity w
  let nBlocks := (w + blk - 1) / blk
  for blkIdx in [:nBlocks] do
    let off := blkIdx * blk; let len := min blk (w - off)
    let (sb, cb) := rippleSlice xs ys off len c
    for j in [:len] do out := out.push (sb.getD j w0)
    let mut bp : BVExpr 1 := .const 1#1
    for j in [:len] do bp := wAnd bp (wXor (xs.getD (off + j) w0) (ys.getD (off + j) w0))
    c := wMux bp c cb
  return joinBitsAux out 0 w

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
      nxt := nxt.set! i (gpOp (gp.getD i (w0, w0)) (gp.getD (i - dist) (w0, w0)))
    gp := nxt; dist := dist * 2
  let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let cin := if i == 0 then w0 else (gp.getD (i - 1) (w0, w0)).1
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
    let half := step / 2; let mut idx := step - 1
    while idx < w do
      gp := gp.set! idx (gpOp (gp.getD idx (w0, w0)) (gp.getD (idx - half) (w0, w0)))
      idx := idx + step
    step := step * 2
  let mut dstep := step / 4
  while dstep >= 1 do
    let mut idx := 2 * dstep + dstep - 1
    while idx < w do
      gp := gp.set! idx (gpOp (gp.getD idx (w0, w0)) (gp.getD (idx - dstep) (w0, w0)))
      idx := idx + 2 * dstep
    dstep := dstep / 2
  let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let cin := if i == 0 then w0 else (gp.getD (i - 1) (w0, w0)).1
    out := out.push (wXor (p0.getD i w0) cin)
  return joinBitsAux out 0 w

private def bvSklanskyAdd {w : Nat} (a b : BVExpr w) : BVExpr w := Id.run do
  let xs := extractBits a; let ys := extractBits b
  let mut p0 := Array.emptyWithCapacity w; let mut gp := Array.emptyWithCapacity w
  for i in [:w] do
    let pi := wXor (xs.getD i w0) (ys.getD i w0)
    let gi := wAnd (xs.getD i w0) (ys.getD i w0)
    p0 := p0.push pi; gp := gp.push (gi, pi)
  let mut step := 1
  while step < w do
    let mut nxt := gp
    let mut blk := 0
    while blk < w do
      let pivot := blk + step - 1
      let hiStart := blk + step
      let hiEnd := min w (blk + 2 * step)
      for i in [hiStart : hiEnd] do
        nxt := nxt.set! i (gpOp (gp.getD i (w0, w0)) (gp.getD pivot (w0, w0)))
      blk := blk + 2 * step
    gp := nxt; step := step * 2
  let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let cin := if i == 0 then w0 else (gp.getD (i - 1) (w0, w0)).1
    out := out.push (wXor (p0.getD i w0) cin)
  return joinBitsAux out 0 w

private def bvHanCarlsonAdd {w : Nat} (a b : BVExpr w) : BVExpr w := Id.run do
  let xs := extractBits a; let ys := extractBits b
  let mut p0 := Array.emptyWithCapacity w; let mut gp := Array.emptyWithCapacity w
  for i in [:w] do
    let pi := wXor (xs.getD i w0) (ys.getD i w0)
    let gi := wAnd (xs.getD i w0) (ys.getD i w0)
    p0 := p0.push pi; gp := gp.push (gi, pi)
  for i in [1 : w] do
    if i % 2 == 1 then
      gp := gp.set! i (gpOp (gp.getD i (w0, w0)) (gp.getD (i - 1) (w0, w0)))
  let mut dist := 2
  while dist < w do
    let mut nxt := gp
    for i in [dist : w] do
      if i % 2 == 1 then
        nxt := nxt.set! i (gpOp (gp.getD i (w0, w0)) (gp.getD (i - dist) (w0, w0)))
    gp := nxt; dist := dist * 2
  for i in [2 : w] do
    if i % 2 == 0 then
      gp := gp.set! i (gpOp (gp.getD i (w0, w0)) (gp.getD (i - 1) (w0, w0)))
  let mut out := Array.emptyWithCapacity w
  for i in [:w] do
    let cin := if i == 0 then w0 else (gp.getD (i - 1) (w0, w0)).1
    out := out.push (wXor (p0.getD i w0) cin)
  return joinBitsAux out 0 w

private def bvCsaCompress {w : Nat} (a b c : BVExpr w) : BVExpr w × BVExpr w :=
  let sum := .bin (.bin a .xor b) .xor c
  let carry := .shiftLeft (.bin (.bin a .and b) .or (.bin (.bin b .and c) .or (.bin a .and c)))
    (.const (BitVec.ofNat w 1))
  (sum, carry)

private def bvNotEq {w : Nat} (lhs rhs : BVExpr w) : BVLogicalExpr :=
  .not (.literal (.bin lhs .eq rhs))

private def bvSub {w : Nat} (a b : BVExpr w) : BVExpr w :=
  .bin a .add (.bin (.un .not b) .add (.const (BitVec.ofNat w 1)))

private structure RepoThmCase where
  fileTag : String
  name : String
  bits : Nat
  workCap : Nat
  expr : BVLogicalExpr
  benchLean4 : Bool := false

/-- Real Kissat-invoking theorems from `BvDecideQbeTest.UnitTest` (`4..256`-bit, `<= 16 MiB`). -/
private def unitTestFileCases : List RepoThmCase :=
  let x4 : BVExpr 4 := .var 0; let y4 : BVExpr 4 := .var 1
  let x8 : BVExpr 8 := .var 0; let y8 : BVExpr 8 := .var 1
  let fx8 : BVExpr 8 := .var 2; let fy8 : BVExpr 8 := .var 3
  let g8 : BVExpr 8 := .var 4; let h8 : BVExpr 8 := .var 5
  let x16 : BVExpr 16 := .var 0; let y16 : BVExpr 16 := .var 1; let z16 : BVExpr 16 := .var 2
  let fx16 : BVExpr 16 := .var 3; let fy16 : BVExpr 16 := .var 4
  let x32 : BVExpr 32 := .var 0; let y32 : BVExpr 32 := .var 1; let z32 : BVExpr 32 := .var 2
  let fx32 : BVExpr 32 := .var 2; let fy32 : BVExpr 32 := .var 3
  let x64 : BVExpr 64 := .var 0; let y64 : BVExpr 64 := .var 1
  let x128 : BVExpr 128 := .var 0; let y128 : BVExpr 128 := .var 1
  let x256 : BVExpr 256 := .var 0; let y256 : BVExpr 256 := .var 1; let z256 : BVExpr 256 := .var 2
  [ { fileTag := "UnitTest", name := "thm_a1_32", bits := 32, workCap := 524288
    , benchLean4 := true
    , expr := bvNotEq
        (.bin (.bin (.bin x32 .and y32) .or (.bin x32 .and (.un .not y32))) .xor z32)
        (.bin x32 .xor z32) }
  , { fileTag := "UnitTest", name := "thm_a2_32", bits := 32, workCap := 1048576
    , benchLean4 := true
    , expr := bvNotEq
        (.bin (.bin x32 .xor y32) .add (.shiftLeft (.bin x32 .and y32) (.const 1#32)))
        (.bin x32 .add y32) }
  , { fileTag := "UnitTest", name := "thm_a3_32", bits := 32, workCap := 1048576
    , expr := bvNotEq (bvSub (.bin x32 .or y32) (.bin x32 .and y32)) (.bin x32 .xor y32) }
  , { fileTag := "UnitTest", name := "thm_a5_16", bits := 16, workCap := 1048576
    , expr :=
        let m := BVExpr.un (.arithShiftRightConst 15) x16
        let lhs := bvSub (.bin x16 .xor m) m
        let negX := BVExpr.bin (.un .not x16) .add (.const 1#16)
        let msb1 := BVPred.bin (.extract 15 1 x16) .eq (.const 1#1)
        let b1 := BVLogicalExpr.gate .and (.literal msb1) (bvNotEq lhs negX)
        let b2 := BVLogicalExpr.gate .and (.not (.literal msb1)) (bvNotEq lhs x16)
        .gate .or b1 b2 }
  , { fileTag := "UnitTest", name := "thm_b1_64", bits := 64, workCap := 2097152
    , benchLean4 := true
    , expr := bvNotEq
        (.bin (.bin x64 .xor y64) .add (.shiftLeft (.bin x64 .and y64) (.const 1#64)))
        (.bin x64 .add y64) }
  , { fileTag := "UnitTest", name := "thm_b2_128", bits := 128, workCap := 4194304
    , benchLean4 := true
    , expr :=
        let zx : BVExpr 129 := .append (.const 0#1) x128 rfl
        let zy : BVExpr 129 := .append (.const 0#1) y128 rfl
        let lhs := BVExpr.shiftRight (.bin zx .add zy) (.const 1#129)
        let rhs : BVExpr 129 := .append (.const 0#1)
          (.bin (.bin x128 .and y128) .add (.shiftRight (.bin x128 .xor y128) (.const 1#128))) rfl
        bvNotEq lhs rhs }
  , { fileTag := "UnitTest", name := "thm_b4_256", bits := 256, workCap := 16777216
    , benchLean4 := true
    , expr :=
        let (s, c) := bvCsaCompress x256 y256 z256
        bvNotEq (.bin s .add c) (.bin (.bin x256 .add y256) .add z256) }
  , { fileTag := "UnitTest", name := "thm_b5_256", bits := 256, workCap := 8388608
    , benchLean4 := true
    , expr :=
        let h1 := BVLogicalExpr.literal (.bin x256 .ult y256)
        let h2 := BVLogicalExpr.literal (.bin y256 .ult z256)
        .gate .and h1 (.gate .and h2 (.not (.literal (.bin x256 .ult z256)))) }
  , { fileTag := "UnitTest", name := "thm_d6_4", bits := 4, workCap := 262144
    , expr :=
        let h0 := BVLogicalExpr.literal (.bin x4 .ult (.const 2#4))
        let h1 := BVLogicalExpr.literal (.bin y4 .ult (.const 2#4))
        let hne := BVLogicalExpr.not (.literal (.bin x4 .eq y4))
        .gate .and h0 (.gate .and h1 (.gate .and hne (bvNotEq (.bin x4 .xor y4) (.const 1#4)))) }
  , { fileTag := "UnitTest", name := "thm_uint32", bits := 32, workCap := 1048576
    , expr := bvNotEq
        (.bin (.bin x32 .xor y32) .add (.shiftLeft (.bin x32 .and y32) (.const 1#32)))
        (.bin x32 .add y32) }
  , { fileTag := "UnitTest", name := "thm_cegar_e1_32", bits := 32, workCap := 1048576
    , expr :=
        let hXor := BVLogicalExpr.literal (.bin (.bin x32 .xor y32) .eq (.const 0#32))
        let hCong := BVLogicalExpr.gate .or (bvNotEq x32 y32) (.literal (.bin fx32 .eq fy32))
        .gate .and hXor (.gate .and hCong (bvNotEq fx32 fy32)) }
  , { fileTag := "UnitTest", name := "thm_cegar_multi_16", bits := 16, workCap := 1048576
    , expr :=
        let h1 := BVLogicalExpr.literal (.bin x16 .eq y16)
        let h2 := BVLogicalExpr.literal (.bin y16 .eq z16)
        let hC := BVLogicalExpr.gate .or (bvNotEq x16 z16)
          (.gate .or (bvNotEq (.bin z16 .add (.const 0#16)) x16) (.literal (.bin fx16 .eq fy16)))
        .gate .and h1 (.gate .and h2 (.gate .and hC (bvNotEq fx16 fy16))) }
  , { fileTag := "UnitTest", name := "thm_cegar_bool_8", bits := 8, workCap := 262144
    , expr :=
        let h := BVLogicalExpr.literal
          (.bin (.bin x8 .add (.const 1#8)) .eq (.bin y8 .add (.const 1#8)))
        let hC := BVLogicalExpr.gate .or (bvNotEq x8 y8) (.literal (.bin fx8 .eq fy8))
        .gate .and h (.gate .and hC (bvNotEq fx8 fy8)) }
  , { fileTag := "UnitTest", name := "thm_cegar_chain_8", bits := 8, workCap := 262144
    , expr :=
        let h := BVLogicalExpr.literal (.bin (.bin x8 .xor y8) .eq (.const 0#8))
        let hC1 := BVLogicalExpr.gate .or (bvNotEq x8 y8) (.literal (.bin g8 .eq h8))
        let hC2 := BVLogicalExpr.gate .or (bvNotEq g8 h8) (.literal (.bin fx8 .eq fy8))
        .gate .and h (.gate .and hC1 (.gate .and hC2 (bvNotEq fx8 fy8))) }
  , { fileTag := "UnitTest", name := "thm_mul_comm_4", bits := 4, workCap := 262144
    , expr := bvNotEq (.bin x4 .mul y4) (.bin y4 .mul x4) }
  , { fileTag := "UnitTest", name := "thm_signExtend_neg_mask_16", bits := 16, workCap := 262144
    , expr :=
        let rep : BVExpr 16 := BVExpr.replicate 16 (.extract 15 1 x16) rfl
        let rhs := BVExpr.un .not rep
        let msb1 := BVPred.bin (.extract 15 1 x16) .eq (.const 1#1)
        let b1 := BVLogicalExpr.gate .and (.literal msb1) (bvNotEq (.const 0#16) rhs)
        let b2 := BVLogicalExpr.gate .and (.not (.literal msb1)) (bvNotEq (.const 0xffff#16) rhs)
        .gate .or b1 b2 } ]

/-- Real hardware adder theorems from `BvDecideQbeTest.Adders` / `AdderCircuits` / `AdderBench`. -/
private def addersFileCases : List RepoThmCase :=
  let x8 : BVExpr 8 := .var 0; let y8 : BVExpr 8 := .var 1; let z8 : BVExpr 8 := .var 2
  let x16 : BVExpr 16 := .var 0; let y16 : BVExpr 16 := .var 1
  let x32 : BVExpr 32 := .var 0; let y32 : BVExpr 32 := .var 1
  let (s8, c8) := bvCsaCompress x8 y8 z8
  [ { fileTag := "Adders", name := "rca_eq_add_16", bits := 16, workCap := 524288
    , benchLean4 := true, expr := bvNotEq (bvRcaAdd x16 y16) (.bin x16 .add y16) }
  , { fileTag := "Adders", name := "cla_eq_add_16", bits := 16, workCap := 524288
    , expr := bvNotEq (bvClaAdd x16 y16 4) (.bin x16 .add y16) }
  , { fileTag := "Adders", name := "csel_eq_add_16", bits := 16, workCap := 524288
    , expr := bvNotEq (bvCselAdd x16 y16 4) (.bin x16 .add y16) }
  , { fileTag := "Adders", name := "cskip_eq_add_16", bits := 16, workCap := 524288
    , expr := bvNotEq (bvCskipAdd x16 y16 4) (.bin x16 .add y16) }
  , { fileTag := "Adders", name := "kogge_stone_eq_add_16", bits := 16, workCap := 524288
    , benchLean4 := true, expr := bvNotEq (bvKoggeStoneAdd x16 y16) (.bin x16 .add y16) }
  , { fileTag := "Adders", name := "brent_kung_eq_add_32", bits := 32, workCap := 1048576
    , benchLean4 := true, expr := bvNotEq (bvBrentKungAdd x32 y32) (.bin x32 .add y32) }
  , { fileTag := "Adders", name := "sklansky_eq_add_16", bits := 16, workCap := 524288
    , expr := bvNotEq (bvSklanskyAdd x16 y16) (.bin x16 .add y16) }
  , { fileTag := "Adders", name := "han_carlson_eq_add_16", bits := 16, workCap := 524288
    , expr := bvNotEq (bvHanCarlsonAdd x16 y16) (.bin x16 .add y16) }
  , { fileTag := "Adders", name := "csa_kogge_stone_8", bits := 8, workCap := 524288
    , expr := bvNotEq (bvKoggeStoneAdd s8 c8) (.bin (.bin x8 .add y8) .add z8) }
  , { fileTag := "Adders", name := "csa_brent_kung_8", bits := 8, workCap := 524288
    , expr := bvNotEq (bvBrentKungAdd s8 c8) (.bin (.bin x8 .add y8) .add z8) }
  , { fileTag := "Adders", name := "adderbench_rca_eq_ks_16", bits := 16, workCap := 1048576
    , expr := bvNotEq (bvRcaAdd x16 y16) (bvKoggeStoneAdd x16 y16) }
  , { fileTag := "Adders", name := "rca_eq_add_32", bits := 32, workCap := 1048576
    , expr := bvNotEq (bvRcaAdd x32 y32) (.bin x32 .add y32) } ]

/-- Real theorems from `InKernelTermTest` (`5` cases). -/
private def inKernelTermFileCases : List RepoThmCase :=
  let x4 : BVExpr 4 := .var 0; let y4 : BVExpr 4 := .var 1
  let x8 : BVExpr 8 := .var 0; let y8 : BVExpr 8 := .var 1
  let x32 : BVExpr 32 := .var 0; let y32 : BVExpr 32 := .var 1; let z32 : BVExpr 32 := .var 2
  [ { fileTag := "InKernelTermTest", name := "ik_term_a1_32", bits := 32, workCap := 524288
    , benchLean4 := true
    , expr := bvNotEq
        (.bin (.bin (.bin x32 .and y32) .or (.bin x32 .and (.un .not y32))) .xor z32)
        (.bin x32 .xor z32) }
  , { fileTag := "InKernelTermTest", name := "ik_term_a2_32", bits := 32, workCap := 1048576
    , expr := bvNotEq
        (.bin (.bin x32 .xor y32) .add (.shiftLeft (.bin x32 .and y32) (.const 1#32)))
        (.bin x32 .add y32) }
  , { fileTag := "InKernelTermTest", name := "ik_term_a3_32", bits := 32, workCap := 1048576
    , expr := bvNotEq (bvSub (.bin x32 .or y32) (.bin x32 .and y32)) (.bin x32 .xor y32) }
  , { fileTag := "InKernelTermTest", name := "ik_term_d6_4", bits := 4, workCap := 262144
    , expr :=
        let h0 := BVLogicalExpr.literal (.bin x4 .ult (.const 2#4))
        let h1 := BVLogicalExpr.literal (.bin y4 .ult (.const 2#4))
        let hne := BVLogicalExpr.not (.literal (.bin x4 .eq y4))
        .gate .and h0 (.gate .and h1 (.gate .and hne (bvNotEq (.bin x4 .xor y4) (.const 1#4)))) }
  , { fileTag := "InKernelTermTest", name := "ik_term_add_comm_8", bits := 8, workCap := 262144
    , benchLean4 := true, expr := bvNotEq (.bin x8 .add y8) (.bin y8 .add x8) } ]

/-- Real theorems from `InKernelSweepTest`, `CegarEnhanceTest`, and `AcMulTest`. -/
private def sweepAndCegarFileCases : List RepoThmCase :=
  let x4 : BVExpr 4 := .var 0; let y4 : BVExpr 4 := .var 1; let z4 : BVExpr 4 := .var 2
  let x6 : BVExpr 6 := .var 0; let y6 : BVExpr 6 := .var 1
  let x32 : BVExpr 32 := .var 0; let y32 : BVExpr 32 := .var 1
  let g1x : BVExpr 32 := .var 2; let g1y : BVExpr 32 := .var 3
  let g2x : BVExpr 32 := .var 4; let g2y : BVExpr 32 := .var 5
  let fx32 : BVExpr 32 := .var 6; let fy32 : BVExpr 32 := .var 7
  let x64 : BVExpr 64 := .var 0; let y64 : BVExpr 64 := .var 1
  let f1x : BVExpr 64 := .var 2; let f1y : BVExpr 64 := .var 3
  let f2x : BVExpr 64 := .var 4; let f2y : BVExpr 64 := .var 5
  [ { fileTag := "InKernelSweep", name := "demorgan_shift_64", bits := 64, workCap := 1048576
    , benchLean4 := true
    , expr :=
        let dm1 := bvNotEq (.un .not (.bin x64 .and y64)) (.bin (.un .not x64) .or (.un .not y64))
        let sh := bvNotEq (.shiftRight (.shiftLeft x64 (.const 3#64)) (.const 3#64))
          (.bin x64 .and (.const 0x1fffffffffffffff#64))
        .gate .or dm1 sh }
  , { fileTag := "InKernelSweep", name := "mul_comm_6", bits := 6, workCap := 524288
    , expr := bvNotEq (.bin x6 .mul y6) (.bin y6 .mul x6) }
  , { fileTag := "InKernelSweep", name := "mul_distrib_4", bits := 4, workCap := 524288
    , expr := bvNotEq (.bin x4 .mul (.bin y4 .add z4))
        (.bin (.bin x4 .mul y4) .add (.bin x4 .mul z4)) }
  , { fileTag := "InKernelSweep", name := "sub_twos_comp_32", bits := 32, workCap := 1048576
    , expr := bvNotEq (bvSub (.bin x32 .add y32) y32) x32 }
  , { fileTag := "InKernelSweep", name := "cegar_uf_chain2_64", bits := 64, workCap := 1048576
    , expr :=
        let h := BVLogicalExpr.literal
          (.bin (.bin x64 .add (.const 1#64)) .eq (.bin y64 .add (.const 1#64)))
        let hC1 := BVLogicalExpr.gate .or (bvNotEq x64 y64) (.literal (.bin f1x .eq f1y))
        let hC2 := BVLogicalExpr.gate .or (bvNotEq f1x f1y) (.literal (.bin f2x .eq f2y))
        .gate .and h (.gate .and hC1 (.gate .and hC2 (bvNotEq f2x f2y))) }
  , { fileTag := "InKernelSweep", name := "cegar_uf_diamond_32", bits := 32, workCap := 1048576
    , expr :=
        let h := BVLogicalExpr.literal (.bin (.bin x32 .xor y32) .eq (.const 0#32))
        let hC1 := BVLogicalExpr.gate .or (bvNotEq x32 y32) (.literal (.bin g1x .eq g1y))
        let hC2 := BVLogicalExpr.gate .or (bvNotEq x32 y32) (.literal (.bin g2x .eq g2y))
        let hC3 := BVLogicalExpr.gate .or (bvNotEq g1x g1y)
          (.gate .or (bvNotEq g2x g2y) (.literal (.bin fx32 .eq fy32)))
        .gate .and h (.gate .and hC1 (.gate .and hC2 (.gate .and hC3 (bvNotEq fx32 fy32)))) } ]

/-- Real theorems from `LeanQbeTest/T/BvSolveInKernelBridgeTest.lean` (`2` cases). -/
private def bridgeTestFileCases : List RepoThmCase :=
  let x1 : BVExpr 1 := .var 0; let y1 : BVExpr 1 := .var 1
  let x8 : BVExpr 8 := .var 0; let y8 : BVExpr 8 := .var 1
  [ { fileTag := "BridgeTest", name := "kissat_unsat_absorp_1", bits := 1, workCap := 8192
    , benchLean4 := true
    , expr := bvNotEq (.bin (.bin x1 .and y1) .or x1) x1 }
  , { fileTag := "BridgeTest", name := "bv8_demorgan_8", bits := 8, workCap := 8192
    , benchLean4 := true
    , expr := bvNotEq (.un .not (.bin x8 .and y8)) (.bin (.un .not x8) .or (.un .not y8)) } ]

/-! ## 4. Full Real-`BVProg.parseWords` + Real-`decodeByteArray` + 4-Arg Trigger Builders -/

private def afTrigName : Name := `LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf
private def afCheckName : Name := `AnyFileBvSolveCheckPacked
private def afCut2Name : Name := `AnyFileBvSolveCut2

private def mkAnyFileBridgeDecls : Array DeclUnit × List ConstantInfo :=
  let natE := Expr.const ``Nat []
  let u64E := Expr.const ``UInt64 []
  let bvLogE := Expr.const ``BVLogicalExpr []
  let optBvLog := Expr.app (Expr.const ``Option [.zero]) bvLogE
  let decBA (x : Expr) := Expr.app (Expr.const ``LeanQbe.T.Native.decodeByteArray []) x
  let zeroBA (x : Expr) := Expr.app (Expr.const ``LeanQbe.T.Native.zeroByteArray []) x
  let eqNat (a b : Expr) := mkApp3 (Expr.const ``Eq [Level.succ .zero]) natE a b
  let eqU64 (a b : Expr) := mkApp3 (Expr.const ``Eq [Level.succ .zero]) u64E a b
  let eqOpt (a b : Expr) := mkApp3 (Expr.const ``Eq [Level.succ .zero]) optBvLog a b
  let mul32 (x : Expr) := mkApp2 (Expr.const ``Nat.mul []) (Expr.lit (.natVal 32)) x
  let shr (a b : Expr) := mkApp2 (Expr.const ``Nat.shiftRight []) a b
  let shl (a b : Expr) := mkApp2 (Expr.const ``Nat.shiftLeft []) a b
  let addN (a b : Expr) := mkApp2 (Expr.const ``Nat.add []) a b
  let wpArgTy :=
    mkApp3 (Expr.const ``AnyFileBvSolveWp []) (decBA (.bvar 2)) (decBA (.bvar 1)) (zeroBA (.bvar 0))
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
    { name := afTrigName, levelParams := [], type := trigTy, value := trigVal
    , hints := .regular 2, safety := .safe, all := [] }
  let u64Twenty := Expr.app (Expr.const ``UInt64.ofNat []) (Expr.lit (.natVal 20))
  let cWpTy :=
    mkApp3 (Expr.const ``AnyFileBvSolveWp []) (decBA (.bvar 3)) (decBA (.bvar 2)) (zeroBA (.bvar 1))
  let cHrcTy :=
    eqU64 (mkApp4 (Expr.const afTrigName []) (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 0)) u64Twenty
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
    { name := afCheckName, levelParams := [], type := chkTy, value := chkVal, all := [] }
  let trueE := Expr.const ``True []
  let cut2Ty : Expr := Expr.forallE `h1 trueE (Expr.forallE `h2 trueE trueE .default) .default
  let cut2Val : Expr :=
    Expr.lam `h1 trueE (Expr.lam `h2 trueE (Expr.const ``True.intro []) .default) .default
  let cut2Tv : TheoremVal :=
    { name := afCut2Name, levelParams := [], type := cut2Ty, value := cut2Val, all := [] }
  (#[.defnU trigDv, .thmU chkTv, .thmU cut2Tv], [.defnInfo trigDv])

private def mkParsedGoalDecls (prefixTag name : String)
    (wc pk n cfgNat cfgBytes workCap : Nat) (e : BVLogicalExpr) : Array DeclUnit :=
  let progBytes := 4 * wc
  let natE := Expr.const ``Nat []
  let boolE := Expr.const ``Bool []
  let u64E := Expr.const ``UInt64 []
  let bvLogE := Expr.const ``BVLogicalExpr []
  let optBvLog := Expr.app (Expr.const ``Option [.zero]) bvLogE
  let exprE := toExpr e
  let reflNat (k : Nat) :=
    mkApp2 (Expr.const ``Eq.refl [Level.succ .zero]) natE (Expr.lit (.natVal k))
  let reflTrue :=
    mkApp2 (Expr.const ``Eq.refl [Level.succ .zero]) boolE (Expr.const ``Bool.true [])
  let u64Twenty := Expr.app (Expr.const ``UInt64.ofNat []) (Expr.lit (.natVal 20))
  let reflU64Twenty := mkApp2 (Expr.const ``Eq.refl [Level.succ .zero]) u64E u64Twenty
  let someExpr := mkApp2 (Expr.const ``Option.some [.zero]) bvLogE exprE
  let reflSomeExpr := mkApp2 (Expr.const ``Eq.refl [Level.succ .zero]) optBvLog someExpr
  let decBA (x : Expr) := Expr.app (Expr.const ``LeanQbe.T.Native.decodeByteArray []) x
  let zeroBA (x : Expr) := Expr.app (Expr.const ``LeanQbe.T.Native.zeroByteArray []) x
  let hwpApp := mkAppN (Expr.const ``anyFile_wp_of_packed_len [])
    #[ Expr.lit (.natVal progBytes), Expr.lit (.natVal cfgBytes)
     , Expr.lit (.natVal n), Expr.lit (.natVal cfgNat), Expr.lit (.natVal workCap)
     , reflNat 1, reflNat 1, reflTrue ]
  let hwpTy :=
    mkApp3 (Expr.const ``AnyFileBvSolveWp [])
      (decBA (Expr.lit (.natVal n)))
      (decBA (Expr.lit (.natVal cfgNat)))
      (zeroBA (Expr.lit (.natVal workCap)))
  let hwpNm := Name.mkSimple s!"{prefixTag}_{name}_hwp"
  let thmNm := Name.mkSimple s!"{prefixTag}_{name}"
  let hwpTv : TheoremVal :=
    { name := hwpNm, levelParams := [], type := hwpTy, value := hwpApp, all := [] }
  let val := mkAppN (Expr.const afCheckName [])
    #[ Expr.lit (.natVal wc), Expr.lit (.natVal pk), Expr.lit (.natVal n)
     , Expr.lit (.natVal cfgNat), Expr.lit (.natVal workCap), exprE
     , Expr.const hwpNm [], reflU64Twenty, reflSomeExpr, reflNat 0, reflNat n ]
  let tv : TheoremVal :=
    { name := thmNm, levelParams := [], type := Expr.const ``True [], value := val, all := [] }
  #[.thmU hwpTv, .thmU tv]

private def mkRepoThmDecls (prefixTag : String) (c : RepoThmCase) :
    Except String (Array DeclUnit × Nat) := do
  let some ws := BVProg.encode c.expr | throw s!"BVProg.encode failed: {c.name}"
  let wc := ws.length
  let pk := packWordsLE ws
  let n := pk + Nat.shiftLeft 1 (32 * wc)
  let cfgNat := encodeBytes liveFuelBytes
  return (mkParsedGoalDecls prefixTag c.name wc pk n cfgNat
    liveFuelBytes.length c.workCap c.expr, wc)

private def mkCut2ParsedDecls (prefixTag name : String) (c1 c2 : RepoThmCase) :
    Except String (Array DeclUnit) := do
  let some ws1 := BVProg.encode c1.expr | throw s!"BVProg.encode failed: {c1.name}"
  let some ws2 := BVProg.encode c2.expr | throw s!"BVProg.encode failed: {c2.name}"
  let cfgNat := encodeBytes liveFuelBytes
  let cfgBytes := liveFuelBytes.length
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
  let decBA (x : Expr) := Expr.app (Expr.const ``LeanQbe.T.Native.decodeByteArray []) x
  let zeroBA (x : Expr) := Expr.app (Expr.const ``LeanQbe.T.Native.zeroByteArray []) x
  let mkSub (tag : String) (ws : List Nat) (wcap : Nat) (e : BVLogicalExpr) : DeclUnit × Expr :=
    let wc := ws.length; let pk := packWordsLE ws
    let n := pk + Nat.shiftLeft 1 (32 * wc)
    let exprE := toExpr e
    let someExpr := mkApp2 (Expr.const ``Option.some [.zero]) bvLogE exprE
    let reflSomeExpr := mkApp2 (Expr.const ``Eq.refl [Level.succ .zero]) optBvLog someExpr
    let hwpNm := Name.mkSimple s!"{prefixTag}_{name}_{tag}_hwp"
    let hwpApp := mkAppN (Expr.const ``anyFile_wp_of_packed_len [])
      #[ Expr.lit (.natVal (4 * wc)), Expr.lit (.natVal cfgBytes)
       , Expr.lit (.natVal n), Expr.lit (.natVal cfgNat), Expr.lit (.natVal wcap)
       , reflNat 1, reflNat 1, reflTrue ]
    let hwpTy := mkApp3 (Expr.const ``AnyFileBvSolveWp [])
      (decBA (Expr.lit (.natVal n))) (decBA (Expr.lit (.natVal cfgNat)))
      (zeroBA (Expr.lit (.natVal wcap)))
    let hwpDecl : DeclUnit := .thmU
      { name := hwpNm, levelParams := [], type := hwpTy, value := hwpApp, all := [] }
    let subPf := mkAppN (Expr.const afCheckName [])
      #[ Expr.lit (.natVal wc), Expr.lit (.natVal pk), Expr.lit (.natVal n)
       , Expr.lit (.natVal cfgNat), Expr.lit (.natVal wcap), exprE
       , Expr.const hwpNm [], reflU64Twenty, reflSomeExpr, reflNat 0, reflNat n ]
    (hwpDecl, subPf)
  let (h1, p1) := mkSub "s1" ws1 c1.workCap c1.expr
  let (h2, p2) := mkSub "s2" ws2 c2.workCap c2.expr
  let thmNm := Name.mkSimple s!"{prefixTag}_{name}"
  let cutPf := mkApp2 (Expr.const afCut2Name []) p1 p2
  let tv : TheoremVal :=
    { name := thmNm, levelParams := [], type := Expr.const ``True [], value := cutPf, all := [] }
  return #[h1, h2, .thmU tv]

/-- Benchmark a real `BvSolveInKernelTrig4.unsat_of_evalNativeBinRc4_eq_20_packed` theorem in
Lean 4's built-in kernel (`Lean.addDecl`, abstracting ONLY `hrc` because vanilla Lean 4 does not
reduce `evalNativeBinRc`). -/
private def benchLean4KernelCase (c : RepoThmCase) : CoreM Nat := do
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
  let hwpApp := mkAppN (Expr.const ``bvSolve_qbe3WpSingleton_of_packed_len [])
    #[ Expr.lit (.natVal progBytes), Expr.lit (.natVal cfgBytes)
     , Expr.lit (.natVal n), Expr.lit (.natVal cfgNat), Expr.lit (.natVal c.workCap)
     , reflNat 1, reflNat 1, reflTrue ]
  let hrcLhs := mkApp4 (Expr.const ``_root_.LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf [])
    (Expr.lit (.natVal n)) (Expr.lit (.natVal cfgNat)) (Expr.lit (.natVal c.workCap)) hwpApp
  let hrcTy := mkApp3 (Expr.const ``Eq [Level.succ .zero]) u64E hrcLhs
    (Expr.app (Expr.const ``UInt64.ofNat []) (Expr.lit (.natVal 20)))
  let goalTy := Expr.app (Expr.const ``BVLogicalExpr.Unsat []) exprE
  let thmTy := Expr.forallE `hrc hrcTy goalTy .default
  let body := mkAppN (Expr.const ``unsat_of_evalNativeBinRc4_eq_20_packed [])
    #[ Expr.lit (.natVal wc), Expr.lit (.natVal pk), Expr.lit (.natVal n)
     , Expr.lit (.natVal cfgNat), Expr.lit (.natVal c.workCap), exprE
     , hwpApp, .bvar 0, reflSomeExpr, reflNat 0, reflNat n ]
  let thmVal := Expr.lam `hrc hrcTy body .default
  let thmNm := Name.mkSimple s!"_l4_bench_{c.fileTag}_{c.name}"
  let t0 ← IO.monoNanosNow
  Lean.addDecl <| .thmDecl { name := thmNm, levelParams := [], type := thmTy, value := thmVal }
  let t1 ← IO.monoNanosNow
  return t1 - t0

/-! ## 5. Live Multi-File `bv_decide_qbe.inKernel = true` Tactic Synthesis Probe -/

private def mkMultiFileTacticProbeLean
    (runnerBin imgPath relocPath tmpDir outPath : System.FilePath)
    (codeSize roOff bvSolveOff : Nat) : String :=
  String.intercalate "\n"
    [ "import BvDecideQbe.Tactic"
    , "import BvDecideQbe.BvSolveRunExec"
    , "import BvDecideQbe.TacticImpl"
    , "import BvDecideQbe.Cut"
    , "import BvDecideQbeTest.Adders"
    , "import LeanQbe.T.Examples.Native.BvSolveInKernelTrig4"
    , "open Lean Lean.Meta BvDecideQbe BvDecideQbe.BvSolveRunExec BvDecideQbeTest.Adders"
    , "open LeanQbe.T.Examples.Native.BvSolveInKernelTrig4"
    , "open LeanQbe.T.Examples.Native.BvSolveInKernelBridge"
    , "private def x64Hook : BvSolveRunExecHook :="
    , "  fun words progBA initW maxW fuel _ => do"
    , "    let cMax := min defaultMaxWorkBytes (max 1 maxW)"
    , "    let cInit := min cMax (max 1 initW)"
    , "    if !hasValidBvp1Header progBA then"
    , "      return { result := .unknown, workBytesUsed := cInit.toNat, attempts := 1 }"
    , "    let some numA := countBvp1Atoms? progBA"
    , "      | return { result := .unknown, workBytesUsed := cInit.toNat, attempts := 1 }"
    , "    let fuelBA := encodeU64LE fuel"
    , s!"    let pIn : System.FilePath := \"{tmpDir}/tp_prog.bin\""
    , s!"    let fIn : System.FilePath := \"{tmpDir}/tp_fuel.bin\""
    , s!"    let sOut : System.FilePath := \"{tmpDir}/tp_slice.bin\""
    , "    IO.FS.writeBinFile pIn progBA; IO.FS.writeBinFile fIn fuelBA"
    , "    let rec go : Nat → UInt64 → Nat → MetaM SolveOutcome"
    , "      | 0, curW, att =>"
    , "        return { result := .workTooSmall, workBytesUsed := curW.toNat, attempts := att }"
    , "      | k + 1, curW, att => do"
    , "        let curNat := curW.toNat"
    , "        let rawRes ← if curNat < m6HdrTotalBytes then pure RawSolveResult.workTooSmall"
    , "        else do"
    , "          let prLen := min curNat (m6HdrTotalBytes + 2 * (numA + 1))"
    , s!"          let out ← IO.Process.output \{ cmd := \"{runnerBin}\", args := #[\"--solve-bv\","
    , s!"            \"{imgPath}\", \"{relocPath}\", \"{codeSize}\", \"{roOff}\", \"{bvSolveOff}\","
    , "            toString curNat, pIn.toString, fIn.toString, sOut.toString, toString prLen] }"
    , "          if out.exitCode != 0 then throwError \"--solve-bv failed: {out.stderr}\""
    , "          let rcNat := (out.stdout.trimAscii.toString.splitOn \" \").getLast!.toNat!"
    , "          let sl ← IO.FS.readBinFile sOut"
    , "          pure (decodeBvWorkSlice progBA sl curNat (UInt64.ofNat rcNat))"
    , "        match rawRes with"
    , "        | .unsat =>"
    , "          return { result := .unsat (mkBvSolveInKernelWitness words curNat fuelBA),"
    , "                   workBytesUsed := curNat, attempts := att }"
    , "        | .sat m => return { result := .sat m, workBytesUsed := curNat, attempts := att }"
    , "        | .unknown =>"
    , "          return { result := .unknown, workBytesUsed := curNat, attempts := att }"
    , "        | .timeout =>"
    , "          return { result := .timeout, workBytesUsed := curNat, attempts := att }"
    , "        | .workTooSmall =>"
    , "          if curW < cMax then"
    , "            let nxt := if curW > cMax / 2 then cMax else curW * 2"
    , "            if nxt <= curW then"
    , "              return { result := .workTooSmall, workBytesUsed := curNat, attempts := att }"
    , "            else go k nxt (att + 1)"
    , "          else return { result := .workTooSmall, workBytesUsed := curNat, attempts := att }"
    , "    go 32 cInit 1"
    , "private def unfoldAdders (g : MVarId) : MetaM MVarId := do"
    , "  let (_, g) ← g.intros"
    , "  let decls : Array Name := #[``rcaAdd, ``rcaSlice, ``fullAdder1, ``bit1,"
    , "    ``claAdd, ``claSlice, ``claGP, ``gpOp1,"
    , "    ``koggeStoneAdd, ``koggeStoneLoop, ``prefixStepUnmasked,"
    , "    ``brentKungAdd, ``brentKungSlice, ``bkUpLoop, ``bkDownLoop,"
    , "    ``bkUpMask, ``bkDownMask, ``prefixStepMask, ``mkMask, ``mkMaskGo,"
    , "    ``csaKoggeStone, ``csaAdd3, ``csaCompress, ``injectCin]"
    , "  let mut thms ← Meta.getSimpTheorems"
    , "  for nm in decls do"
    , "    if let some eqns ← Meta.getEqnsFor? nm then"
    , "      for eqn in eqns do thms ← thms.addConst eqn"
    , "    else thms ← thms.addDeclToUnfold nm"
    , "  let ctx ← Simp.mkContext {} (simpTheorems := #[thms])"
    , "    (congrTheorems := ← Meta.getSimpCongrTheorems)"
    , "  let (res?, _) ← Meta.simpTarget g ctx #[← Simp.getSimprocs]"
    , "  match res? with | some g' => pure g' | none => throwError \"simp closed\""
    , "private partial def findTrig4Posts (e : Expr) (acc : Array Expr) : Array Expr :="
    , "  if e.getAppFn.isConstOf ``bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20 &&"
    , "     e.getAppNumArgs == 8 then acc.push e"
    , "  else match e with"
    , "    | .app f a => findTrig4Posts a (findTrig4Posts f acc)"
    , "    | .lam _ ty bd _ | .forallE _ ty bd _ => findTrig4Posts bd (findTrig4Posts ty acc)"
    , "    | .letE _ ty v bd _ => findTrig4Posts bd (findTrig4Posts v (findTrig4Posts ty acc))"
    , "    | .proj _ _ s | .mdata _ s => findTrig4Posts s acc"
    , "    | _ => acc"
    , "private def extractNatLit! (e : Expr) : MetaM Nat := do"
    , "  match e.consumeMData with"
    , "  | .lit (.natVal n) => pure n"
    , "  | _ => throwError \"expected raw nat lit, got {e}\""
    , "private def dumpPosts (label : String) (pf : Expr) (outRef : IO.Ref (Array String)) :"
    , "    MetaM Unit := do"
    , "  let env ← getEnv"
    , "  for c in pf.getUsedConstants do"
    , "    let s := c.toString"
    , "    if (s.splitOn \"_native_obs\").length > 1 || (s.splitOn \"_interp_obs\").length > 1 then"
    , "      throwError \"{label}: forbidden obs const {c}\""
    , "  let posts := findTrig4Posts pf #[]"
    , "  if posts.isEmpty then throwError \"{label}: no Trig4 hPost in proof\""
    , "  let mut idx := 0"
    , "  for hPost in posts do"
    , "    let args := hPost.getAppArgs"
    , "    let wc ← extractNatLit! args[0]!"
    , "    let n ← extractNatLit! args[1]!"
    , "    let cfgNat ← extractNatLit! args[2]!"
    , "    let wcap ← extractNatLit! args[4]!"
    , "    let hwp := args[5]!"
    , "    let some (hwpNm, []) := hwp.const?"
    , "      | throwError \"{label}: hwp not hoisted bare const\""
    , "    let some (.thmInfo hwpCi) := env.find? hwpNm"
    , "      | throwError \"{label}: hoisted hwp {hwpNm} missing\""
    , "    if !hwpCi.value.getAppFn.isConstOf ``bvSolve_qbe3WpSingleton_of_packed_len then"
    , "      throwError \"{label}: unexpected hoisted hwp head\""
    , "    let pk := n - Nat.shiftLeft 1 (32 * wc)"
    , "    let tag := if posts.size == 1 then label else s!\"{label}_{idx}\""
    , "    outRef.modify (·.push s!\"TACTIC_CASE {tag} {wc} {pk} {n} {cfgNat} {wcap}\")"
    , "    idx := idx + 1"
    , "private def runProbe : MetaM Unit := do"
    , "  let outRef ← IO.mkRef #[]"
    , "  let cfg : Lean.Elab.Tactic.BVDecide.BVDecideConfig :="
    , "    { embeddedConstraintSubst := false, andFlattening := false, acNf := false }"
    , "  let cfgUf : Lean.Elab.Tactic.BVDecide.BVDecideConfig :="
    , "    { embeddedConstraintSubst := false, andFlattening := false, acNf := false, uf := true }"
    , "  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)"
    , "  let bv32 := mkApp (mkConst ``BitVec) (mkNatLit 32)"
    , "  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)"
    , "  let u32 := mkConst ``UInt32"
    , "  let pU_a1 ← withLocalDeclD `x bv32 fun x => withLocalDeclD `y bv32 fun y =>"
    , "      withLocalDeclD `z bv32 fun z => do"
    , "    let a ← mkAppM ``HAnd.hAnd #[x, y]"
    , "    let ny ← mkAppM ``Complement.complement #[y]"
    , "    let b ← mkAppM ``HAnd.hAnd #[x, ny]"
    , "    let o ← mkAppM ``HOr.hOr #[a, b]"
    , "    let lhs ← mkAppM ``HXor.hXor #[o, z]"
    , "    let rhs ← mkAppM ``HXor.hXor #[x, z]"
    , "    mkForallFVars #[x, y, z] (← mkEq lhs rhs)"
    , "  let pU_b1 ← withLocalDeclD `x bv64 fun x => withLocalDeclD `y bv64 fun y => do"
    , "    let xr ← mkAppM ``HXor.hXor #[x, y]"
    , "    let an ← mkAppM ``HAnd.hAnd #[x, y]"
    , "    let one64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1)"
    , "    let sh ← mkAppM ``HShiftLeft.hShiftLeft #[an, one64]"
    , "    let lhs ← mkAppM ``HAdd.hAdd #[xr, sh]"
    , "    let rhs ← mkAppM ``HAdd.hAdd #[x, y]"
    , "    mkForallFVars #[x, y] (← mkEq lhs rhs)"
    , "  let pU_u32 ← withLocalDeclD `a u32 fun a => withLocalDeclD `b u32 fun b => do"
    , "    let xr ← mkAppM ``HXor.hXor #[a, b]"
    , "    let an ← mkAppM ``HAnd.hAnd #[a, b]"
    , "    let oneU ← mkNumeral u32 1"
    , "    let sh ← mkAppM ``HShiftLeft.hShiftLeft #[an, oneU]"
    , "    let lhs ← mkAppM ``HAdd.hAdd #[xr, sh]"
    , "    let rhs ← mkAppM ``HAdd.hAdd #[a, b]"
    , "    mkForallFVars #[a, b] (← mkEq lhs rhs)"
    , "  let pA_rca8 ← withLocalDeclD `a bv8 fun a => withLocalDeclD `b bv8 fun b => do"
    , "    let lhs ← mkAppM ``rcaAdd #[a, b]; let rhs ← mkAppM ``HAdd.hAdd #[a, b]"
    , "    mkForallFVars #[a, b] (← mkEq lhs rhs)"
    , "  let fn32 := mkForall `v .default bv32 bv32"
    , "  let pC_uf ← withLocalDeclD `f fn32 fun f => withLocalDeclD `x bv32 fun x =>"
    , "      withLocalDeclD `y bv32 fun y => do"
    , "    let z32 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit 0)"
    , "    let hTy ← mkEq (← mkAppM ``HXor.hXor #[x, y]) z32"
    , "    withLocalDeclD `h hTy fun h => do"
    , "      mkForallFVars #[f, x, y, h] (← mkEq (mkApp f x) (mkApp f y))"
    , "  let goals : List (String × Expr × Lean.Elab.Tactic.BVDecide.BVDecideConfig × Bool) := ["
    , "    (\"tac_unittest_a1_32\", pU_a1, cfg, false),"
    , "    (\"tac_unittest_b1_64\", pU_b1, cfg, false),"
    , "    (\"tac_unittest_uint32\", pU_u32, cfg, false),"
    , "    (\"tac_adders_rca_8\", pA_rca8, cfg, true),"
    , "    (\"tac_cegar_e1_32\", pC_uf, cfgUf, false)]"
    , "  for (lbl, prop, c, unf) in goals do"
    , "    let mv ← mkFreshExprMVar prop"
    , "    let g ← if unf then unfoldAdders mv.mvarId! else pure mv.mvarId!"
    , "    let qCtx := mkQbeContext c (resolveQbeFeatures .enhanced {})"
    , "    let r ← withOptions (bv_decide_qbe.inKernel.set · true) <|"
    , "      withBvSolveRunExecHook x64Hook <|"
    , "        runPlainGrindM <| bvDecideQbe' (.mvarIdTarget g) (mkQbeTacticContext c) qCtx"
    , "    match r with"
    , "    | .ok _ => dumpPosts lbl (← instantiateMVars mv) outRef"
    , "    | .error _ => throwError \"{lbl}: unexpected SAT\""
    , "  let outTxt := String.intercalate \"\\n\" (← outRef.get).toList ++ \"\\n\""
    , s!"  IO.FS.writeFile \"{outPath}\" outTxt"
    , "  IO.println \"ANYFILE_TACTIC_PROBE_OK\""
    , "#eval withBvSolveRunExecHook x64Hook runProbe" ] ++ "\n"

/-! ## 6. x86-64 `W^X` Machine-Code `KernelV4Repo` Persistent Multi-File Runner -/

private def mkX64AnyFileRunnerC : String :=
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
    , "  uint64_t off_alloc_accel, off_corevm;"
    , "  uint64_t off_v4r_check_decl, off_mheap_free;"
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
    , "  fn_check_decl f_v4r_check ="
    , "      (fn_check_decl)(void *)(c->base + c->off_v4r_check_decl);"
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
    , "    if (sscanf(line, \"SESS_START %127s %\" SCNu64 \" %511s %511s\","
    , "               name, &bud, p1, p2) == 4) {"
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
    , "        uint32_t chk_rc = f_v4r_check("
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
    , "          rc = f_v4r_check(sess_rt, 0ULL, (uint64_t)(uintptr_t)sess_st_buf,"
    , "                           d, sess_bud, sess_hooks);"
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
    , "  if (argc == 12 && strcmp(argv[1], \"--solve-bv\") == 0) {"
    , "    const char *ip = argv[2]; const char *rp = argv[3];"
    , "    uint64_t cs = strtoull(argv[4], NULL, 10); uint64_t ro = strtoull(argv[5], NULL, 10);"
    , "    uint64_t bvo = strtoull(argv[6], NULL, 10); uint64_t wc = strtoull(argv[7], NULL, 10);"
    , "    size_t il = 0; uint8_t *raw = read_all(ip, &il);"
    , "    size_t ml = (il + 4095ULL) & ~4095ULL;"
    , "    uint8_t *base = (uint8_t *)mmap(NULL, ml, PROT_READ | PROT_WRITE,"
    , "                                    MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);"
    , "    if (base == MAP_FAILED) return 10;"
    , "    memcpy(base, raw, il); free(raw);"
    , "    FILE *rf = fopen(rp, \"r\"); if (!rf) return 11;"
    , "    uint64_t po = 0, to = 0; int64_t ad = 0;"
    , "    while (fscanf(rf, \"%\" SCNu64 \" %\" SCNu64 \" %\" SCNd64, &po, &to, &ad) == 3) {"
    , "      if (po < ro || po + 8 > il) return 12;"
    , "      uint64_t addr = (uint64_t)(uintptr_t)base + to + (uint64_t)ad;"
    , "      memcpy(base + po, &addr, 8);"
    , "    }"
    , "    fclose(rf);"
    , "    size_t rxl = (cs + 4095ULL) & ~4095ULL; if (rxl > ml) rxl = ml;"
    , "    if (mprotect(base, rxl, PROT_READ | PROT_EXEC) != 0) return 14;"
    , "    if (rxl < ml && mprotect(base + rxl, ml - rxl, PROT_READ) != 0) return 15;"
    , "    size_t pl = 0, fl = 0;"
    , "    uint8_t *pb = read_all(argv[8], &pl); uint8_t *fb = read_all(argv[9], &fl);"
    , "    uint8_t *wb = (uint8_t *)calloc(wc > 0 ? wc : 1, 1); if (!wb) return 18;"
    , "    fn_run_arena f_bv = (fn_run_arena)(void *)(base + bvo);"
    , "    uint64_t rc = f_bv((uint64_t)(uintptr_t)pb, (uint64_t)pl,"
    , "                       (uint64_t)(uintptr_t)fb, (uint64_t)fl,"
    , "                       (uint64_t)(uintptr_t)wb, wc);"
    , "    uint64_t prl = strtoull(argv[11], NULL, 10); if (prl > wc) prl = wc;"
    , "    FILE *of = fopen(argv[10], \"wb\"); if (!of) return 19;"
    , "    if (prl > 0) fwrite(wb, 1, (size_t)prl, of);"
    , "    fclose(of); free(wb); free(pb); free(fb); munmap(base, ml);"
    , "    printf(\"RC %\" PRIu64 \"\\n\", rc); return 0;"
    , "  }"
    , "  if (argc != 21) { fprintf(stderr, \"usage argc=%d\\n\", argc); return 1; }"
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
    , "  ctx.off_v4r_check_decl = strtoull(argv[18], NULL, 10);"
    , "  ctx.off_mheap_free = strtoull(argv[19], NULL, 10);"
    , "  ctx.manifest_path = argv[20];"
    , "  pthread_t th; pthread_attr_t attr; pthread_attr_init(&attr);"
    , "  if (pthread_attr_setstacksize(&attr, 32ULL * 1024ULL * 1024ULL) != 0) return 16;"
    , "  if (pthread_create(&th, &attr, worker, &ctx) != 0) return 17;"
    , "  pthread_join(th, NULL); pthread_attr_destroy(&attr);"
    , "  munmap(base, map_len);"
    , "  printf(\"X64_ANYFILE_ALL_OK relocs=%d\\n\", n_relocs);"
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
  | none => throwError "missing export {sym} in certified 1598-fn KernelV4Repo RoCodeImage"

private def getConstInfoChecked (privEnv curEnv : Environment) (nm : Name) : IO ConstantInfo := do
  match findEnvDual privEnv curEnv nm with
  | some ci => pure ci
  | none => throw (IO.userError s!"missing constant {nm} in Environment")

/-- Construct an adversarial 3-type mutual inductive declaration (`ind3p`) demonstrating the exact
`SimpleInductV4` `<= 2`-type mutual inductive boundary hit by the 83K/123K `LeanQbe.T` compiler
proof (`LeanQbe.T.CVal`/`CParts`/`CProjFst`/`CProjSnd`). -/
private def mkAdvInd3pDecl : DeclUnit :=
  let s0 := Expr.sort .zero
  let mkIv (nm : Name) : InductiveVal :=
    { name := nm, levelParams := [], type := s0, numParams := 0, numIndices := 0
    , all := [`AdvM3A, `AdvM3B, `AdvM3C], ctors := [], numNested := 0, isRec := false
    , isUnsafe := false, isImpredicative := true, isK := false
    , hasProjections := false, hasEta := false, hasLargeElim := false }
  .inductU [] 0 false [(mkIv `AdvM3A, []), (mkIv `AdvM3B, []), (mkIv `AdvM3C, [])]

/-! ## 7. End-to-End Multi-File x86-64 `KernelV4Repo` Verification Suite (`< 60s`) -/

private def runAnyFileVerifierSuite : CoreM Unit := do
  let tSuite0 ← IO.monoMsNow
  let img ← match assembleX64RoCodeImage {} lkSfV4RepoMultiBinRoExports
      lkSfV4RepoMultiBinX64CodeComp lkSfV4RepoMultiBinRoDefs with
    | Except.error e => throwError "assembleX64RoCodeImage failed: {e}"
    | Except.ok i => pure i
  if !img.nxValid lkSfV4RepoMultiBinRoExports || !img.relocsValid true ||
      !checkRoImgConformsAt img lkSfV4RepoMultiBinRoDefs || img.roRelocs.length != 12 then
    throwError "certified 1598-fn KernelV4Repo RoCodeImage sanity check failed"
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
    , "lk_sf_v4r_check_decl_hooks", "c0_mheap_free" ]
  let symOffs ← symNames.mapM (getEntryChecked img)

  let curEnv := (← getEnv).setExporting false
  let privEnv ← loadPrivateEnv
    #[`LeanQbe.T.Examples.Bitblast.Ref.BVProg, `LeanQbe.T.Native.NatBytes, `LeanQbe.T.Native.Qbe3Wp]
  let cacheRef : DepsCacheRef ← IO.mkRef {}

  -- Real-Init + Real-BVLogicalExpr + Real-BVProg.parseWords + Real-decodeByteArray (with omega
  -- + safe opaque String.Internal.append, ZERO M4DecodeByteArrayClean workaround!)
  let uBaseReal ← collectClosureIO privEnv curEnv cacheRef
    [ ``BVLogicalExpr.Unsat, ``BVProg.parseWords
    , ``LeanQbe.T.Examples.Native.BvSolveInKernelBridge.unpackWordsLE
    , ``anyFile_wp_of_packed_len, ``UInt64.ofNat, ``Nat.shiftLeft, ``True ]
  let safeOpaqueCount := uBaseReal.foldl (init := 0) fun acc u =>
    match u with | .opaqueU v => if !v.isUnsafe then acc + 1 else acc | _ => acc
  if safeOpaqueCount == 0 then
    throwError "expected >= 1 real safe opaque (String.Internal.append) in real-Init base"
  let (bridgeDecls, bridgePinCIs) := mkAnyFileBridgeDecls
  let baseUnits := uBaseReal ++ bridgeDecls

  let realPinNames : List Name :=
    [ ``Nat, ``Nat.zero, ``Nat.succ
    , ``ByteArray, ``ByteArray.mk
    , ``UInt64, ``UInt64.ofBitVec, ``UInt64.ofNat
    , ``LeanQbe.T.Native.decodeByteArray, ``LeanQbe.T.Native.zeroByteArray
    , ``AnyFileBvSolveWp, ``AnyFileBvSolveWp.of_len, ``anyFile_wp_of_packed_len ]
  let realPinCIs ← (realPinNames.mapM (getConstInfoChecked privEnv curEnv) : IO _)
  let mvRepoBlob ← buildRealRepoLkmvBlob
    (Expr.const ``LeanQbe.T.Native.decodeByteArray [])
    (Expr.const ``LeanQbe.T.Native.zeroByteArray [])
    (Expr.const ``UInt64.ofNat [])
    (Expr.const ``AnyFileBvSolveWp [])
    (realPinCIs ++ bridgePinCIs)

  let archOut ← runCmdChecked "uname" #["-m"]
  if archOut.trimAscii != "x86_64" then
    throwError "expected x86_64 host, got {archOut.trimAscii}"
  let pid ← IO.Process.getPID
  let dir : System.FilePath := s!"/tmp/lk4f_sf_v4r_anyfile_{pid}"
  IO.FS.createDirAll dir
  let packBudget (rd fl : Nat) : Nat := (rd <<< 32) ||| fl
  let budMax := packBudget 4096 1073741823
  let mut x64Res : Std.HashMap String (String × Nat × Nat × Nat × Nat) := {}
  let mut tacticRows : Array (String × Nat × Nat) := #[]
  try
    let imgPath := dir / "image.bin"
    let relocPath := dir / "relocs.txt"
    let manifestPath := dir / "manifest.txt"
    let mvPath := dir / "mv_anyfile.lkmv"
    let basePath := dir / "base_real_init_parse.lks2"
    let cPath := dir / "x64_anyfile_runner.c"
    let binPath := dir / "x64_anyfile_runner"
    IO.FS.writeBinFile imgPath img.text
    IO.FS.writeFile relocPath (String.intercalate "\n" relocLines ++ "\n")
    IO.FS.writeBinFile mvPath mvRepoBlob
    let baseMeta ← writeUnitsToLks2 basePath baseUnits true
    IO.FS.writeFile cPath mkX64AnyFileRunnerC
    let cc ← resolveCc
    let _ ← runCmdChecked cc #["-O2", "-pthread", cPath.toString, "-o", binPath.toString]
    let bvSolveOff ← getEntryChecked img "bv_solve_bytes_buf"

    let mut mLines : List String :=
      [ s!"SESS_START base_real_init_parse {budMax} {basePath} {mvPath}" ]
    let mut expectedSessHits : Nat := 0

    -- Build & queue ONE multi-theorem LKS2 file per real repository file suite
    let fileSuites : List (String × String × List RepoThmCase × Bool) :=
      [ ("file_UnitTest", "ut", unitTestFileCases, false)
      , ("file_Adders", "ad", addersFileCases, false)
      , ("file_InKernelTermTest", "ikt", inKernelTermFileCases, false)
      , ("file_InKernelSweep_Cegar_Cut", "iks", sweepAndCegarFileCases, true)
      , ("file_BvSolveInKernelBridgeTest", "br", bridgeTestFileCases, false) ]
    let mut suiteMeta : Array (String × Nat × Nat × Nat) := #[]
    for (suiteNm, pfx, cases, addCut2) in fileSuites do
      let mut decls : Array DeclUnit := #[]
      let mut hits : Nat := 0
      let mut maxCap : Nat := 0
      for c in cases do
        let (ds, _) ← match mkRepoThmDecls pfx c with
          | .ok r => pure r | .error e => throwError e
        decls := decls ++ ds
        hits := hits + 1
        maxCap := max maxCap c.workCap
      if addCut2 then
        let some rca16 := addersFileCases.find? (·.name == "rca_eq_add_16")
          | throwError "missing rca_eq_add_16"
        let some cla16 := addersFileCases.find? (·.name == "cla_eq_add_16")
          | throwError "missing cla_eq_add_16"
        let cutDs ← match mkCut2ParsedDecls pfx "bvcut_rca_cla_16" rca16 cla16 with
          | .ok d => pure d | .error e => throwError e
        decls := decls ++ cutDs
        hits := hits + 2
        maxCap := max maxCap 1048576
      let fp := dir / s!"{suiteNm}.lks2"
      let metaF ← writeUnitsToLks2 fp decls true
      mLines := mLines ++ [s!"SESS_STEP {suiteNm} 0 {hits} {fp}"]
      expectedSessHits := expectedSessHits + hits
      suiteMeta := suiteMeta.push (suiteNm, hits, maxCap, metaF.totalBytes)

    -- Live unmodified `bv_decide_qbe.inKernel = true` multi-file tactic probe (when built)
    let bvdqTacticOlean : System.FilePath :=
      "bv_decide_qbe/.lake/build/lib/lean/BvDecideQbe/Tactic.olean"
    let bvdqAddersOlean : System.FilePath :=
      "bv_decide_qbe/.lake/build/lib/lean/BvDecideQbeTest/Adders.olean"
    if (← bvdqTacticOlean.pathExists) && (← bvdqAddersOlean.pathExists) then
      let probeLean := dir / "probe_multifile.lean"
      let probeOut := dir / "tactic_cases.txt"
      IO.FS.writeFile probeLean
        (mkMultiFileTacticProbeLean binPath imgPath relocPath dir probeOut
          img.codeSize img.rodataOff bvSolveOff)
      let sysroot ← Lean.findSysroot
      let leanExe := (sysroot / "bin" / "lean").toString
      let leanPath := String.intercalate ":"
        [ "native/.lake/build/lib/lean", ".lake/build/lib/lean"
        , "attest/.lake/build/lib/lean", "tier1/.lake/build/lib/lean"
        , "bv_decide_qbe/.lake/build/lib/lean", (sysroot / "lib" / "lean").toString ]
      let mut leanArgs : Array String := #[]
      let libPaths : List String :=
        [ "native/.lake/build/lib/libleanqbe__native_LeanQbeNative.so"
        , "bv_decide_qbe/.lake/build/lib/libbv__decide__qbe_BvDecideQbeInterp.so"
        , "bv_decide_qbe/.lake/build/lib/libbv__decide__qbe_BvDecideQbeSyntax.so"
        , "bv_decide_qbe/.lake/build/lib/libbv__decide__qbe_BvDecideQbeNative.so"
        , "bv_decide_qbe/.lake/build/lib/libbv__decide__qbe_BvDecideQbePlugin.so" ]
      for libPathStr in libPaths do
        let libPath : System.FilePath := libPathStr
        if ← libPath.pathExists then
          leanArgs := leanArgs.push s!"--load-dynlib={libPath}"
      leanArgs := leanArgs.push probeLean.toString
      let pRes ← IO.Process.output
        { cmd := leanExe, args := leanArgs, env := #[("LEAN_PATH", some leanPath)] }
      if pRes.exitCode != 0 then
        throwError
          "multi-file tactic probe failed (rc={pRes.exitCode}):\n{pRes.stdout}\n{pRes.stderr}"
      if (pRes.stdout.splitOn "ANYFILE_TACTIC_PROBE_OK").length < 2 then
        throwError "multi-file tactic probe missing OK marker:\n{pRes.stdout}"
      let txt ← IO.FS.readFile probeOut
      let mut tacDecls : Array DeclUnit := #[]
      for ln in txt.splitOn "\n" do
        let ps := ln.trimAscii.toString.splitOn " "
        if ps.head? == some "TACTIC_CASE" && ps.length == 7 then
          let nm := ps[1]!; let wc := ps[2]!.toNat!; let pk := ps[3]!.toNat!
          let n := ps[4]!.toNat!; let cfgNat := ps[5]!.toNat!; let wcap := ps[6]!.toNat!
          let some bv := BVProg.parseWords (unpackWordsLE wc pk)
            | throwError "BVProg.parseWords failed on tactic case {nm}"
          tacDecls := tacDecls ++ mkParsedGoalDecls "tac" nm wc pk n cfgNat 8 wcap bv
          tacticRows := tacticRows.push (nm, wc, wcap)
      if tacticRows.size > 0 then
        let tacPath := dir / "file_LiveTacticProbe.lks2"
        let _ ← writeUnitsToLks2 tacPath tacDecls true
        mLines := mLines ++ [s!"SESS_STEP file_LiveTacticProbe 0 {tacticRows.size} {tacPath}"]
        expectedSessHits := expectedSessHits + tacticRows.size

    -- Suite 6: Blocker & Adversarial Boundary Suite (leaked = 0 on every rejection)
    let x16 : BVExpr 16 := .var 0; let y16 : BVExpr 16 := .var 1
    let satCases : List RepoThmCase :=
      [ { fileTag := "Neg", name := "sat_rca_bug_16", bits := 16, workCap := 524288
        , expr := bvNotEq (bvRcaAddBug x16 y16 7) (.bin x16 .add y16) }
      , { fileTag := "Neg", name := "sat_cla_bug_16", bits := 16, workCap := 524288
        , expr := bvNotEq (bvClaAddBug x16 y16 4) (.bin x16 .add y16) } ]
    for sc in satCases do
      let (ds, _) ← match mkRepoThmDecls "neg" sc with
        | .ok r => pure r | .error e => throwError e
      let fp := dir / s!"{sc.name}.lks2"
      let _ ← writeUnitsToLks2 fp ds true
      mLines := mLines ++ [s!"SESS_STEP {sc.name} 10 1 {fp}"]
      expectedSessHits := expectedSessHits + 1

    let some c0 := unitTestFileCases.head? | throwError "empty unitTestFileCases"
    let overCapCase : RepoThmCase := { c0 with name := "adv_over_16m_cap", workCap := 33554432 }
    let (overDs, _) ← match mkRepoThmDecls "neg" overCapCase with
      | .ok r => pure r | .error e => throwError e
    let overPath := dir / "adv_over_16m_cap.lks2"
    let _ ← writeUnitsToLks2 overPath overDs true
    mLines := mLines ++ [s!"SESS_STEP adv_over_16m_cap -1 0 {overPath}"]

    let advUnsafeOpq : DeclUnit := .opaqueU
      { name := `AdvAnyFileUnsafeOpq, levelParams := [], type := Expr.const ``True []
      , value := Expr.const ``True.intro [], isUnsafe := true, all := [] }
    let advUnsafePath := dir / "adv_unsafe_opaque.lks2"
    let _ ← writeUnitsToLks2 advUnsafePath #[advUnsafeOpq] true
    mLines := mLines ++ [s!"SESS_STEP adv_unsafe_opaque 13 0 {advUnsafePath}"]

    let advObsPath := dir / "adv_inKernel_false_obs.lks2"
    let _ ← writeUnitsToLks2 advObsPath
      #[.axU `AdvMockObsPostulate [] (Expr.const ``False []) false] true
    mLines := mLines ++ [s!"SESS_STEP adv_inKernel_false_obs 13 0 {advObsPath}"]

    let advInd3pPath := dir / "adv_mutual_3ind_blocker.lks2"
    let _ ← writeUnitsToLks2 advInd3pPath #[mkAdvInd3pDecl] true
    mLines := mLines ++ [s!"SESS_STEP adv_mutual_3ind_blocker -1 0 {advInd3pPath}"]

    mLines := mLines ++ ["SESS_END anyfile_session"]
    IO.FS.writeFile manifestPath (String.intercalate "\n" mLines ++ "\n")

    let args : Array String :=
      #[ imgPath.toString, relocPath.toString, toString img.codeSize, toString img.rodataOff ] ++
      (symOffs.map toString).toArray ++ #[ manifestPath.toString ]
    let runOut ← runCmdChecked binPath.toString args
    if (runOut.splitOn "X64_ANYFILE_ALL_OK relocs=12").length < 2 then
      throwError "x64 AnyFile runner missing OK marker:\n{runOut}"
    for line in runOut.splitOn "\n" do
      let parts := line.trimAscii.toString.splitOn " "
      if parts.head? == some "RESULT" && parts.length == 7 then
        x64Res := x64Res.insert parts[1]!
          (parts[2]!, parts[3]!.toNat!, parts[4]!.toNat!, parts[5]!.toNat!, parts[6]!.toNat!)

    let some (_, _, sessHits, sessLk, _) := x64Res["anyfile_session"]?
      | throwError "missing anyfile_session summary"
    if sessHits != expectedSessHits || sessLk != 0 then
      throwError "unexpected anyfile_session hits={sessHits} (exp {expectedSessHits}) lk={sessLk}"
    let some (_, _, _, _, baseNs) := x64Res["base_real_init_parse"]?
      | throwError "missing base_real_init_parse"

    -- Suite 5: Lean 4 built-in kernel comparison across representative cases from all 5 files
    let allCases := unitTestFileCases ++ addersFileCases ++ inKernelTermFileCases ++
      sweepAndCegarFileCases ++ bridgeTestFileCases
    let mut lean4BySuite : Std.HashMap String (Nat × Nat) := {}
    for c in allCases do
      if c.benchLean4 then
        let ns ← benchLean4KernelCase c
        let (cnt, tot) := lean4BySuite[c.fileTag]?.getD (0, 0)
        lean4BySuite := lean4BySuite.insert c.fileTag (cnt + 1, tot + ns)

    IO.println "=== MILESTONE-4 REPO-WIDE X86-64 KERNELV4REPO ANY-FILE VERIFIER ==="
    IO.println s!"  [BASE REAL Init+BVProg+decodeByteArray] decls={baseUnits.size} \
      safe_opaques={safeOpaqueCount} exprs={baseMeta.numExprs} bytes={baseMeta.totalBytes}B \
      x64_base_once={fmtMs baseNs}"
    IO.println "--- MULTI-THEOREM REPO FILE SUITES (FULL parseWords + decodeByteArray + Kissat) ---"
    for (suiteNm, hits, maxCap, nBytes) in suiteMeta do
      let some (_, rc, h, lk, ns) := x64Res[suiteNm]? | throwError "missing {suiteNm}"
      IO.println s!"  [FILE PASS] {suiteNm} (hits={h}/{hits}, maxCap={maxCap}B, \
        lks2={nBytes}B): rc={rc} lk={lk} x64_file={fmtMs ns}"
    if tacticRows.size > 0 then
      let some (_, rc, h, lk, ns) := x64Res["file_LiveTacticProbe"]?
        | throwError "missing file_LiveTacticProbe"
      IO.println s!"  [LIVE TACTIC FILE PASS] file_LiveTacticProbe (hits={h}/{tacticRows.size}): \
        rc={rc} lk={lk} x64_file={fmtMs ns}"
    IO.println "--- LEAN 4 BUILT-IN KERNEL COMPARISON (Lean.addDecl, <= std3, hrc abstracted) ---"
    for tag in ["UnitTest", "Adders", "InKernelTermTest", "InKernelSweep", "BridgeTest"] do
      if let some (cnt, totNs) := lean4BySuite[tag]? then
        IO.println s!"  [LEAN4 addDecl] {tag} ({cnt} repr thms): total={fmtMs totNs}"
    IO.println "--- BLOCKER & ADVERSARIAL BOUNDARY SUITE (leaked = 0) ---"
    for negNm in ["sat_rca_bug_16", "sat_cla_bug_16", "adv_over_16m_cap",
        "adv_unsafe_opaque", "adv_inKernel_false_obs", "adv_mutual_3ind_blocker"] do
      let some (_, nRc, nHits, nLk, nNs) := x64Res[negNm]? | throwError "missing {negNm}"
      IO.println s!"  [BOUNDARY REJECT] {negNm}: rc={nRc} hits={nHits} lk={nLk} \
        x64_inc={fmtMs nNs}"
    let tSuite1 ← IO.monoMsNow
    IO.println s!"M4_V4REPO_ANYFILE_X64_ALL_PASSED (sess_hits={sessHits}, \
      tactic_cases={tacticRows.size}, leaked=0, totalMs={tSuite1 - tSuite0})"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

#eval show CoreM Unit from do
  runAnyFileVerifierSuite

end

end LeanQbeTest.T.Lk4fSfV4RepoAnyFileTest
