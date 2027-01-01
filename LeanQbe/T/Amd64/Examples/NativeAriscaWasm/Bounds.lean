/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
meta import LeanQbe.T.Examples.Arisca.Build.GuestWm
meta import LeanQbe.T.Examples.Arisca.Src.Module
meta import LeanQbe.T.Examples.Arisca.WasmFull.Module
meta import LeanQbe.T.Examples.Bitblast.Src.Split
meta import LeanQbe.T.Examples.Bitblast.Src.ArtSolver

/-!
# Live Callee Stack-Bound Tables for `NativeAriscaWasm` (`Bounds`)

Replaces all `30` offline `OracleG00..25` + `OracleH0..3` hint/bound oracle files by computing
live `Spill.hints` in parallel meta tasks and emitting **only** the callee stack-bound lists
(`ext_*` for the `310` Wasm guest fns + `ar_merge_products`, plus chained `extH0..extH3` for the
`115` host fns) with **zero** `Hints` literals serialized into `.olean` / `.olean.private`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds

open LeanQbe.T
open Kraken.X64

public section

meta section

open Lean Elab Command
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Wasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver

private def cfgSg : OptConfig :=
  { enableEarly := false, enableLate := true, dceP := false, dcePRounds := 0,
    ifOpt := false, simplifyGroup := true, peel := false, zeroPeel := false,
    divConst := false, memLoad := false, loadGather := false, assumeBits := false,
    assumeElim := false, deadLoadElim := false, copyWiden := false, addrRange := false,
    gvn := false, licm := false, loopRotate := false, pathCond := false,
    condThread := false, tailDup := false, mergeRets := false }

private def guestTopoPerm : Array Nat := #[
  0, 293, 295, 302, 291, 290, 294, 299, 300, 301, 298, 303, 1, 3, 2, 289, 292, 4, 6, 5,
  7, 8, 13, 23, 14, 22, 12, 10, 11, 9, 15, 17, 19, 62, 65, 66, 63, 64, 61, 28,
  44, 45, 43, 38, 27, 21, 35, 36, 46, 60, 50, 59, 58, 49, 37, 34, 33, 52, 55, 57,
  54, 56, 53, 51, 48, 32, 25, 26, 47, 42, 31, 41, 30, 40, 39, 29, 24, 20, 18, 16,
  67, 68, 69, 70, 71, 75, 79, 73, 74, 72, 76, 78, 77, 80, 81, 83, 92, 95, 102, 101,
  85, 100, 104, 94, 91, 93, 103, 86, 84, 82, 87, 90, 89, 88, 97, 96, 98, 99, 105, 108,
  107, 106, 109, 110, 111, 113, 114, 112, 115, 116, 118, 119, 117, 120, 121, 122, 124, 123, 125,
  126, 129, 128, 127, 130, 149, 148, 150, 134, 156, 159, 158, 155, 153, 154, 152, 151, 136, 135,
  133, 132, 131, 137, 138, 139, 140, 142, 141, 143, 160, 144, 145, 146, 147, 157, 297, 168, 167,
  194, 218, 189, 219, 228, 263, 251, 241, 245, 249, 277, 224, 234, 231, 252, 186, 247, 250, 244,
  248, 246, 243, 239, 240, 236, 242, 238, 237, 235, 233, 230, 232, 229, 223, 221, 227, 259, 256,
  255, 254, 226, 258, 257, 198, 203, 253, 225, 222, 217, 213, 276, 275, 274, 272, 273, 271, 270,
  266, 262, 269, 267, 268, 265, 261, 173, 190, 175, 197, 196, 188, 195, 182, 220, 215, 214, 208,
  204, 212, 211, 210, 209, 207, 205, 206, 202, 201, 193, 192, 200, 199, 191, 187, 174, 264, 260,
  176, 304, 166, 165, 178, 171, 181, 184, 185, 183, 180, 179, 172, 164, 177, 169, 170, 163, 162,
  161, 216, 280, 281, 279, 278, 283, 287, 288, 285, 284, 282, 286, 296, 305, 307, 308, 309, 306
]

private def guestSgNames : List String :=
  ["wasm_fn_157", "wasm_fn_151", "wasm_fn_131", "wasm_fn_237", "wasm_fn_255", "wasm_fn_266"]

private def computeRawLive (rawIsa : Isa) (useSg : Bool) (f : TFlatFn) :
    Except String (SigEntry × rawIsa.Hints × Rega.Ext) := do
  let as' := x64LegalTarget.legalSig f.as
  let rs' := x64LegalTarget.legalSig f.rs
  let m0 := legalFlat x64LegalTarget (as := f.as) f.body
  let mFinal :=
    if useSg then
      let m1a := OptFlatValue.canonFlat as' (OptFlatValue.foldFlat as' m0)
      let m1 := OptFlatValue.copyFlat as' m1a
      let m2 := OptFlatValue.foldFlat as' m1
      let m3 := simplifyGroupFastFlat as' m2
      let m4 := OptFlatValue.foldFlat as' m3
      let m5 := OptFlatValue.foldFlat as' m4
      lateTailCleanFlatWithCfg cfgSg none as' m5
    else
      m0
  let mf : TFlatFn := ⟨f.name, as', rs', mFinal⟩
  let ext := TFlat.ext mf.body
  let h0 := spillHintsFn rawIsa mf.toFn
  match Rega.lowerFlatFn rawIsa h0 ext mf with
  | .ok _ => .ok (mf.sig, h0, ext)
  | .error e0 =>
    let h1 := Spill.hints rawIsa mf.toFn (cfg := Spill.Cfg.legacy)
    match Rega.lowerFlatFn rawIsa h1 ext mf with
    | .ok _ => .ok (mf.sig, h1, ext)
    | .error e1 => .error s!"{f.name}: lowerFlatFn failed (live: {e0}; legacy: {e1})"

private def computeHostLive (fn : Fn) :
    Except String (SigEntry × Hints Reg64 RegMm CondCode × Rega.Ext) := do
  let tf : TFlatFn := ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
  let mf := midStageFlat x64LegalTarget (earlyOptFlat tf)
  let ext := TFlat.ext mf.body
  let h : Hints Reg64 RegMm CondCode := spillHintsFn x64Isa mf.toFn
  match Rega.lowerFlatFn x64Isa h ext mf with
  | .ok _ => .ok (mf.sig, h, ext)
  | .error e => .error s!"{fn.name}: host lowerFlatFn failed: {e}"

run_cmd do
  let ns ← getCurrNamespace
  let rawIsa : Isa := { x64Isa with postPair? := none }
  let wm := guestWm
  let wfArr := wm.funcs.toArray
  if guestTopoPerm.size != 310 then
    throwError "Bounds: expected 310 guest fns, got {guestTopoPerm.size}"
  let gTasks := guestTopoPerm.map fun wi => Task.spawn fun () =>
    let fn := lowerFn wm wfArr[wi]!
    let tf : TFlatFn := ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩
    computeRawLive rawIsa (guestSgNames.contains tf.name) tf
  let ariscaArr := ariscaModule.fns.toArray
  if ariscaArr.size != 45 then
    throwError "Bounds: expected 45 arisca fns, got {ariscaArr.size}"
  let hPreTasks := (ariscaArr.extract 0 24).map fun fn => Task.spawn fun () => computeHostLive fn
  let some mpFn := ariscaArr[24]?
    | throwError "Bounds: missing ariscaArr[24]"
  let hMpTask := Task.spawn fun () =>
    let tf : TFlatFn := ⟨mpFn.name, mpFn.as, mpFn.rs, reifyFunc mpFn.body⟩
    computeRawLive rawIsa false tf
  let hPostTasks := (ariscaArr.extract 25 45).map fun fn => Task.spawn fun () => computeHostLive fn
  let h1Tasks := fullHostFns.toArray.map fun fn => Task.spawn fun () => computeHostLive fn
  let h2Tasks := bbCoreFns.toArray.map fun fn => Task.spawn fun () => computeHostLive fn
  let h3ArtTasks := bvAriscaModule.fns.toArray.map fun fn => Task.spawn fun () => computeHostLive fn
  let h3NatTasks := artSolverNativeFns.toArray.map fun fn => Task.spawn fun () => computeHostLive fn
  let mut accG : List (SigEntry × Nat) := []
  let mut guestExts : Array (String × List (SigEntry × Nat)) := Array.mkEmpty 310
  for t in gTasks do
    let (sig, h, ext) ← match t.get with
      | .ok v => pure v
      | .error e => throwError "Bounds (guest): {e}"
    let extIn := pruneExtCallees ext.callees accG
    let some b := checkAndBoundExt rawIsa 8 [] 0 extIn h ext
      | throwError "Bounds (guest): checkAndBoundExt failed at {sig.1}"
    if b > 30720 then
      throwError "Bounds (guest): bound {b} > 30720 at {sig.1}"
    guestExts := guestExts.push (sig.1, extIn)
    accG := (sig, b) :: accG
  let guestExtEntry : SigEntry × Nat :=
    (("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]), 30720)
  let mut accH : List (SigEntry × Nat) := [guestExtEntry]
  let mut prePairs : List (SigEntry × Nat) := []
  for t in hPreTasks do
    let (sig, h, ext) ← match t.get with
      | .ok v => pure v
      | .error e => throwError "Bounds (H0 pre): {e}"
    let some b := checkAndBoundExt x64Isa 8 [] 0 accH h ext
      | throwError "Bounds (H0 pre): checkAndBoundExt failed at {sig.1}"
    if b > 32768 then throwError "Bounds (H0 pre): bound {b} > 32768 at {sig.1}"
    accH := (sig, b) :: accH
    prePairs := (sig, b) :: prePairs
  let (mpSig, mpH, mpExt) ← match hMpTask.get with
    | .ok v => pure v
    | .error e => throwError "Bounds (H0 mp): {e}"
  let extMp := pruneExtCallees mpExt.callees prePairs
  let some mpBnd := checkAndBoundExt rawIsa 8 [] 0 extMp mpH mpExt
    | throwError "Bounds (H0 mp): checkAndBoundExt failed"
  if mpBnd > 30720 then throwError "Bounds (H0 mp): bound {mpBnd} > 30720"
  accH := (mpSig, mpBnd) :: accH
  let mut h0PostPairs : List (SigEntry × Nat) := []
  for t in hPostTasks do
    let (sig, h, ext) ← match t.get with
      | .ok v => pure v
      | .error e => throwError "Bounds (H0 post): {e}"
    let some b := checkAndBoundExt x64Isa 8 [] 0 accH h ext
      | throwError "Bounds (H0 post): checkAndBoundExt failed at {sig.1}"
    if b > 32768 then throwError "Bounds (H0 post): bound {b} > 32768 at {sig.1}"
    accH := (sig, b) :: accH
    h0PostPairs := (sig, b) :: h0PostPairs
  let h0Chunk := h0PostPairs ++ ((mpSig, mpBnd) :: prePairs) ++ [guestExtEntry]
  let mut h1Chunk : List (SigEntry × Nat) := []
  for t in h1Tasks do
    let (sig, h, ext) ← match t.get with
      | .ok v => pure v
      | .error e => throwError "Bounds (H1): {e}"
    let some b := checkAndBoundExt x64Isa 8 [] 0 accH h ext
      | throwError "Bounds (H1): checkAndBoundExt failed at {sig.1}"
    if b > 32768 then throwError "Bounds (H1): bound {b} > 32768 at {sig.1}"
    accH := (sig, b) :: accH
    h1Chunk := (sig, b) :: h1Chunk
  let mut h2Chunk : List (SigEntry × Nat) := []
  for t in h2Tasks do
    let (sig, h, ext) ← match t.get with
      | .ok v => pure v
      | .error e => throwError "Bounds (H2): {e}"
    let some b := checkAndBoundExt x64Isa 8 [] 0 accH h ext
      | throwError "Bounds (H2): checkAndBoundExt failed at {sig.1}"
    if b > 32768 then throwError "Bounds (H2): bound {b} > 32768 at {sig.1}"
    accH := (sig, b) :: accH
    h2Chunk := (sig, b) :: h2Chunk
  let mut h3ArtChunk : List (SigEntry × Nat) := []
  for t in h3ArtTasks do
    let (sig, h, ext) ← match t.get with
      | .ok v => pure v
      | .error e => throwError "Bounds (H3 art): {e}"
    let some b := checkAndBoundExt x64Isa 8 [] 0 accH h ext
      | throwError "Bounds (H3 art): checkAndBoundExt failed at {sig.1}"
    if b > 32768 then throwError "Bounds (H3 art): bound {b} > 32768 at {sig.1}"
    accH := (sig, b) :: accH
    h3ArtChunk := (sig, b) :: h3ArtChunk
  for t in h3NatTasks do
    let (sig, h, ext) ← match t.get with
      | .ok v => pure v
      | .error e => throwError "Bounds (H3 nat): {e}"
    let some b := checkAndBoundExt x64Isa 8 [] 0 accH h ext
      | throwError "Bounds (H3 nat): checkAndBoundExt failed at {sig.1}"
    if b > 32768 then throwError "Bounds (H3 nat): bound {b} > 32768 at {sig.1}"
    accH := (sig, b) :: accH
  let tys := mkCertTypes
  let extElemTy := Lean.toTypeExpr (SigEntry × Nat)
  liftCoreM do
    for (nm, extIn) in guestExts do
      addCertDef (ns ++ Name.mkSimple s!"ext_{nm}") tys.listExtTy (Lean.toExpr extIn) false
    addCertDef (ns ++ `ext_ar_merge_products) tys.listExtTy (Lean.toExpr extMp) false
    addCertDef (ns ++ `extH0) tys.listExtTy (Lean.toExpr h0Chunk) true
    addCertDef (ns ++ `extH1Chunk) tys.listExtTy (Lean.toExpr h1Chunk) true
    addCertDef (ns ++ `extH1) tys.listExtTy
      (mkApp3 (Lean.mkConst ``List.append [.zero]) extElemTy
        (Lean.mkConst (ns ++ `extH1Chunk)) (Lean.mkConst (ns ++ `extH0))) true
    addCertDef (ns ++ `extH2Chunk) tys.listExtTy (Lean.toExpr h2Chunk) true
    addCertDef (ns ++ `extH2) tys.listExtTy
      (mkApp3 (Lean.mkConst ``List.append [.zero]) extElemTy
        (Lean.mkConst (ns ++ `extH2Chunk)) (Lean.mkConst (ns ++ `extH1))) true
    addCertDef (ns ++ `extH3Chunk) tys.listExtTy (Lean.toExpr h3ArtChunk) true
    addCertDef (ns ++ `extH3) tys.listExtTy
      (mkApp3 (Lean.mkConst ``List.append [.zero]) extElemTy
        (Lean.mkConst (ns ++ `extH3Chunk)) (Lean.mkConst (ns ++ `extH2))) true

end

end

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Bounds
