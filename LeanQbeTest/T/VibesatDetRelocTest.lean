/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Vibesat.Wasm.GuestBytes
import LeanQbe.T.Examples.Vibesat.DetReloc.Target
import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
import LeanQbe.T.Det.RelocCheck
import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.Examples.Vibesat.Wasm.GuestBytes
meta import LeanQbe.T.Examples.Vibesat.DetReloc.Cfg
meta import LeanQbe.T.Examples.Vibesat.Src.Full
meta import LeanQbe.T.Examples.Vibesat.Link.Common
meta import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
meta import LeanQbe.T.Det.RelocCheck

/-!
# Vibesat Relocation & Determinism Test Suite (`VibesatDetRelocTest`)

Validates the shipped `11`-function Wasm `XorGauss` guest (`validLoweredRes`):
1. All `11` topologically sorted lowered Wasm functions pass `relocCheckTbl vibesatRelocCfg` under
   `mkWasmGuestTbl` and inferred `Wasm` linear-memory block hints, with `"vibesat_wasm_xorgauss"`
   matching `vibesatWasmExtRelocSig`.
2. `Module.opsDet = true` and `Module.checkAcyclic = true` hold on sorted `qm`.
3. Disjointness from `vibesatHostInlMod.fns.map Fn.name` holds.
4. Single-line `#print axioms` audit (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.VibesatDetRelocTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Vibesat.Wasm
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Link.Common
open LeanQbe.T.Examples.Vibesat.DetReloc

meta section

private def mkWasmGuestTbl (fns : List Fn) : SigTable :=
  fns.map fun fn =>
    (fn.name, mkSig (kVmCtx :: List.replicate (fn.as.length - 1) kScal)
      (List.replicate fn.rs.length kScal))

private def kindsOfTup (nv : Nat) (env : Trie VarInfo) :
    {ts : List Ty} → Tup (Arg K) ts → List RKind
  | [], () => []
  | t :: _, (a, as) =>
    let k := match argInfo nv env t a with | some ai => ai.kind | none => .scal .any
    k :: kindsOfTup nv env as

mutual
private def inferFlatHints (cfg : RelocCfg) (sigs : SigLookup) (hints : BlockHints)
    {rs : List Ty} (ls : List (Nat × List Ty)) (nv : Nat) (env : Trie VarInfo) (hid : Nat) :
    TFlat rs → BlockHints × Nat
  | .let_ (ts := ts) op k =>
    match checkOp cfg nv env op with
    | some vis =>
      inferFlatHints cfg sigs hints ls (nv + ts.length) (insertVarInfos env nv vis) hid k
    | none => (hints, hid)
  | .load t a k =>
    match argInfo nv env i64 a with
    | some ai =>
      match checkLoadAddr cfg t ai.kind with
      | some (resK, refK?) =>
        let env' := applyAddrRef env (argLevel? nv a) refK?
        inferFlatHints cfg sigs hints ls (nv + 1) (env'.insert nv (.ofKind resK)) hid k
      | none => (hints, hid)
    | none => (hints, hid)
  | .store (t := t) v a k =>
    match argInfo nv env t v, argInfo nv env i64 a with
    | some vi, some ai =>
      match checkStoreAddr cfg t vi.kind ai.kind with
      | some refK? =>
        let env' := applyAddrRef env (argLevel? nv a) refK?
        inferFlatHints cfg sigs hints ls nv env' hid k
      | none => (hints, hid)
    | _, _ => (hints, hid)
  | .call f _ _ k _ =>
    match sigs f with
    | some sig =>
      inferFlatHints cfg sigs hints ls (nv + sig.retKinds.length)
        (insertRKinds env nv sig.retKinds) hid k
    | none => (hints, hid)
  | .jnz c t e =>
    match argInfo nv env .bool c with
    | some ci =>
      let (h1, hid') :=
        inferFlatHints cfg sigs hints ls nv (applyBranchRefs env ci.trueRefs) hid t
      inferFlatHints cfg sigs h1 ls nv (applyBranchRefs env ci.falseRefs) hid' e
    | none =>
      let (h1, hid') := inferFlatHints cfg sigs hints ls nv env hid t
      inferFlatHints cfg sigs h1 ls nv env hid' e
  | .jump (ts := ts) j args =>
    match ls[j]? with
    | some (bhid, _) =>
      let ak := kindsOfTup nv env args
      let prev := match hints.find? bhid with
        | some p => p | none => ts.map fun _ => .scal .any
      let merged := List.zipWith (fun p a => match p, a with
        | .scal _, .ptr 3 _ | .scal _, .optPtr 3 _ | .scal _, .optPtrOff 3 => kWasmPtr
        | .ptr 3 (.bnd 0 0), .ptr 3 .unbnd => kWasmPtr
        | _, _ => p) prev ak
      (hints.insert bhid merged, hid)
    | none => (hints, hid)
  | .ret _ | .exit _ _ | .hlt => (hints, hid)
  | .group (sig := sig) bodies k =>
    let newEntries := (sig.mapIdx fun idx ts => (hid + idx, ts)).reverse
    let ls' := newEntries ++ ls
    let hid1 := hid + sig.length
    let (h1, hid2) := inferBlocksHints cfg sigs hints ls' nv env hid hid1 bodies
    inferFlatHints cfg sigs h1 ls' nv env hid2 k
  | .roAddr _ k | .fnAddr _ k =>
    inferFlatHints cfg sigs hints ls (nv + 1) (env.insert nv (.ofKind (.scal .any))) hid k
  | .callTable _ bs _ _ k | .callInd _ bs _ k =>
    let rks := bs.map fun _ => .scal .any
    inferFlatHints cfg sigs hints ls (nv + bs.length) (insertRKinds env nv rks) hid k
  | .stackalloc _ _ ts body k =>
    let (h1, hid1) :=
      inferFlatHints cfg sigs hints [(hid, ts)] (nv + 1)
        (env.insert nv (.ofKind (.scal .any))) (hid + 1) body
    let rks := ts.map fun _ => .scal .any
    inferFlatHints cfg sigs h1 ls (nv + ts.length) (insertRKinds env nv rks) hid1 k

private def inferBlocksHints (cfg : RelocCfg) (sigs : SigLookup) (hints : BlockHints)
    {rs : List Ty} (ls : List (Nat × List Ty)) (nv : Nat) (env : Trie VarInfo)
    (hid curHid : Nat) : {sig : List (List Ty)} → TBlocks rs sig → BlockHints × Nat
  | _, .nil => (hints, curHid)
  | ts :: _, .cons b bs =>
    let ks := match hints.find? hid with
      | some ks => ks | none => ts.map fun _ => .scal .any
    let (h1, nextHid) :=
      inferFlatHints cfg sigs hints ls (nv + ts.length) (insertRKinds env nv ks) curHid b
    inferBlocksHints cfg sigs h1 ls nv env (hid + 1) nextHid bs
end

private def inferGuestHintsFn (cfg : RelocCfg) (tbl : SigTable) (fn : Fn) : BlockHints :=
  let sg := (tbl.lookup fn.name).getD (mkSig [] [])
  let env0 := insertRKinds .empty 0 sg.argKinds
  let tf := reifyFunc fn.body
  Nat.iterate (fun h => (inferFlatHints cfg tbl.lookup h [] fn.as.length env0 0 tf).1) 6 .empty

private def checkShippedGuestDet : Bool :=
  match validLoweredRes with
  | .error _ => false
  | .ok (_, qm) =>
    let sorted := Full.topoSortFns qm.fns
    let tbl := mkWasmGuestTbl sorted
    let mod : Module := { qm with fns := sorted }
    let hostNms := Full.vibesatHostModule.fns.map Fn.name
    sorted.length == 11 &&
    mod.checkAcyclic &&
    mod.opsDet &&
    sorted.foldl (fun acc fn =>
      let h := inferGuestHintsFn vibesatRelocCfg tbl fn
      acc && fn.relocCheckTbl vibesatRelocCfg tbl h) true &&
    (tbl.lookup "vibesat_wasm_xorgauss" == some wasmExtRelocSig) &&
    (sorted.map Fn.name).all (fun nm => !hostNms.contains nm)

#guard checkShippedGuestDet

end

example : vibesatHostInlMod.fns.map Fn.name = Full.vibesatHostModule.fns.map Fn.name :=
  vibesatHostInlMod_names_eq

#assert_std3 LeanQbe.T.Examples.Vibesat.DetReloc.vibesat_calleeRelocChecked

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.Examples.Vibesat.DetReloc.vibesat_calleeRelocChecked,
  ``LeanQbe.T.Examples.Vibesat.DetReloc.vibesat_solve_bytes_ir_det,
  ``LeanQbe.T.Examples.Vibesat.DetReloc.vibesat_solve_bytes_det_of_cert]

end LeanQbeTest.T.VibesatDetRelocTest
