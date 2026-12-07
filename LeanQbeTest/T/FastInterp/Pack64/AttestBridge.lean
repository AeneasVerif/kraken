/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.AttestBridge
import LeanQbe.T.Examples.Native.LratBytes
import LeanQbe.T.Examples.Native.AriscaCheck
import LeanQbe.T.Examples.FastInterp.LratFiLemmas
import LeanQbe.T.Examples.FastInterp.AriscaFiLemmas
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.LratBytes.Ref.Format
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.AttestBridge
meta import LeanQbe.T.Examples.Native.LratBytes
meta import LeanQbe.T.Examples.Native.AriscaCheck
meta import LeanQbe.T.Examples.FastInterp.LratFiLemmas
meta import LeanQbe.T.Examples.FastInterp.AriscaFiLemmas
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.KitLemmas
meta import LeanQbe.T.Examples.LratBytes.Ref.Format

/-!
# FastInterp `AttestBridge` Parallel & Polymorphic Handle Tests (`Pack64.AttestBridge`)

Verifies:
1. `Pack64Handle.ofNativeProc` & `Pack64Handle.ofVerified6` on both `≥ defaultParThreshold`
   (`ariscaProc`, `45` fns via `compilePar` + `slotAllocPar` + `fusePar`) and
   `< defaultParThreshold` (`lratProc`, `8` fns) procedures.
2. `Pack64PolyHandle.ofVerified6`, `Pack64PolyHandle.ofSpec6`, `Pack64PolyHandle.ofNativeProc`,
   `registerPack64PolyVerified6`, and `registerPack64PolyProc` reusing ONE compiled `(V, pp, hchk)`
   across multiple `workCap` scratch sizes via `pack64InterpHook`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.Pack64.AttestBridge

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Examples.Native.AriscaCheck
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Proofs.Full

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def u32BytesLE (w : UInt32) : List UInt8 :=
  [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8 ]

private def mul2AigBytes : List UInt8 :=
  [ 97, 105, 103, 32, 49, 52, 32, 52, 32, 48, 32, 52, 32, 49, 48, 10
  , 49, 48, 10, 50, 50, 10, 50, 56, 10, 50, 52, 10
  , 4, 4, 4, 6, 8, 2, 8, 4, 4, 2, 5, 2, 1, 2, 6, 2, 7, 2, 1, 2 ]

private def mul2ArtBytes : List UInt8 :=
  ([ 0x31545241, 1, 0, 4, 4, 12, 6, 0, 6, 62
   , 2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 24, 28
   , 0, 1, 2, 3, 8, 18, 22, 20
   , 1, 4, 0, 4, 1, 5, 0, 6, 1, 6, 2, 4, 1, 7, 2, 6
   , 6, 8, 9, 10, 12, 6, 10, 11, 14, 16
   , 22, 18, 14, 12, 10, 8 ] : List UInt32).flatMap u32BytesLE

private def lratCheckBytesFn : Fn :=
  ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩

private def LratFiBase0Post (cnf prf : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  r = (if runLratCheckBytes cnf prf n then 1#64 else 0#64) ∧
  (r = 1#64 → ∃ f : CNF Nat, parseDimacs cnf = some f ∧ f.Unsat) ∧
  (bytes 0#64 cnf ⋆ bytes (fiPtr2 cnf.length) prf ⋆
    region (fiPtrOut cnf.length prf.length) n) m'

private theorem lratBytes_spec6At :
    Spec6At lratBytesExactEnv lratBytesModule lratCheckBytesFn
      (fun _ _ _ => True) LratFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact lrat_check_bytes_base0_unsat_wp bs1 bs2 n hfit

private theorem ariscaFi_spec6At :
    Spec6At (ariscaFiEnvOf ariscaModule ariscaEnv) ariscaFiMod arisca_check_fi
      (fun _ _ _ => True) AriscaFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact arisca_check_fi_base0_wp bs1 bs2 n hfit

-- 1. Fixed `Pack64Handle.ofNativeProc` on `ariscaProc` (45 fns >= 16 -> parallel compile/opt)
--    and `lratProc` (8 fns < 16 -> sequential fallback).
#guard
  let aig := toBA mul2AigBytes
  let art := toBA mul2ArtBytes
  let cnf := toBA nvDimacsBytes
  let prfOk := toBA nvLratAcceptBytes
  let prfBad := toBA nvLratRejectBytes
  match Pack64Handle.ofNativeProc ``ariscaUnit (ariscaProc 16000),
        Pack64Handle.ofNativeProc ``lratUnit (lratProc 512) with
  | .ok hAr, .ok hLr =>
    ariscaUnit.mod.fns.length ≥ defaultParThreshold &&
    (hAr.run #[aig, art]).toOption == some (0, #[]) &&
    (hLr.run #[cnf, prfOk]).toOption == some (1, #[]) &&
    (hLr.run #[cnf, prfBad]).toOption == some (0, #[])
  | _, _ => false

-- 2. `Pack64PolyHandle.ofSpec6` & `Pack64PolyHandle.ofVerified6` reusing ONE `(V, pp, hchk)`
--    across multiple scratch capacities `n`.
#guard
  let aigFi := ariscaFiInput1 (toBA mul2AigBytes)
  let art := toBA mul2ArtBytes
  let ariscaFiUnit : QbeUnit := ⟨ariscaFiMod, _, ariscaFiMod_moduleOk⟩
  let polySpecRes := Pack64PolyHandle.ofSpec6 `ariscaFiUnit ariscaFiUnit (ariscaDom ·) false
    ariscaFiMod_entry_mem ariscaFi_spec6At (fun _ _ _ _ => trivial)
  let ⟨cRes, hcEq⟩ := compileAutoPar ariscaFiMod
  let polyVerRes : Except String Pack64PolyHandle :=
    match cRes, hcEq with
    | .error e, _ => .error (formatCompileError e)
    | .ok _, hcEq' =>
      let V0 := Verified6.ofSpec ariscaFiMod_moduleOk ariscaFiMod_externs
        ariscaFiMod_entry_mem ariscaFi_spec6At hcEq'.symm
      Pack64PolyHandle.ofVerified6 `ariscaFiUnit none (ariscaDom ·) false V0
        (fun _ _ _ _ => trivial)
  match polySpecRes, polyVerRes with
  | .ok pSpec, .ok pVer =>
    pSpec.matchAbi (ariscaAbi 16384) == some 16384 &&
    pSpec.matchAbi (ariscaAbi 65536) == some 65536 &&
    pSpec.matchAbi (canon3BufAbi 16384) == none &&
    (pSpec.run 64 #[aigFi, art]).toOption == some (0, #[]) &&
    (pSpec.run 16384 #[aigFi, art]).toOption == some (20, #[]) &&
    (pSpec.run 32768 #[aigFi, art]).toOption == some (20, #[]) &&
    (pVer.run 16384 #[aigFi, art]).toOption == some (20, #[]) &&
    (pVer.run 65536 #[aigFi, art]).toOption == some (20, #[])
  | _, _ => false

-- 3. `registerPack64PolyProc` + `registerPack64PolyVerified6` + `pack64InterpHook` dispatching
--    varying `workCap` scratch sizes against ONE registered poly entry per procedure.
private def runPolyRegistryTest : IO Bool := do
  clearPack64Registry
  let rAr ← registerPack64PolyProc ``ariscaUnit (ariscaProc ·)
  let rLr ← registerPack64PolyProc ``lratUnit (lratProc ·)
  if rAr.isOk && rLr.isOk then
    let aig := toBA mul2AigBytes
    let aigFi := ariscaFiInput1 aig
    let art := toBA mul2ArtBytes
    let cnf := toBA nvDimacsBytes
    let prfOk := toBA nvLratAcceptBytes
    let prfBad := toBA nvLratRejectBytes
    let o1 ← pack64InterpHook ``ariscaUnit 0 "arisca_check_bytes" (ariscaAbi 16000) #[aig, art]
    let o2 ← pack64InterpHook ``ariscaUnit 0 "arisca_check_bytes" (ariscaAbi 65536) #[aig, art]
    let l1 ← pack64InterpHook ``lratUnit 0 "lrat_check_bytes" (lratAbi 512) #[cnf, prfOk]
    let l2 ← pack64InterpHook ``lratUnit 0 "lrat_check_bytes" (lratAbi 4096) #[cnf, prfBad]
    let l3 ← pack64InterpHook ``lratUnit 0 "lrat_check_bytes" (lratAbi 16384) #[cnf, prfOk]
    let st ← getPack64HookStats
    let ⟨cRes, hcEq⟩ := compileAutoPar ariscaFiMod
    let vOk ← match cRes, hcEq with
      | .error _, _ => pure false
      | .ok _, hcEq' =>
        let V0 := Verified6.ofSpec ariscaFiMod_moduleOk ariscaFiMod_externs
          ariscaFiMod_entry_mem ariscaFi_spec6At hcEq'.symm
        let rv ← registerPack64PolyVerified6 `ariscaFiUnit none (ariscaDom ·) false V0
          (fun _ _ _ _ => trivial)
        let fv0 ← pack64InterpHook `ariscaFiUnit 0 "arisca_check_fi" (ariscaAbi 64) #[aigFi, art]
        let fv1 ← pack64InterpHook `ariscaFiUnit 0 "arisca_check_fi" (ariscaAbi 16384) #[aigFi, art]
        let fv2 ← pack64InterpHook `ariscaFiUnit 0 "arisca_check_fi" (ariscaAbi 65536) #[aigFi, art]
        let st2 ← getPack64HookStats
        pure (rv.isOk && fv0 == some (0, #[]) && fv1 == some (20, #[]) &&
          fv2 == some (20, #[]) && st2.polyCount == 3 && st2.hits == 8)
    clearPack64Registry
    return o1 == some (0, #[]) && o2 == some (0, #[]) &&
      l1 == some (1, #[]) && l2 == some (0, #[]) && l3 == some (1, #[]) &&
      st.fixedCount == 0 && st.polyCount == 2 && st.hits == 5 && st.misses == 0 && vOk
  else
    clearPack64Registry
    return false

/-- info: true -/
#guard_msgs in
#eval runPolyRegistryTest


#assert_std3 lratBytes_spec6At
#assert_std3 ariscaFi_spec6At

end LeanQbeTest.T.FastInterp.Pack64.AttestBridge
