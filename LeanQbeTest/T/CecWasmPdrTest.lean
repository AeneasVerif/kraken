/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.Wasm.BinaryProv
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Cec.Seq.Aiger19
import LeanQbe.T.Examples.Cec.IndInv.Model
import LeanQbe.T.Examples.Cec.IndInv.Link
import LeanQbe.T.Examples.Cec.IndInv.WasmPdr.WasmBytes
import LeanQbe.T.Examples.Cec.IndInv.WasmPdr.Bridge
meta import Lean
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.Wasm.BinaryProv
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cec.Seq.Aiger19
meta import LeanQbe.T.Examples.Cec.IndInv.Model
meta import LeanQbe.T.Examples.Cec.IndInv.Link
meta import LeanQbe.T.Examples.Cec.IndInv.WasmPdr.WasmBytes
meta import LeanQbe.T.Examples.Cec.IndInv.WasmPdr.Bridge

/-!
# End-to-End Zero-Hint Wasm-SFI IC3/PDR Unbounded Safety Test Suite (`CecWasmPdrTest`)

Live Paradigm-C verification and `<= std3` axiom audit for the freestanding acyclic C++20
IC3/PDR solver compiled to `wasm32` -> lowered via `LeanQbe.T.Wasm.Pipeline` (`ModuleOk` FREE!)
-> certified by verified C0 `aiger_indinv_check_bytes` (`0` solver WP LOC):

1. **Binary Provenance & Module Hygiene:** `14,108` B canonical 5-section `.wasm`, `35` acyclic
   Wasm-SFI PDR functions, closed `583`-fn `aigPdrLinkedMod` (`0` externs, `0` exits,
   `fiSupported == true`), standalone `36`-fn `pdrWasmFiMod`.
2. **LIVE Zero-Hint `aiger_pdr_prove_safe` (`583`-fn `FastInterp` + `fuse` + `Pack64`)** taking
   ONLY raw AIGER 1.9 sequential circuit bytes (**zero human-supplied invariants!**):
   - **1. 3-Bit One-Hot Ring Counter** (`I=0, L=3, A=1, B=1`): auto-proved (`20`).
   - **2. 2-Client Mutex Arbiter with Shadow `busy` Latch** (`I=2, L=3, A=9, B=1`): auto-proved
     (`20`).
   - **3. 3-Bit Mod-5 Counter with Enable** (`I=1, L=3, A=18, B=1`): auto-proved (`20`).
   - **4. Dual 3-Bit Counter Lockstep Invariant** (`I=1, L=6, A=30, B=1`, `Bad = (a2 ≠ b2)`):
     auto-synthesizes 6-clause bit-level lockstep invariant `a_i ↔ b_i` and certifies (`20`).
   - **5. 3-Entry Bounded FIFO Pipeline with `.one`-reset `empty` + `full` Shadow Flags**
     (`I=2, L=4, A=27, B=1`, `Bad = overflow ∨ underflow`): auto-proved (`20`).
   - **6. Constrained AIGER 1.9 (`C=1`) with `.one` Reset** (`I=1, L=1, A=1, B=1, C=1`):
     auto-proved (`20`).
   - **7. HWMCC'10 Legacy `B=0` Mode** (`I=1, L=1, O=1, A=0`): auto-proved (`20`).
   - **Unsafe & Malformed Rejection (zero false positives):** depth-0 unsafe, depth-3 counter
     overflow, buggy mutex arbiter missing priority interlock, buggy FIFO with stale `full` flag,
     truncated AIGER, tiny workspace → all return `0`.
3. **LIVE Two-Stage Paradigm-C Flow (`pdrWasmSynthesizeInv` -> `paradigmC_wasmPdr_certify_sound`
   -> `aigIndInvLinkedMod`):** inspects the synthesized `INV1` invariants from the Wasm-SFI
   sandbox and certifies every safe circuit while rejecting every unsafe circuit.
4. **Guarded Axiom & `Std3Guard` Checks (`<= std3`, `0` sorry, `0` unsafe, `0` `@[extern]`).**
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecWasmPdrTest

open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Link
open LeanQbe.T.Examples.Cec.IndInv.WasmPdr

/-! ## 1. Binary Provenance & Module Hygiene -/

#guard pdrWasmBytes.size == 14108
#guard pdrWasmBytes.extract 0 8 ==
  ⟨#[0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]⟩
#guard pdrWasmMod.fns.length == 35
#guard pdrWasmMod.externs.isEmpty
#guard pdrWasmMod.exits.isEmpty
#guard pdrWasmMod.fiSupported == true

#guard aigPdrLinkedMod.fns.length == 583
#guard aigPdrLinkedMod.externs.isEmpty
#guard aigPdrLinkedMod.exits.isEmpty
#guard aigPdrLinkedMod.fiSupported == true

#guard pdrWasmFiMod.fns.length == 36
#guard pdrWasmFiMod.externs.isEmpty
#guard pdrWasmFiMod.exits.isEmpty
#guard pdrWasmFiMod.fiSupported == true

/-! ## 2. Raw AIGER 1.9 Sequential Circuits (Zero Hand-Supplied Invariants!) -/

private def strBs (s : String) : List UInt8 := s.toUTF8.toList
private def toBA (xs : List UInt8) : ByteArray := ByteArray.mk xs.toArray

/-- Safe 1: 3-bit one-hot ring counter (`I=0, L=3, A=1, B=1`), active-low `s0`;
`s0' = ¬s2`, `s1' = ¬s0`, `s2' = s1`, `Bad = s1 ∧ s2`. -/
private def oneHotRing3Aig : List UInt8 :=
  strBs "aig 4 0 3 0 1 1\n7\n3\n4\n8\n" ++ [2, 2]

/-- Safe 2: 2-client mutex arbiter with shadow `busy` latch (`I=2, L=3, A=9, B=1`):
`g0' = (g0 ∧ req0) ∨ (¬busy ∧ req0)`, `g1' = (g1 ∧ req1) ∨ (¬busy ∧ ¬req0 ∧ req1)`,
`busy' = g0' ∨ g1'`, `Bad = g0 ∧ g1`. -/
private def mutexArbiter2Aig : List UInt8 :=
  strBs "aig 14 2 3 0 9 1\n17\n25\n27\n28\n" ++
    [6, 4, 3, 9, 1, 2, 10, 4, 9, 8, 2, 16, 1, 4, 2, 8, 20, 2]

/-- Safe 3: 3-bit mod-5 counter with enable (`I=1, L=3, A=18, B=1`):
counts `0 → 1 → 2 → 3 → 4 → 0` when `en = 1`; unreachable `5 → 6 → 7` leads to `Bad = 111`. -/
private def mod5CounterEnAig : List UInt8 :=
  strBs "aig 22 1 3 0 18 1\n33\n39\n45\n20\n" ++
    [ 3, 2, 2, 2, 1, 8, 10, 2, 1, 6, 4, 8, 5, 8, 1, 2, 2, 11
    , 14, 12, 26, 1, 1, 2, 16, 16, 30, 3, 1, 2, 14, 24, 34, 5, 1, 2 ]

/-- Safe 4: dual 3-bit counter lockstep invariant (`I=1, L=6, A=30, B=1`):
two independently structured 3-bit counters `(a0,a1,a2)` and `(b0,b1,b2)` incremented on shared
enable `en`, with `Bad = (a2 ≠ b2)`. Requires multi-step carry-chain invariant `a_i ↔ b_i`. -/
private def dualCounterLockstepAig : List UInt8 :=
  strBs "aig 37 1 6 0 30 1\n21\n29\n37\n57\n63\n69\n75\n" ++
    [ 12, 1, 13, 3, 1, 2, 18, 2, 1, 17, 4, 15, 1, 2, 8, 16, 1, 23, 4, 21
    , 1, 2, 26, 1, 27, 3, 1, 2, 32, 2, 1, 31, 4, 29, 1, 2, 41, 9, 44, 7
    , 1, 2, 15, 41, 48, 9, 1, 2, 13, 49, 52, 11, 1, 2, 55, 7, 58, 5, 1, 2 ]

/-- Safe 5: 3-entry bounded FIFO pipeline (`I=2, L=4, A=27, B=1`):
2-bit count `(c0, c1)` + shadow `.one`-reset `empty` + shadow `full`; inputs `(enq, deq)`;
`Bad = (enq ∧ ¬full ∧ c0 ∧ c1) ∨ (deq ∧ ¬empty ∧ ¬c0 ∧ ¬c1)` (overflow or underflow). -/
private def fifo3SafetyAig : List UInt8 :=
  strBs "aig 33 2 4 0 27 1\n45\n57\n58 1\n60\n67\n" ++
    [ 1, 11, 5, 7, 1, 3, 4, 1, 14, 1, 15, 3, 1, 2, 20, 2, 21, 2
    , 1, 2, 14, 13, 15, 15, 1, 2, 22, 11, 3, 20, 1, 2, 13, 13, 27, 13
    , 1, 2, 25, 9, 3, 32, 1, 2, 2, 12, 3, 12, 34, 14, 34, 14, 1, 2 ]

/-- Safe 6: constrained AIGER 1.9 (`I=1, L=1, A=1, B=1, C=1`) with `.one` reset. -/
private def constrainedResetOneAig : List UInt8 :=
  strBs "aig 3 1 1 0 1 1 1\n6 1\n5\n2\n" ++ [2, 2]

/-- Safe 7: HWMCC'10 legacy `B = 0` mode (`I=1, L=1, O=1, A=0`). -/
private def legacyB0Aig : List UInt8 :=
  strBs "aig 2 1 1 1 0\n4\n4\n"

/-- Unsafe 1: cycle-0 bad (`Bad = ¬s0` with `s0` reset `0`). -/
private def unsafeDepth0Aig : List UInt8 :=
  strBs "aig 1 0 1 0 0 1\n2\n3\n"

/-- Unsafe 2: 2-bit counter `0 → 1 → 2 → 3` with `Bad = s0 ∧ s1` (reachable at cycle 3). -/
private def unsafeCounter3Aig : List UInt8 :=
  strBs "aig 6 0 2 0 4 1\n3\n11\n12\n" ++ [2, 1, 3, 3, 1, 2, 8, 2]

/-- Unsafe 3: buggy 2-client arbiter missing `¬req0` priority interlock (cycle-1 CEX). -/
private def unsafeBuggyArbiterAig : List UInt8 :=
  strBs "aig 13 2 3 0 8 1\n17\n23\n25\n26\n" ++
    [6, 4, 3, 9, 1, 2, 10, 4, 9, 7, 1, 2, 2, 6, 18, 2]

/-- Unsafe 4: buggy FIFO updating `full` from stale `cnt` instead of `cnt'` (overflows). -/
private def unsafeBuggyFifoAig : List UInt8 :=
  strBs "aig 32 2 4 0 26 1\n45\n57\n58 1\n28\n65\n" ++
    [ 1, 11, 5, 7, 1, 3, 4, 1, 14, 1, 15, 3, 1, 2, 20, 2, 21, 2
    , 1, 2, 14, 13, 15, 15, 1, 2, 22, 11, 3, 20, 1, 2, 13, 13, 27, 13
    , 1, 2, 25, 9, 3, 32, 1, 2, 2, 12, 32, 14, 32, 14, 1, 2 ]

#guard (parseAiger19 oneHotRing3Aig).isSome
#guard (parseAiger19 mutexArbiter2Aig).isSome
#guard (parseAiger19 mod5CounterEnAig).isSome
#guard (parseAiger19 dualCounterLockstepAig).isSome
#guard (parseAiger19 fifo3SafetyAig).isSome
#guard (parseAiger19 constrainedResetOneAig).isSome
#guard (parseAiger19 legacyB0Aig).isSome
#guard (parseAiger19 unsafeDepth0Aig).isSome
#guard (parseAiger19 unsafeCounter3Aig).isSome
#guard (parseAiger19 unsafeBuggyArbiterAig).isSome
#guard (parseAiger19 unsafeBuggyFifoAig).isSome

/-! ## 3. LIVE Zero-Hint `aiger_pdr_prove_safe` (`583`-Fn `FastInterp` + `Pack64`) -/

/-- Run zero-hint `aiger_pdr_prove_safe` via fused `Pack64` (`1.75 MiB` workspace = `1 MiB`
Wasm-SFI PDR sandbox + `768 KiB` verified C0 checker workspace). -/
private def runPdrPacked (V : Verified6) (hPre : ∀ a b n, V.Pre a b n)
    (pp : PackedProg) (aigBs : List UInt8) (workCap : Nat := 1835008) : UInt64 :=
  let aig := toBA aigBs
  if hFit : aig.size + ByteArray.empty.size + workCap < USize.size then
    runFastInterpPackedRc V pp aig ByteArray.empty workCap (hPre _ _ _) hFit
  else 999

private def runPdrUnpacked (V : Verified6) (hPre : ∀ a b n, V.Pre a b n)
    (aigBs : List UInt8) (workCap : Nat := 1835008) : UInt64 :=
  let aig := toBA aigBs
  if hFit : aig.size + ByteArray.empty.size + workCap < USize.size then
    runFastInterpRc V aig ByteArray.empty workCap (hPre _ _ _) hFit
  else 999

-- Compile `583`-fn `aigPdrLinkedMod` ONCE, fuse + Pack64, and automatically prove unbounded
-- safety (zero human-supplied invariants!) on 7 sequential AIGER 1.9 circuits + reject 4 unsafe
-- circuits and malformed/tiny-workspace inputs!
#guard
  match hc : FastInterp.compile aigPdrLinkedMod with
  | .error _ => false
  | .ok _ =>
    let V0 := aigPdr_verified6 hc
    let V := V0.fuse
    let pp := V.pack64
    let runP (a : List UInt8) (w : Nat := 1835008) : UInt64 :=
      runPdrPacked V (fun _ _ _ => trivial) pp a w
    let runU (a : List UInt8) (w : Nat := 1835008) : UInt64 :=
      runPdrUnpacked V0 (fun _ _ _ => trivial) a w
    -- 7 non-trivial safe sequential circuits (ZERO human-supplied invariants!)
    let s1 := runP oneHotRing3Aig == 20
    let s1_par := runU oneHotRing3Aig == 20
    let s2 := runP mutexArbiter2Aig == 20
    let s3 := runP mod5CounterEnAig == 20
    let s4 := runP dualCounterLockstepAig == 20
    let s5 := runP fifo3SafetyAig == 20
    let s6 := runP constrainedResetOneAig == 20
    let s7 := runP legacyB0Aig == 20
    -- 4 unsafe sequential circuits + malformed/boundary inputs (all must return 0!)
    let u1 := runP unsafeDepth0Aig == 0
    let u2 := runP unsafeCounter3Aig == 0
    let u3 := runP unsafeBuggyArbiterAig == 0
    let u4 := runP unsafeBuggyFifoAig == 0
    let u_trunc := runP (oneHotRing3Aig.take 10) == 0
    let u_tiny := runP oneHotRing3Aig 64 == 0
    s1 && s1_par && s2 && s3 && s4 && s5 && s6 && s7 &&
    u1 && u2 && u3 && u4 && u_trunc && u_tiny

/-! ## 4. LIVE Two-Stage Paradigm-C Synthesis + Certification (`paradigmC_wasmPdr_certify_sound`) -/

#guard
  match hcW : FastInterp.compile pdrWasmFiMod, hcC : FastInterp.compile aigIndInvLinkedMod with
  | .ok _, .ok _ =>
    let VW := (pdrWasmFi_verified6 hcW).fuse
    let ppW := VW.pack64
    let VC := (aigIndInv_verified6 hcC).fuse
    let ppC := VC.pack64
    let oracle (aig : ByteArray) : ByteArray :=
      pdrWasmSynthesizeInv VW (fun _ _ _ => trivial) ppW aig
    let cert (aigBs : List UInt8) (L : Nat) : Bool :=
      let aig := toBA aigBs
      let inv := oracle aig
      let parsedOk := (parseIndInv inv.data.toList L).isSome
      if hFit : aig.size + inv.size + 655360 < USize.size then
        parsedOk && runFastInterpPackedRc VC ppC aig inv 655360 trivial hFit == 20
      else false
    let rej (aigBs : List UInt8) : Bool :=
      let aig := toBA aigBs
      let inv := oracle aig
      if hFit : aig.size + inv.size + 655360 < USize.size then
        inv.size == 0 && runFastInterpPackedRc VC ppC aig inv 655360 trivial hFit == 0
      else false
    cert oneHotRing3Aig 3 &&
    cert mutexArbiter2Aig 3 &&
    cert mod5CounterEnAig 3 &&
    cert dualCounterLockstepAig 6 &&
    cert fifo3SafetyAig 4 &&
    cert constrainedResetOneAig 1 &&
    cert legacyB0Aig 1 &&
    rej unsafeDepth0Aig &&
    rej unsafeCounter3Aig &&
    rej unsafeBuggyArbiterAig &&
    rej unsafeBuggyFifoAig
  | _, _ => false

/-! ## 5. Guarded Axiom & `Std3Guard` Audits (`<= std3`, `0` Sorry, `0` Unsafe) -/

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.WasmPdr.pdrWasmBytes_size' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pdrWasmBytes_size

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.WasmPdr.pdrWasmCoreBinaryProv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pdrWasmCoreBinaryProv

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.WasmPdr.pdrWasmBinaryProv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pdrWasmBinaryProv

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.WasmPdr.pdrWasm_decodeNormalizeAndLower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pdrWasm_decodeNormalizeAndLower

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.WasmPdr.pdrWasmMod_acyclic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pdrWasmMod_acyclic

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.WasmPdr.pdrWasmMod_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pdrWasmMod_moduleOk

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.WasmPdr.aigPdrLinked_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aigPdrLinked_moduleOk

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.WasmPdr.aiger_pdr_prove_safe_linked_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aiger_pdr_prove_safe_linked_sound

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.WasmPdr.aiger_pdr_prove_safe_kInduction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aiger_pdr_prove_safe_kInduction

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.WasmPdr.aigPdr_spec6At' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aigPdr_spec6At

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.WasmPdr.aiger_pdr_prove_safe_runFastInterpRc_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aiger_pdr_prove_safe_runFastInterpRc_sound

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.WasmPdr.aiger_pdr_prove_safe_runFastInterpPackedRc_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aiger_pdr_prove_safe_runFastInterpPackedRc_sound

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.WasmPdr.pdrWasmFiMod_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pdrWasmFiMod_moduleOk

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.WasmPdr.paradigmC_wasmPdr_certify_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paradigmC_wasmPdr_certify_sound

run_meta do
  for declNm in
      [ ``LeanQbe.T.Examples.Cec.IndInv.WasmPdr.pdrWasmBytes_size
      , ``LeanQbe.T.Examples.Cec.IndInv.WasmPdr.pdrWasmCoreBinaryProv
      , ``LeanQbe.T.Examples.Cec.IndInv.WasmPdr.pdrWasmBinaryProv
      , ``LeanQbe.T.Examples.Cec.IndInv.WasmPdr.pdrWasm_decodeNormalizeAndLower
      , ``LeanQbe.T.Examples.Cec.IndInv.WasmPdr.pdrWasmMod_acyclic
      , ``LeanQbe.T.Examples.Cec.IndInv.WasmPdr.pdrWasmMod_moduleOk ] do
    let rep ← LeanQbe.T.Native.Std3Guard.auditDeclStd3 declNm
    if !rep.disallowedAxioms.isEmpty || !rep.unsafeDecls.isEmpty ||
        !rep.externDecls.isEmpty || !rep.missingDecls.isEmpty || rep.kernelError?.isSome then
      let msg := rep.formatErrors s!"{declNm}"
      throwError "CecWasmPdrTest Std3Guard audit failed on {declNm}:\n{msg}"
    for (c, _) in rep.implementedByDecls do
      unless c.getRoot == `Std do
        throwError "unexpected non-Std @[implemented_by] {c} in {declNm}"

end LeanQbeTest.T.CecWasmPdrTest
