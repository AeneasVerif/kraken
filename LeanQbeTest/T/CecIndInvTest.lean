/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.Examples.Cec.Seq.Aiger19
import LeanQbe.T.Examples.Cec.IndInv.Model
import LeanQbe.T.Examples.Cec.IndInv.Src.Module
import LeanQbe.T.Examples.Cec.IndInv.Link
import LeanQbe.T.Examples.Cec.IndInv.Proofs.FullNv
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.NvKit.InterpPin
meta import LeanQbe.T.Examples.Cec.Seq.Aiger19
meta import LeanQbe.T.Examples.Cec.IndInv.Model
meta import LeanQbe.T.Examples.Cec.IndInv.Src.Module
meta import LeanQbe.T.Examples.Cec.IndInv.Link
meta import LeanQbe.T.Examples.Cec.IndInv.Proofs.FullNv

/-!
# Verified AIGER 1.9 Inductive-Invariant Checker Test Suite (`CecIndInvTest`)

End-to-end test and axiom-audit suite for the verified C0 inductive-invariant checker
(`aiger_indinv_check_bytes`, `27`-fn `aigIndInvModule`, closed `547`-fn `aigIndInvLinkedMod`):

1. **Module Hygiene:** `27` own fns (`<= 6` args, acyclic, `0` exits, sole extern
   `cec_check_bytes`), closed `547`-fn `aigIndInvLinkedMod` (`0` externs, `0` exits,
   `fiSupported == true`).
2. **Pure Model & Unbounded Safety:** `INV1` round-trip, `checkInit`, `indInvProb` miter
   construction, and pure unbounded safety theorems.
3. **LIVE Closed `547`-Fn `FastInterp` (`Verified6` + `fuse` + `Pack64`) on 5 Sequential AIGER 1.9
   Circuits (plus rejection of weak/non-inductive/bad-init/malformed inputs):**
   - **3-Bit One-Hot Ring Counter** (`I=0, L=3, A=1`): fails 1-induction on `¬Bad` and partial
     invariants; accepted (`20`) with the 3-clause PDR invariant ⇒ `∀ k, ¬Bad(state_k)`.
   - **2-Client Mutex Arbiter with Shadow `busy` Latch** (`I=2, L=3, A=9`): fails 1-induction on
     `¬Bad` (`¬g0 ∨ ¬g1`) and partial invariant; accepted (`20`) via Tier-1 Kitten SAT with the
     3-clause PDR invariant `[¬g0 ∨ ¬g1, ¬g0 ∨ busy, ¬g1 ∨ busy]` ⇒ `∀ k, ¬Bad(state_k)`.
   - **3-Bit Mod-5 Counter with Enable** (`I=1, L=3, A=18`): fails 1-induction on `¬Bad` and
     1-clause strengthening; accepted (`20`) with `[¬s2 ∨ ¬s1, ¬s2 ∨ ¬s0]` ⇒ `∀ k, ¬Bad(state_k)`.
   - **Constrained AIGER 1.9 (`C = 1`) with `.one` Reset** (`I=1, L=1, A=1`): accepted (`20`)
     with `[s0]`; rejects bad-init `[¬s0]` and weak `[]`.
   - **HWMCC'10 Legacy `B = 0` Circuit** (`O = 1`): accepted (`20`) with `[¬s0]`.
   - **Negative / Malformed Inputs:** bad `INV1` magic/version, truncated/trailing bytes, bad
     `prop`, out-of-range latch literal, empty clause, tiny `work_cap`, malformed AIGER → all `0`.
4. **Paradigm-C Wasm-SFI PDR/IC3 Prototype Integration:** shows how an untrusted Wasm-SFI PDR/IC3
   solver (`0` solver proof LOC) plugs straight into `aiger_indinv_check_bytes` for certified
   unbounded hardware safety.
5. **Guarded Axiom Checks (`<= std3`):** every headline theorem checked via `#guard_msgs`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecIndInvTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.IndInv.Src.Module
open LeanQbe.T.Examples.Cec.IndInv.Proofs.Full
open LeanQbe.T.Examples.Cec.IndInv.Link
open LeanQbe.T.Examples.Cec.IndInv.Proofs.FullNv

/-! ## 1. Module Hygiene -/

#guard aigIndInvModule.fns.length == 27
#guard (aigIndInvModule.fns.map Fn.name).eraseDups.length == 27
#guard aigIndInvModule.checkAcyclic == true
#guard aigIndInvModule.fns.all (fun f => f.as.length <= 6)
#guard aigIndInvModule.exits.isEmpty
#guard aigIndInvModule.externs.length == 1
#guard aigIndInvModule.externs.map Extern.name == ["cec_check_bytes"]

#guard aigIndInvLinkedMod.fns.length == 547
#guard aigIndInvLinkedMod.externs.isEmpty
#guard aigIndInvLinkedMod.exits.isEmpty
#guard aigIndInvLinkedMod.fiSupported == true

private theorem aigIndInvWfCheck : ∀ f ∈ aigIndInvLinkedMod.fns, Fn.Wf f :=
  aigIndInvLinkedMod_wf

/-! ## 2. Concrete Sequential AIGER 1.9 Circuits & PDR Invariants -/

private def strBs (s : String) : List UInt8 := s.toUTF8.toList
private def toBA (xs : List UInt8) : ByteArray := ByteArray.mk xs.toArray

private def invBytes (prop : Nat) (clauses : List (List UInt32)) : List UInt8 :=
  encodeIndInv { prop := prop, clauses := clauses }

/-- Circuit 1: 3-bit one-hot ring counter (`I=0, L=3, A=1, B=1`), active-low `s0` so reset `000`
encodes `(1,0,0)`; `s0' = ¬s2`, `s1' = ¬s0`, `s2' = s1`, `Bad = s1 ∧ s2`. -/
private def oneHotRing3Aig : List UInt8 :=
  strBs "aig 4 0 3 0 1 1\n7\n3\n4\n8\n" ++ [2, 2]

/-- Circuit 2: 2-client mutex arbiter with shadow `busy` latch (`I=2, L=3, A=9, B=1`):
`g0' = (g0 ∧ req0) ∨ (¬busy ∧ req0)`, `g1' = (g1 ∧ req1) ∨ (¬busy ∧ ¬req0 ∧ req1)`,
`busy' = g0' ∨ g1'`, `Bad = g0 ∧ g1`. -/
private def mutexArbiter2Aig : List UInt8 :=
  strBs "aig 14 2 3 0 9 1\n17\n25\n27\n28\n" ++
    [6, 4, 3, 9, 1, 2, 10, 4, 9, 8, 2, 16, 1, 4, 2, 8, 20, 2]

/-- Circuit 3: 3-bit mod-5 counter with enable (`I=1, L=3, A=18, B=1`):
counts `0 → 1 → 2 → 3 → 4 → 0` when `en = 1`, holds when `en = 0`; unreachable states `5 → 6 → 7`
increment into `Bad = s2 ∧ s1 ∧ s0` (`7 = 111`). -/
private def mod5CounterEnAig : List UInt8 :=
  strBs "aig 22 1 3 0 18 1\n33\n39\n45\n20\n" ++
    [ 3, 2, 2, 2, 1, 8, 10, 2, 1, 6, 4, 8, 5, 8, 1, 2, 2, 11
    , 14, 12, 26, 1, 1, 2, 16, 16, 30, 3, 1, 2, 14, 24, 34, 5, 1, 2 ]

/-- Circuit 4: constrained AIGER 1.9 (`I=1, L=1, A=1, B=1, C=1`) with `.one` reset (`6 1`):
`s0` starts `1`, `s0' = en ∧ s0`, environment constraint `en = 1`, `Bad = ¬s0`. -/
private def constrainedResetOneAig : List UInt8 :=
  strBs "aig 3 1 1 0 1 1 1\n6 1\n5\n2\n" ++ [2, 2]

/-- Circuit 5: HWMCC'10 legacy `B = 0` mode (`I=1, L=1, O=1, A=0`): output `4` (`s0`) acts as the
single bad literal, `s0' = s0`. -/
private def legacyB0Aig : List UInt8 :=
  strBs "aig 2 1 1 1 0\n4\n4\n"

-- Pure model round-trip & miter sanity checks
#guard (parseAiger19 oneHotRing3Aig).isSome
#guard (parseAiger19 mutexArbiter2Aig).isSome
#guard (parseAiger19 mod5CounterEnAig).isSome
#guard (parseAiger19 constrainedResetOneAig).isSome
#guard (parseAiger19 legacyB0Aig).isSome

#guard
  let ci : IndInv := { prop := 0, clauses := [[1, 3], [1, 4], [3, 4]] }
  parseIndInv (encodeIndInv ci) 3 == some ci

#guard
  match parseAiger19 mutexArbiter2Aig with
  | some g =>
    let ci : IndInv := { prop := 0, clauses := [[1, 3], [1, 4], [3, 4]] }
    (indInvProb g ci).map (fun p => (p.orig.A, p.orig.nodes.size, p.outs.length)) ==
      some (5, 9 + 0 + 1 + 3 + 2 * 6, 4)
  | none => false

/-! ## 3. LIVE Closed `547`-Fn `FastInterp` Execution (`Verified6` + `fuse` + `Pack64`) -/

/-- Run a single `(aigBs, invBs)` query on pre-compiled fused `V` + `pp` via `Pack64` with
`workCap = 655360` (640 KiB, engaging Tier-0 strash + Tier-1 Kitten SAT). -/
private def runPacked (V : Verified6) (hPre : ∀ a b n, V.Pre a b n)
    (pp : PackedProg) (aigBs invBs : List UInt8) (workCap : Nat := 655360) : UInt64 :=
  let aig := toBA aigBs
  let inv := toBA invBs
  if hFit : aig.size + inv.size + workCap < USize.size then
    runFastInterpPackedRc V pp aig inv workCap (hPre _ _ _) hFit
  else 999

/-- Same query via unpacked `runFastInterpRc` (to check unpacked/packed parity). -/
private def runUnpacked (V : Verified6) (hPre : ∀ a b n, V.Pre a b n)
    (aigBs invBs : List UInt8) (workCap : Nat := 655360) : UInt64 :=
  let aig := toBA aigBs
  let inv := toBA invBs
  if hFit : aig.size + inv.size + workCap < USize.size then
    runFastInterpRc V aig inv workCap (hPre _ _ _) hFit
  else 999

-- Compile `547`-fn `aigIndInvLinkedMod` ONCE, fuse + Pack64, and run all positive & negative
-- hardware verification benchmarks live inside verified `FastInterp`!
#guard
  match hc : FastInterp.compile aigIndInvLinkedMod with
  | .error _ => false
  | .ok _ =>
    let V0 := aigIndInv_verified6 hc
    let V := V0.fuse
    let pp := V.pack64
    let runP (a i : List UInt8) (w : Nat := 655360) : UInt64 :=
      runPacked V (fun _ _ _ => trivial) pp a i w
    let runU (a i : List UInt8) (w : Nat := 655360) : UInt64 :=
      runUnpacked V0 (fun _ _ _ => trivial) a i w
    -- 1. 3-Bit One-Hot Ring Counter (unbounded safety + 4 rejected candidates)
    let r1_ok := runP oneHotRing3Aig (invBytes 0 [[3, 5], [0, 3], [0, 5]]) == 20
    let r1_par := runU oneHotRing3Aig (invBytes 0 [[3, 5], [0, 3], [0, 5]]) == 20
    let r1_empty := runP oneHotRing3Aig (invBytes 0 []) == 0
    let r1_nbad := runP oneHotRing3Aig (invBytes 0 [[3, 5]]) == 0
    let r1_part := runP oneHotRing3Aig (invBytes 0 [[3, 5], [0, 3]]) == 0
    let r1_init := runP oneHotRing3Aig (invBytes 0 [[0]]) == 0
    -- 2. 2-Client Mutex Arbiter with Shadow `busy` Latch (genuine CDCL SAT via Kitten!)
    let r2_ok := runP mutexArbiter2Aig (invBytes 0 [[1, 3], [1, 4], [3, 4]]) == 20
    let r2_empty := runP mutexArbiter2Aig (invBytes 0 []) == 0
    let r2_nbad := runP mutexArbiter2Aig (invBytes 0 [[1, 3]]) == 0
    let r2_part := runP mutexArbiter2Aig (invBytes 0 [[1, 3], [1, 4]]) == 0
    -- 3. 3-Bit Mod-5 Counter with Enable (18 AND gates, 2-step strengthening required!)
    let r3_ok := runP mod5CounterEnAig (invBytes 0 [[5, 3], [5, 1]]) == 20
    let r3_empty := runP mod5CounterEnAig (invBytes 0 []) == 0
    let r3_nbad := runP mod5CounterEnAig (invBytes 0 [[5, 3, 1]]) == 0
    let r3_part := runP mod5CounterEnAig (invBytes 0 [[5, 3]]) == 0
    -- 4. Constrained AIGER 1.9 (`C = 1`) with `.one` Reset
    let r4_ok := runP constrainedResetOneAig (invBytes 0 [[0]]) == 20
    let r4_empty := runP constrainedResetOneAig (invBytes 0 []) == 0
    let r4_init := runP constrainedResetOneAig (invBytes 0 [[1]]) == 0
    -- 5. HWMCC'10 Legacy `B = 0` mode + NV hold circuit
    let r5_ok := runP legacyB0Aig (invBytes 0 [[1]]) 8192 == 20
    let r5_nv := runP indInvNvAigBs indInvNvOkBs 8192 == 20
    -- 6. Malformed & boundary rejection tests (all must return 0)
    let badMagic := [0x00, 0x56, 0x4E, 0x49] ++ (indInvNvOkBs.drop 4)
    let badVer := (indInvNvOkBs.take 4) ++ [2, 0, 0, 0] ++ (indInvNvOkBs.drop 8)
    let truncInv := indInvNvOkBs.take 18
    let trailInv := indInvNvOkBs ++ [0]
    let badProp := invBytes 1 [[1]]
    let badLit := invBytes 0 [[2]]
    let emptyCl := invBytes 0 [[]]
    let r6_all :=
      runP indInvNvAigBs badMagic 8192 == 0 &&
      runP indInvNvAigBs badVer 8192 == 0 &&
      runP indInvNvAigBs truncInv 8192 == 0 &&
      runP indInvNvAigBs trailInv 8192 == 0 &&
      runP indInvNvAigBs badProp 8192 == 0 &&
      runP indInvNvAigBs badLit 8192 == 0 &&
      runP indInvNvAigBs emptyCl 8192 == 0 &&
      runP indInvNvAigBs indInvNvOkBs 64 == 0 &&
      runP (oneHotRing3Aig.take 10) (invBytes 0 [[3, 5], [0, 3], [0, 5]]) 8192 == 0
    r1_ok && r1_par && r1_empty && r1_nbad && r1_part && r1_init &&
    r2_ok && r2_empty && r2_nbad && r2_part &&
    r3_ok && r3_empty && r3_nbad && r3_part &&
    r4_ok && r4_empty && r4_init &&
    r5_ok && r5_nv && r6_all

/-! ## 4. Paradigm-C Wasm-SFI PDR/IC3 Prototype Integration (`0` Solver Proof LOC)

An untrusted PDR/IC3 engine (e.g., an AIGER 1.9 IC3 solver compiled to Wasm32 and lowered via
LeanQbe's verified Wasm-to-C0 SFI frontend `LeanQbe.Claims.Core.WasmSfi` / `Cec/HybLink`) requires
**zero proof LOC** about PDR/IC3 heuristics, frame generalization, or ternary simulation:

1. **Sandboxed candidate synthesis:** Host places the AIGER 1.9 bytes into the Wasm guest's
   `WasmVmCtx` linear memory and invokes the untrusted Wasm-SFI PDR/IC3 entrypoint. Wasm-SFI
   guarantees memory isolation and fuel-bounded termination; the guest writes a candidate `INV1`
   clause list `invBytes` into linear memory.
2. **Verified certification (`aiger_indinv_check_bytes`):** Host passes `(aigBytes, invBytes)`
   directly to the closed `547`-fn verified checker `aiger_indinv_check_bytes` (via `FastInterp`
   `runFastInterpPackedRc` or native C/JIT).
3. **Unbounded safety certificate:** If the untrusted PDR/IC3 solver has any bug,
   `aiger_indinv_check_bytes` returns `0` (reject). Whenever it returns `20`,
   `aigIndInv_runFastInterpPackedRc_sound` (and `aiger_indinv_linked_sound`) delivers a
   kernel-checked unbounded hardware safety theorem `∀ k : Nat, ¬ g.BadReachableAt ci.prop k`
   (`<= std3`, `0` solver proof LOC).
-/

/-- Prototype Paradigm-C certification combinator: given any untrusted PDR/IC3 oracle
`pdrOracle : ByteArray → ByteArray` (e.g. executed inside a Wasm-SFI sandbox, `0` proof LOC),
certifying its `INV1` output with verified `aiger_indinv_check_bytes` yields unbounded safety
`g.Safe ci.prop` whenever the checker returns `20`. -/
private theorem paradigmC_wasmPdr_certify_sound {P : Prog}
    (hc : FastInterp.compile aigIndInvLinkedMod = .ok P)
    (pp : PackedProg) (pdrOracle : ByteArray → ByteArray)
    (aig : ByteArray) (workCap : Nat)
    (hFit : aig.size + (pdrOracle aig).size + workCap < USize.size)
    (h20 : runFastInterpPackedRc (aigIndInv_verified6 hc).fuse pp aig (pdrOracle aig)
      workCap trivial hFit = 20) :
    ∃ (g : Aiger19) (ci : IndInv),
      parseAiger19 aig.data.toList = some g ∧
      parseIndInv (pdrOracle aig).data.toList g.base.L = some ci ∧
      ∀ k : Nat, ¬ g.BadReachableAt ci.prop k := by
  obtain ⟨g, ci, hP, hCi, _, _, _, hSafe⟩ :=
    aigIndInv_runFastInterpPackedRc_sound hc pp aig (pdrOracle aig) workCap hFit h20
  exact ⟨g, ci, hP, hCi, hSafe⟩

-- Kernel-verified NV-1 unbounded safety witness check
private theorem nvUnboundedSafeCheck : indInvNvG.Safe 0 := aig_indinv_nv_safe_spec

/-! ## 5. Guarded Axiom Checks (`<= std3`, `0` Unwrapped Output Lines) -/

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.indInv_implies_safe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms indInv_implies_safe

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.indInv_implies_kInduction_monitor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms indInv_implies_kInduction_monitor

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.IndInv.indInvProb_miterEquiv_implies_safe'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IndInv.indInvProb_miterEquiv_implies_safe

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.Proofs.Full.aigIndInv_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aigIndInv_moduleOk

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.Link.aigIndInvLinked_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aigIndInvLinked_moduleOk

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.Link.aiger_indinv_linked_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aiger_indinv_linked_sound

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.Link.aigIndInv_spec6At' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aigIndInv_spec6At

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.Link.aigIndInv_runFastInterpRc_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aigIndInv_runFastInterpRc_sound

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.Link.aigIndInv_runFastInterpPackedRc_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aigIndInv_runFastInterpPackedRc_sound

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.Proofs.FullNv.aig_indinv_nv_accept' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aig_indinv_nv_accept

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.Proofs.FullNv.aig_indinv_nv_reject_init' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aig_indinv_nv_reject_init

/-- info: 'LeanQbe.T.Examples.Cec.IndInv.Proofs.FullNv.aig_indinv_nv_safe_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aig_indinv_nv_safe_spec

end LeanQbeTest.T.CecIndInvTest
