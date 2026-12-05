/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.Examples.Cec.Seq.Aiger19
import LeanQbe.T.Examples.Cec.Witness.Src.Module
import LeanQbe.T.Examples.Cec.Witness.Spec.Model
import LeanQbe.T.Examples.Cec.Witness.Spec.Core
import LeanQbe.T.Examples.Cec.Witness.Proofs.Full
import LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv
import LeanQbe.Claims.Core.AigerWitness
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.NvKit.InterpPin
meta import LeanQbe.T.Examples.Cec.Seq.Aiger19
meta import LeanQbe.T.Examples.Cec.Witness.Src.Module
meta import LeanQbe.T.Examples.Cec.Witness.Spec.Model
meta import LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv

/-!
# Verified HWMCC Safety-Witness Checker Runtime & Regression Tests (`AigerWitnessTest`)

Tests the standalone `23`-fn `aigWitnessModule` (`externs := []`, `exits := []`) via
`NvKit.runCall` over `nvWitnessTbl` and unit-tests `parseWitness19`:
1. Module hygiene (`23` fns, acyclic, `<= 6` args, `Fn.Wf`, `0` externs/exits).
2. `parseWitness19` grammar acceptance/rejection (`'0'/'1'/'x'`, `L=0`, `I=0`, trailing tail,
   reject `j<i>`, multi-prop, status `0`/`2`, leading `c`, 0 frames, missing `.`).
3. End-to-end `aig_check_witness` interpreter tests: 1-latch toggle (`10` vs `0`), `'x'` grounding
   for reset-`1` / reset-`0` / `.undef` latches and primary inputs, `C > 0` constraint enforcement,
   HWMCC'10 legacy `B = 0` mode, non-zero `J`/`F` skipping, trailing-frame validation, and
   malformed/insufficient-capacity rejection.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AigerWitnessTest

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Witness.Src.Module
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.Witness.Proofs.Full
open LeanQbe.T.Examples.Cec.Witness.Proofs.FullNv

/-! ## 1. Standalone Module Hygiene -/

#guard aigWitnessModule.fns.length == 23
#guard aigWitnessModule.externs.isEmpty
#guard aigWitnessModule.exits.isEmpty
#guard aigWitnessModule.checkAcyclic == true
#guard aigWitnessModule.fns.all (fun f => f.as.length <= 6)
#guard (aigWitnessModule.fns.map Fn.name).eraseDups.length == 23

private theorem aigWitnessWfCheck : ∀ f ∈ aigWitnessModule.fns, Fn.Wf f :=
  aigWitnessFns_wf

/-! ## 2. Pure `parseWitness19` Grammar Unit Tests -/

private def strBs (s : String) : List UInt8 := s.toUTF8.toList

#guard (parseWitness19 (strBs "1\nb0\n0\n\n\n.\n") 0 1).isSome
#guard (parseWitness19 (strBs "1\nb0\n01x\n1x\n00\n.ignored tail") 2 3) ==
  some { prop := 0, init := #[some false, some true, none],
         frames := #[#[some true, none], #[some false, some false]] }
#guard (parseWitness19 (strBs "1\nb2\n\n01\n.\n") 2 0) ==
  some { prop := 2, init := #[], frames := #[#[some false, some true]] }
#guard (parseWitness19 (strBs "1\nj0\n0\n\n.\n") 0 1).isNone
#guard (parseWitness19 (strBs "1\nb0 b1\n0\n\n.\n") 0 1).isNone
#guard (parseWitness19 (strBs "0\nb0\n0\n\n.\n") 0 1).isNone
#guard (parseWitness19 (strBs "2\nb0\n0\n\n.\n") 0 1).isNone
#guard (parseWitness19 (strBs "c comment\n1\nb0\n0\n\n.\n") 0 1).isNone
#guard (parseWitness19 (strBs "1\nb0\n0\n.\n") 0 1).isNone
#guard (parseWitness19 (strBs "1\nb0\n0\n\n") 0 1).isNone
#guard (parseWitness19 (strBs "1\nb0\n02\n\n.\n") 0 2).isNone

/-! ## 3. Runtime `NvKit.runCall` Harness for `aig_check_witness` -/

private def u32LE (w : Nat) : List UInt8 :=
  [ UInt8.ofNat (w % 256)
  , UInt8.ofNat ((w / 256) % 256)
  , UInt8.ofNat ((w / 65536) % 256)
  , UInt8.ofNat ((w / 16777216) % 256) ]

private def u64LE (w : Nat) : List UInt8 :=
  u32LE (w % 2 ^ 32) ++ u32LE (w / 2 ^ 32)

private def runWit (aigBs witBs : List UInt8) (workCap : Nat := 2048) : Option (BitVec 64) :=
  let descAddr : Nat := 0x1000
  let aigAddr  : Nat := 0x1030
  let witAddr  : Nat := aigAddr + aigBs.length
  let workAddr : Nat := 0x1400
  let descBs :=
    u64LE aigAddr ++ u64LE aigBs.length ++
    u64LE witAddr ++ u64LE witBs.length ++
    u64LE workAddr ++ u64LE workCap
  let pre := descBs ++ aigBs ++ witBs
  let slab : SlabMem := {
    base := BitVec.ofNat 64 descAddr
    depth := 12
    len := 3072
    tree := BTree.setBytesAux 12 (BTree.zero 12) 0 pre
  }
  match runCall (as := [i64]) (bs := [i64]) nvWitnessTbl 200000 "aig_check_witness"
      (BitVec.ofNat 64 descAddr, ()) slab with
  | some ((v, ()), _) => some v
  | none => none

/-! ## 4. End-to-End Runtime Tests -/

-- 4.1 1-latch toggle: valid (10) & short reject (0)
#guard runWit toggleAigBs toggleWitValidBs == some 10#64
#guard runWit toggleAigBs toggleWitRejectBs == some 0#64
-- 'x' on reset-0 latch grounds to 0 (hits at t=1); '1' contradicts reset-0 (reject)
#guard runWit toggleAigBs (strBs "1\nb0\nx\n\n\n.\n") == some 10#64
#guard runWit toggleAigBs (strBs "1\nb0\n1\n\n.\n") == some 0#64
-- Trailing valid frames after hit accepted; malformed trailing frame rejected
#guard runWit toggleAigBs (strBs "1\nb0\n0\n\n\n\n\n.\n") == some 10#64
#guard runWit toggleAigBs (strBs "1\nb0\n0\n\n\n?\n.\n") == some 0#64
-- Malformed witness headers / 0 frames / prop out of bounds / tiny scratch rejected
#guard runWit toggleAigBs (strBs "1\nj0\n0\n\n\n.\n") == some 0#64
#guard runWit toggleAigBs (strBs "1\nb0 b0\n0\n\n\n.\n") == some 0#64
#guard runWit toggleAigBs (strBs "0\nb0\n0\n\n\n.\n") == some 0#64
#guard runWit toggleAigBs (strBs "c hi\n1\nb0\n0\n\n\n.\n") == some 0#64
#guard runWit toggleAigBs (strBs "1\nb1\n0\n\n\n.\n") == some 0#64
#guard runWit toggleAigBs (strBs "1\nb0\n0\n.\n") == some 0#64
#guard runWit toggleAigBs toggleWitValidBs 64 == some 0#64

-- 4.2 Reset-1 latch (`3 1`): 'x' grounds to 1 (hits immediately at t=0); '0' rejected
private def rst1AigBs : List UInt8 := strBs "aig 1 0 1 0 0 1\n3 1\n2\n"
#guard runWit rst1AigBs (strBs "1\nb0\nx\n\n.\n") == some 10#64
#guard runWit rst1AigBs (strBs "1\nb0\n1\n\n.\n") == some 10#64
#guard runWit rst1AigBs (strBs "1\nb0\n0\n\n.\n") == some 0#64

-- 4.3 Uninitialized latch (`3 2`, reset = self): '0', '1', 'x' all valid ('x' -> 0)
private def undefAigBs : List UInt8 := strBs "aig 1 0 1 0 0 1\n3 2\n2\n"
#guard runWit undefAigBs (strBs "1\nb0\n1\n\n.\n") == some 10#64
#guard runWit undefAigBs (strBs "1\nb0\nx\n\n\n.\n") == some 10#64
#guard runWit undefAigBs (strBs "1\nb0\nx\n\n.\n") == some 0#64

-- 4.4 Constraint C = 1 & AND gate: M=3 I=2 L=0 O=0 A=1 B=1 C=1, and(2,4)=6, bad=6, cons=2
private def consAigBs : List UInt8 :=
  strBs "aig 3 2 0 0 1 1 1\n6\n2\n" ++ [2, 2]
#guard runWit consAigBs (strBs "1\nb0\n\n11\n.\n") == some 10#64
#guard runWit consAigBs (strBs "1\nb0\n\n1x\n11\n.\n") == some 10#64
-- Frame 0 has PI0 = 0 violating cons=2 -> rejected even though frame 1 has 11
#guard runWit consAigBs (strBs "1\nb0\n\n01\n11\n.\n") == some 0#64
-- 'x' on PI0 grounds to 0 -> violates cons=2 -> rejected
#guard runWit consAigBs (strBs "1\nb0\n\nx1\n11\n.\n") == some 0#64

-- 4.5 HWMCC'10 legacy B = 0 mode (uses O = 1 output literal as bad)
private def legacyAigBs : List UInt8 := strBs "aig 1 1 0 1 0\n2\n"
#guard runWit legacyAigBs (strBs "1\nb0\n\n1\n.\n") == some 10#64
#guard runWit legacyAigBs (strBs "1\nb0\n\n0\n.\n") == some 0#64

-- 4.6 Non-zero J = 1, F = 1 skipped cleanly before ANDs
private def jfAigBs : List UInt8 :=
  strBs "aig 3 2 0 0 1 1 0 1 1\n6\n1\n6\n6\n" ++ [2, 2]
#guard runWit jfAigBs (strBs "1\nb0\n\n11\n.\n") == some 10#64

/-! ## 5. Guarded Axiom Checks (`<= std3`, `0` unwrapped output lines) -/

/-- info: 'LeanQbe.Claims.Core.AigerWitness.witnessHits_badReachable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerWitness.witnessHits_badReachable
/-- info: 'LeanQbe.Claims.Core.AigerWitness.aigWitness_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerWitness.aigWitness_moduleOk
/-- info: 'LeanQbe.Claims.Core.AigerWitness.aig_check_witness_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerWitness.aig_check_witness_sound
/-- info: 'LeanQbe.Claims.Core.AigerWitness.aig_witness_nv0_toggle_hits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerWitness.aig_witness_nv0_toggle_hits
/-- info: 'LeanQbe.Claims.Core.AigerWitness.aig_witness_nv_valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerWitness.aig_witness_nv_valid
/-- info: 'LeanQbe.Claims.Core.AigerWitness.aig_witness_nv_reject' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerWitness.aig_witness_nv_reject

end LeanQbeTest.T.AigerWitnessTest
