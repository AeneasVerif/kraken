/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.Examples.Cec.Seq.Aiger19
import LeanQbe.T.Examples.Cec.Seq.AigerBmc
import LeanQbe.T.Examples.Cec.Bmc.Src.Module
import LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv
import LeanQbe.Claims.Core.AigerBmc
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.NvKit.InterpPin
meta import LeanQbe.T.Examples.Cec.Seq.Aiger19
meta import LeanQbe.T.Examples.Cec.Seq.AigerBmc
meta import LeanQbe.T.Examples.Cec.Bmc.Src.Module
meta import LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv

/-!
# Verified AIGER 1.9 `k`-Step BMC Runtime & Regression Tests (`AigerBmcTest`)

Probe file for the `24`-fn `aigBmcModule` (sole extern `cec_check_bytes`):
1. Module hygiene: `24` fns, acyclic, `<= 6` args, `0` exits, `1` extern.
2. Pure `bmcProb` / `bmcEnc` unit tests: the counter at `k = 2` / `k = 3`, `prop` out of range,
   the HWMCC'10 legacy `B = 0` mode (outputs act as bad), the `C > 0` constraint guard, and a
   fresh unrolled PI for an `undef`-reset latch.
3. End-to-end `aig_bmc` runs via `NvKit.runCall` over `nvBmcTbl`: counter `k = 0..3` gives
   `20, 20, 20` and `10` with a `CEX_PI` hint. `prop` out of range, tiny `work_cap`, and malformed
   AIGER input all give `0`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AigerBmcTest

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Bmc.Src.Module
open LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv

/-! ## 1. Module Hygiene -/

#guard aigBmcModule.fns.length == 24
#guard (aigBmcModule.fns.map Fn.name).eraseDups.length == 24
#guard aigBmcModule.checkAcyclic == true
#guard aigBmcModule.fns.all (fun f => f.as.length <= 6)
#guard aigBmcModule.exits.isEmpty
#guard aigBmcModule.externs.length == 1
#guard aigBmcModule.externs.map Extern.name == ["cec_check_bytes"]

private theorem aigBmcWfCheck : ∀ f ∈ aigBmcModule.fns, Fn.Wf f :=
  aigBmcFns_wf

/-! ## 2. Pure `bmcProb` / `bmcEnc` Unit Tests -/

private def strBs (s : String) : List UInt8 := s.toUTF8.toList

/-- `(n_pi, gates, outs)` view of `bmcProb` on raw AIGER bytes. -/
private def probOf (bs : List UInt8) (i k : Nat) :
    Option (Nat × List (UInt32 × UInt32) × List (UInt32 × UInt32)) :=
  ((parseAiger19 bs).bind fun g => bmcProb g i k).map fun p =>
    (p.orig.A, p.orig.nodes.toList, p.outs)

-- Counter fixture (`bmcNvAigBs`) is literally the textual header plus the AND deltas
#guard bmcNvAigBs == strBs "aig 5 0 2 0 3 1\n3\n10\n6\n" ++ [2, 2, 3, 2, 1, 2]

-- 2.1 Counter: `n_pi = L = 2` (resets 0, no inputs), `blk = A + C + 1 = 4`
#guard (probOf bmcNvAigBs 0 2).map (fun (n, gs, os) => (n, gs.length, os.length)) ==
  some (2, 12, 3)
#guard (probOf bmcNvAigBs 0 3).map (fun (n, gs, os) => (n, gs.length, os.length)) ==
  some (2, 16, 4)
-- Frame 0 gates: `c0 ∧ c1`, `¬c1 ∧ ¬c0`, `¬8 ∧ ¬6` over constant-`0` latches, then the bad gate
#guard (probOf bmcNvAigBs 0 0) ==
  some (2, [(0, 0), (1, 1), (7, 9), (1, 6)], [(12, 0)])
#guard (probOf bmcNvAigBs 0 2).map (fun (_, _, os) => os) ==
  some [(12, 0), (20, 0), (28, 0)]
#guard ((parseAiger19 bmcNvAigBs).bind fun g => bmcEnc g 0 2).map List.length ==
  some (20 + 8 * 12 + 8 * 3)
-- 2.2 Property out of range
#guard (probOf bmcNvAigBs 1 2).isNone
-- 2.3 HWMCC'10 legacy `B = 0`: output literal `2` (the PI) is the bad literal
private def legacyAigBs : List UInt8 := strBs "aig 1 1 0 1 0\n2\n"
#guard probOf legacyAigBs 0 1 == some (2, [(1, 2), (1, 4)], [(6, 0), (8, 0)])
-- 2.4 Constraint `C = 1`: guard chain `1 ∧ cons_t`, then `guard ∧ bad_t`
private def consAigBs : List UInt8 := strBs "aig 3 2 0 0 1 1 1\n6\n2\n" ++ [2, 2]
#guard probOf consAigBs 0 0 == some (2, [(2, 4), (1, 2), (8, 6)], [(10, 0)])
#guard (probOf consAigBs 0 1).map (fun (n, gs, os) => (n, gs.length, os.length)) ==
  some (4, 6, 2)
-- 2.5 `undef`-reset latch (`3 2`, reset = self) becomes a fresh unrolled PI (lit `2`)
private def undefAigBs : List UInt8 := strBs "aig 1 0 1 0 0 1\n3 2\n2\n"
#guard probOf undefAigBs 0 0 == some (1, [(1, 2)], [(4, 0)])

/-! ## 3. End-to-End `aig_bmc` Runs via `NvKit.runCall` -/

private def u32LE (w : Nat) : List UInt8 :=
  [ UInt8.ofNat (w % 256)
  , UInt8.ofNat ((w / 256) % 256)
  , UInt8.ofNat ((w / 65536) % 256)
  , UInt8.ofNat ((w / 16777216) % 256) ]

private def u64LE (w : Nat) : List UInt8 :=
  u32LE (w % 2 ^ 32) ++ u32LE (w / 2 ^ 32)

/-- Same slab layout as `BmcNvCase`: desc @`0x1000`, AIGER @`0x1030`, hints after it,
work @`0x1100`. -/
private def runBmc (aigBs hintsBs : List UInt8) (k : Nat) (prop : Nat := 0)
    (workCap : Nat := 3840) : Option (BitVec 64) :=
  let descBs := u64LE 0x1030 ++ u64LE aigBs.length ++ u64LE 0x1100 ++ u64LE workCap ++
    u32LE prop ++ u32LE k ++ u64LE 0
  let pre := descBs ++ aigBs ++ hintsBs
  let slab : SlabMem :=
    { base := 0x1000#64, depth := 12, len := 4096,
      tree := BTree.setBytesAux 12 (BTree.zero 12) 0 pre }
  match runCall (as := [i64, i64, i64]) (bs := [i64]) nvBmcTbl 200000 "aig_bmc"
      (0x1000#64, BitVec.ofNat 64 (0x1030 + aigBs.length), BitVec.ofNat 64 hintsBs.length, ())
      slab with
  | some ((v, ()), _) => some v
  | none => none

/-- `CEH2` stream with one `CEX_PI` record carrying the single word `w`. -/
private def cexHints (w : Nat) : List UInt8 :=
  u32LE 0x32484543 ++ u32LE 1 ++ u32LE 5 ++ u32LE 8 ++ u32LE 1 ++ u32LE w

#guard cexHints 0 == bmcNvCexHintsBs
-- 3.1 Counter: safe for `k = 0, 1, 2`; bad at cycle `3`
#guard runBmc bmcNvAigBs [] 0 == some 20#64
#guard runBmc bmcNvAigBs [] 1 == some 20#64
#guard runBmc bmcNvAigBs [] 2 == some 20#64
#guard runBmc bmcNvAigBs bmcNvCexHintsBs 3 == some 10#64
-- Empty hints cannot refute the satisfiable `k = 3` miter; a CEX hint at `k = 2` is rejected
#guard runBmc bmcNvAigBs [] 3 == some 0#64
#guard runBmc bmcNvAigBs bmcNvCexHintsBs 2 == some 0#64
-- 3.2 Property out of range, tiny `work_cap`, malformed AIGER
#guard runBmc bmcNvAigBs [] 2 (prop := 1) == some 0#64
#guard runBmc bmcNvAigBs [] 2 (workCap := 256) == some 0#64
#guard runBmc (bmcNvAigBs.take 25) [] 2 == some 0#64
#guard runBmc (strBs "aig 5 0 2 0 3\n3\n10\n") [] 2 == some 0#64
-- 3.3 Legacy `B = 0`: PI drives the output; all-ones CEX at `k = 1` is a real hit (empty hints
-- on this non-constant miter would need the bitblast/Kitten SAT path, outside `nvBmcTbl`)
#guard runBmc legacyAigBs (cexHints 0xFFFFFFFF) 1 == some 10#64

/-! ## 4. Guarded Axiom Checks (`<= std3`, `0` unwrapped output lines) -/

/-- info: 'LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv.aig_bmc_nv_parse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aig_bmc_nv_parse
/-- info: 'LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv.aig_bmc_nv_prob_ok' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aig_bmc_nv_prob_ok
/-- info: 'LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv.bmcNvSafeCase_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bmcNvSafeCase_run
/-- info: 'LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv.bmcNvCexCase_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bmcNvCexCase_run
/-- info: 'LeanQbe.Claims.Core.AigerBmc.bmcProb_equiv_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.bmcProb_equiv_iff
/-- info: 'LeanQbe.Claims.Core.AigerBmc.bmcProb_nonequiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.bmcProb_nonequiv
/-- info: 'LeanQbe.Claims.Core.AigerBmc.parseCecProb_bmcEnc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.parseCecProb_bmcEnc
/-- info: 'LeanQbe.Claims.Core.AigerBmc.safeUpTo_iff_kIndBase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.safeUpTo_iff_kIndBase
/-- info: 'LeanQbe.Claims.Core.AigerBmc.aigBmcLinked_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.aigBmcLinked_moduleOk
/-- info: 'LeanQbe.Claims.Core.AigerBmc.aig_bmc_linked_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.aig_bmc_linked_sound
/-- info: 'LeanQbe.Claims.Core.AigerBmc.aig_bmc_nv_safe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.aig_bmc_nv_safe
/-- info: 'LeanQbe.Claims.Core.AigerBmc.aig_bmc_nv_cex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.aig_bmc_nv_cex

end LeanQbeTest.T.AigerBmcTest
