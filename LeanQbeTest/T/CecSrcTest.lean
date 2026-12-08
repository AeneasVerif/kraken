/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.FlatInterp
import LeanQbe.T.Examples.Bitblast.Src.Aig
import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Cec.Ref.Miter
import LeanQbe.T.Examples.Cec.Ref.Wire
import LeanQbe.T.Examples.Cec.Src.Header
import LeanQbe.T.Examples.Cec.Src.Module
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Examples.Bitblast.Src.Aig
meta import LeanQbe.T.Examples.Bitblast.Src.Tseitin
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.Examples.Cec.Ref.Wire
meta import LeanQbe.T.Examples.Cec.Src.Header
meta import LeanQbe.T.Examples.Cec.Src.Module

/-!
# CEC v2 C0 Runtime & Module Assembly Verification Tests (`LeanQbeTest.T.CecSrcTest`)

Verifies:
1. Linked module composition (`Kissat.Src.Full ++ Bitblast.Src.{Aig,Tseitin} ++ cecCoreFns`)
   has `checkAcyclic = true`, `externs = []`, `exits = []`, `<= 6` args, and `Fn.Wf`.
2. End-to-end execution of `cec_check_bytes` via `interpModule` across:
   - `S0` structural hashing equivalences (`x & x == x`, `x & !x == 0`, commutativity)
   - `S1` SAT-sweeping + `OUTPUT_SAT` (`x & (x | y) == x`) via both Kitten (`>= 512 KiB`)
     and Kissat fallback (`< 512 KiB`) plus empty-hints fallback
   - `CEC_OP_CEX_PI` deterministic CEX checking (`ret = 10`) and wrong-CEX rejection (`ret = 0`)
   - Protocol & alignment negative tests (`ret = 0`: wrong version, `ART_CUT`, trailing bytes,
     duplicate `OUTPUT_SAT`, unaligned `work_ptr`, insufficient `work_cap`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecSrcTest

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src
open LeanQbe.T.Examples.Cec.Src.Module

/-! ## 1. Closed Linked Module Checks (`Kissat + Bitblast + CecCore`) -/

private def linkedCecModule : Module where
  fns := kissatModule.fns ++ Aig.fns ++ Tseitin.fns ++ cecCoreFns
  externs := []
  exits := []

#guard linkedCecModule.checkAcyclic == true
#guard linkedCecModule.exits.isEmpty
#guard (linkedCecModule.fns.map Fn.name).eraseDups.length == linkedCecModule.fns.length
#guard cecCoreModule.checkAcyclic == true
#guard cecCoreModule.fns.all (fun f => f.as.length <= 6)

private theorem cecCoreWfCheck : ∀ f ∈ cecCoreModule.fns, Fn.Wf f :=
  cecCoreFns_wf

/-! ## 2. `CEC2` / `CEH2` Wire Builders & Interpreter Harness -/

private def u32BytesLE (w : Nat) : List UInt8 :=
  [ UInt8.ofNat (w % 256)
  , UInt8.ofNat ((w / 256) % 256)
  , UInt8.ofNat ((w / 65536) % 256)
  , UInt8.ofNat ((w / 16777216) % 256) ]

private def encWords (ws : List Nat) : List UInt8 :=
  ws.flatMap u32BytesLE

private def mkCec2Prob (nPi : Nat) (gates : List (Nat × Nat))
    (outs : List (Nat × Nat)) : List UInt8 :=
  encWords ([0x32434543, 2, nPi, gates.length, outs.length] ++
    gates.flatMap (fun g => [g.1, g.2]) ++
    outs.flatMap (fun p => [p.1, p.2]))

private def mkHintOp (tag : Nat) (payload : List Nat) : List UInt8 :=
  encWords ([tag, 4 * payload.length] ++ payload)

private def mkCeh2Hints (ops : List (Nat × List Nat)) : List UInt8 :=
  encWords [0x32484543, ops.length] ++ ops.flatMap (fun op => mkHintOp op.1 op.2)

private def runCecBytes (probBs hintsBs : List UInt8) (workCap : Nat := 16384)
    (workPtr : BitVec 64 := 0x10000#64) (fuel : Nat := 2000000) : Option (BitVec 64) :=
  let probPtr : BitVec 64 := 0x1000#64
  let hintsPtr : BitVec 64 := 0x8000#64
  let gap1 := hintsPtr.toNat - (probPtr.toNat + probBs.length)
  let gap2 := workPtr.toNat - (hintsPtr.toNat + hintsBs.length)
  let img := probBs ++ List.replicate gap1 0 ++ hintsBs ++
    List.replicate gap2 0 ++ List.replicate workCap 0
  let m0 : Mem 64 := img.At probPtr
  let hPtrArg : BitVec 64 := if hintsBs.isEmpty then 0#64 else hintsPtr
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    ( probPtr, BitVec.ofNat 64 probBs.length
    , hPtrArg, BitVec.ofNat 64 hintsBs.length
    , workPtr, BitVec.ofNat 64 workCap, () )
  match interpModule linkedCecModule fuel "cec_check_bytes"
      [i64, i64, i64, i64, i64, i64] [i64] args m0 with
  | .ok (r, ()) _ => some r
  | _ => none

/-! ## 3. Test Fixtures (`S0` Strash, `S1` Absorption, Non-Equiv + CEX, Negatives) -/

-- S0: x & x == x (nPi = 1; gate 2 = x & x; out: (lit(gate 2)=4, x=2))
private def s0IdemProb : List UInt8 :=
  mkCec2Prob 1 [(2, 2)] [(4, 2)]

-- S0: x & !x == 0 (nPi = 1; gate 2 = x & !x; out: (4, 0))
private def s0ConstZeroProb : List UInt8 :=
  mkCec2Prob 1 [(2, 3)] [(4, 0)]

-- S0: (x & y) == (y & x) (nPi = 2; gate 3 = x&y, gate 4 = y&x; out: (6, 8))
private def s0CommProb : List UInt8 :=
  mkCec2Prob 2 [(2, 4), (4, 2)] [(6, 8)]

-- S1 absorption: x & (x | y) == x
-- PIs: x=node 1 (lits 2,3), y=node 2 (lits 4,5)
-- orig gates: g3 = !x & !y (3, 5) => x|y is lit 7; g4 = x & (x|y) (2, 7) => lit 8
-- out: (8, 2)
private def s1AbsorbProb : List UInt8 :=
  mkCec2Prob 2 [(3, 5), (2, 7)] [(8, 2)]

-- Hints for s1Absorb: STRASH(5), EQUIV_SAT(target=4, ref=2, flags=0, cone=[3, 4]),
-- OUTPUT_SAT(cone=[])
private def s1AbsorbHints : List UInt8 :=
  mkCeh2Hints
    [ (1, [5])
    , (2, [4, 2, 0, 2, 3, 4])
    , (4, [0]) ]

-- Hints with flags=1 ref_lit (orig lit 2 -> subst[1] = 2)
private def s1AbsorbFlag1Hints : List UInt8 :=
  mkCeh2Hints
    [ (1, [5])
    , (2, [4, 2, 1, 2, 3, 4])
    , (4, [0]) ]

-- Non-equiv: x ^ y vs x (2 PIs: x=2/3, y=4/5)
-- g3 = x & y (2,4), g4 = !x & !y (3,5), g5 = !g3 & !g4 (7,9) -> x^y = lit 10
-- out: (10, 2)
private def s1NonEquivProb : List UInt8 :=
  mkCec2Prob 2 [(2, 4), (3, 5), (7, 9)] [(10, 2)]

-- CEX PI: x=0, y=1 => bits = 0b10 = 2 => eval(x^y) = 1 != eval(x) = 0
private def s1NonEquivCexHints : List UInt8 :=
  mkCeh2Hints [(5, [1, 2])]

-- Bad CEX PI: x=0, y=0 => bits = 0 => eval(x^y) = 0 == eval(x) = 0
private def s1NonEquivBadCexHints : List UInt8 :=
  mkCeh2Hints [(5, [1, 0])]

/-! ## 4. Runtime `#guard` Verification (Tier 0, Tier 1 Kitten, Tier 2 Kissat, CEX) -/

-- S0 structural hashing + empty hints & CEH2
#guard runCecBytes s0IdemProb [] == some 20#64
#guard runCecBytes s0ConstZeroProb [] == some 20#64
#guard runCecBytes s0CommProb [] == some 20#64
#guard runCecBytes s0IdemProb (mkCeh2Hints [(1, [3]), (4, [0])]) == some 20#64

-- S1 absorption: Tier 2 Kissat fallback (small 16 KiB workspace < 512 KiB)
#guard runCecBytes s1AbsorbProb s1AbsorbHints 16384 == some 20#64
#guard runCecBytes s1AbsorbProb s1AbsorbFlag1Hints 16384 == some 20#64
#guard runCecBytes s1AbsorbProb [] 16384 == some 20#64

-- S1 absorption: Tier 1 Kitten fast path (576 KiB workspace >= 512 KiB)
#guard match interpModule linkedCecModule 4000000 "cec_init_ctx"
    [i64, i64, i64, i64, i64, i64] [i64]
    (0x10000#64, 589824#64, 0x1000#64, BitVec.ofNat 64 s1AbsorbProb.length,
     0x8000#64, BitVec.ofNat 64 s1AbsorbHints.length, ())
    ((s1AbsorbProb ++ List.replicate (0x8000 - 0x1000 - s1AbsorbProb.length) 0 ++
      s1AbsorbHints ++ List.replicate (0x10000 - 0x8000 - s1AbsorbHints.length) 0 ++
      List.replicate 589824 0).At 0x1000#64) with
  | .ok (0x10000#64, ()) m' =>
    loadVal m' i32 (0x10000#64 + 224#64) == some (1#32 : Val i32)
  | _ => false
#guard runCecBytes s1AbsorbProb s1AbsorbHints 589824 0x10000#64 8000000 == some 20#64
#guard runCecBytes s1AbsorbProb [] 589824 0x10000#64 8000000 == some 20#64

-- Non-equiv & CEX_PI verification
#guard runCecBytes s1NonEquivProb [] 16384 == some 0#64
#guard runCecBytes s1NonEquivProb s1NonEquivCexHints 16384 == some 10#64
#guard runCecBytes s1NonEquivProb s1NonEquivBadCexHints 16384 == some 0#64

-- Negative protocol & guard checks
#guard runCecBytes (encWords [0x32434543, 1, 1, 0, 1, 2, 2]) [] == some 0#64
#guard runCecBytes (s0IdemProb.take (s0IdemProb.length - 1)) [] == some 0#64
#guard runCecBytes s0IdemProb [] 16384 0x10001#64 == some 0#64
#guard runCecBytes s0IdemProb [] 256 == some 0#64
#guard runCecBytes s1AbsorbProb (mkCeh2Hints [(1, [5]), (3, [4, 2, 0])]) == some 0#64
#guard runCecBytes s0IdemProb
  (mkCeh2Hints [(1, [3]), (4, [0])] ++ [0]) == some 0#64
#guard runCecBytes s0IdemProb
  (mkCeh2Hints [(1, [3]), (4, [0]), (4, [0])]) == some 0#64

/-! ## 5. Kernel Axiom Audit (`<= std3`) -/

#assert_std3 cecCoreModule_checkAcyclic
#assert_std3 cecCoreModule_namesNodup
#assert_std3 cecCoreFns_wf
#assert_std3 cecCoreModule_wf

end LeanQbeTest.T.CecSrcTest
