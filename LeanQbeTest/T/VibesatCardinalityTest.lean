/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FlatInterp
import LeanQbe.T.Examples.Vibesat.Src.Cardinality
import LeanQbe.T.Examples.Vibesat.Src.Full
import LeanQbe.T.Examples.Vibesat.Spec.Cardinality
import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.Pigeonhole
import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.vibesat_card_uf_find
import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.vibesat_card_refute
import LeanQbe.T.Examples.Vibesat.Proofs.Cardinality
import LeanQbe.T.Examples.Vibesat.Proofs.Full
import Kraken.Mem
import LeanQbe.T.Native.Std3Guard

meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Examples.Vibesat.Src.Cardinality
meta import LeanQbe.T.Examples.Vibesat.Src.Full
meta import LeanQbe.T.Examples.Vibesat.Proofs.Full

/-!
# Verified `P4 VIBESAT-CARD` Cardinality Refuter Test & Axiom Audit (`VibesatCardinalityTest`)

Validates the verified AMO-clique / pigeonhole cardinality refuter (`vibesat_card_uf_find`,
`vibesat_card_refute`) wired into `Vibesat.Src.Search.vibesat_preprocess_m6` and
`Vibesat.Src.Full.vibesatHostModule` (`0` `public import`s, `0` ISA imports, `<= std3`, `0` unsafe):
1. Lowered C0 signature, presence, and `vibesatHostModule` acyclicity / function-count checks.
2. Direct `FlatInterp` invocation of `vibesat_card_refute` (post-`kissat_init_workspace` +
   `kissat_parse_dimacs_body` [+ `kissat_search_propagate`]) confirming exact `20#64` refutation
   on PHP(4,3) and level-0-reduced PHP(3,2), and exact `1#64` pass-through on PHP(2,2) (tight
   `pigeons == holes` boundary), binary-only PHP(3,2), and non-PHP CNFs.
3. End-to-end `FlatInterp` execution of `vibesat_solve_bytes` confirming `20#64` UNSAT on PHP(3,2),
   level-0-reduced PHP(3,2), and PHP(4,3), `10#64` SAT on PHP(2,2) and non-PHP SAT, and `20#64`
   UNSAT on non-PHP UNSAT.
4. `#print axioms` audit (`<= std3`, `0` sorry) for `amo_pigeonhole_unsat`,
   `vibesat_card_uf_find_wp`, `vibesat_card_refute_wp`, `Vibesat.Proofs.Cardinality.cert`,
   `vibesatHostModule_ok`, `vibesat_solve_bytes_unsat`, and `vibesat_unsat_nv`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.VibesatCardinalityTest

open LeanQbe.T
open LeanQbe.T.Examples.Vibesat.Src.Cardinality
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Proofs.Cardinality
open LeanQbe.T.Examples.Vibesat.Proofs.Full
open Kraken

/-! ## 1. Lowered C0 Signatures & `vibesatHostModule` Well-Formedness Checks -/

#guard vibesat_card_uf_find.name == "vibesat_card_uf_find"
#guard vibesat_card_uf_find.as == [i64, i32]
#guard vibesat_card_uf_find.rs == [i32]
#guard vibesat_card_refute.name == "vibesat_card_refute"
#guard vibesat_card_refute.as == [i64]
#guard vibesat_card_refute.rs == [i64]
#guard vibesatHostFns.length == 474
#guard vibesatHostModule.checkAcyclic == true
#guard vibesatHostModule.fns.any (·.name == "vibesat_card_uf_find")
#guard vibesatHostModule.fns.any (·.name == "vibesat_card_refute")

/-! ## 2. Executable `FlatInterp` PHP & Non-PHP Harness -/

private def testCnfPtr : BitVec 64 := 0x1000#64
private def testWorkLen : Nat := 16384

/-- PHP(3,2): 3 pigeons, 2 holes (`6` vars, `9` clauses; binary pigeon clauses live in watches). -/
private def php32Cnf : String :=
  "p cnf 6 9\n" ++
  "1 2 0\n3 4 0\n5 6 0\n" ++
  "-1 -3 0\n-1 -5 0\n-3 -5 0\n" ++
  "-2 -4 0\n-2 -6 0\n-4 -6 0\n"

/-- PHP(3,2) with level-0 falsified literal `7` (`-7 0` unit + ternary arena pigeon clauses):
exercises level-0 false-literal skipping in `vibesat_card_refute` Pass 4 (`3 > 2`). -/
private def php32UnitCnf : String :=
  "p cnf 7 10\n" ++
  "1 2 7 0\n3 4 7 0\n5 6 7 0\n" ++
  "-1 -3 0\n-1 -5 0\n-3 -5 0\n" ++
  "-2 -4 0\n-2 -6 0\n-4 -6 0\n" ++
  "-7 0\n"

/-- PHP(4,3): 4 pigeons, 3 holes (`12` vars, `22` clauses; ternary arena pigeons, `4 > 3`). -/
private def php43Cnf : String :=
  "p cnf 12 22\n" ++
  "1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n" ++
  "-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n" ++
  "-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n" ++
  "-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

/-- PHP(2,2): 2 pigeons, 2 holes (`4` vars, `4` clauses) — tight `pigeons == holes`, SAT. -/
private def php22Cnf : String :=
  "p cnf 4 4\n" ++
  "1 2 0\n3 4 0\n" ++
  "-1 -3 0\n-2 -4 0\n"

/-- Non-PHP SAT formula (`3` vars, `2` clauses). -/
private def nonPhpSatCnf : String :=
  "p cnf 3 2\n1 -2 0\n2 3 0\n"

/-- Non-PHP UNSAT formula (`2` vars, `4` clauses). -/
private def nonPhpUnsatCnf : String :=
  "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n"

/-- Run `kissat_init_workspace` → `kissat_parse_dimacs_body` → optional `kissat_search_propagate`
→ `vibesat_card_refute` directly in `FlatInterp` on `vibesatHostModule`. -/
private def runCardRefuteDirect (cnf : String) (doProp : Bool := false) : Option (BitVec 64) :=
  let cnfBytes := cnf.toUTF8.toList
  let workOff := ((cnfBytes.length + 63) / 64) * 64
  let padLen := workOff - cnfBytes.length
  let m0 : Mem 64 := (cnfBytes ++ List.replicate (padLen + testWorkLen) 0).At testCnfPtr
  let cnfEnd := testCnfPtr + BitVec.ofNat 64 cnfBytes.length
  let workPtr := testCnfPtr + BitVec.ofNat 64 workOff
  match interpModule vibesatHostModule 300000 "kissat_init_workspace"
      [i64, i64, i64, i64, i64] [i64]
      (testCnfPtr, cnfEnd, workPtr, BitVec.ofNat 64 testWorkLen, 100#64, ()) m0 with
  | .ok (hdrAddr, ()) m1 =>
    if hdrAddr == 0#64 then none
    else
      match interpModule vibesatHostModule 300000 "kissat_parse_dimacs_body"
          [i64, i64] [i64] (hdrAddr, cnfEnd, ()) m1 with
      | .ok (pb, ()) m2 =>
        if pb != 1#64 then none
        else
          let m3Opt :=
            if doProp then
              match interpModule vibesatHostModule 300000 "kissat_search_propagate"
                  [i64] [i64] (hdrAddr, ()) m2 with
              | .ok (pr, ()) m3 => if pr == 0#64 then some m3 else none
              | _ => none
            else some m2
          match m3Opt with
          | none => none
          | some m3 =>
            match interpModule vibesatHostModule 300000 "vibesat_card_refute"
                [i64] [i64] (hdrAddr, ()) m3 with
            | .ok (r, ()) _ => some r
            | _ => none
      | _ => none
  | _ => none

/-- Run end-to-end `vibesat_solve_bytes` in `FlatInterp` on `vibesatHostModule`. -/
private def runVibesatSolveBytes (cnf : String) (fuel : BitVec 64 := 1000#64) :
    Option (BitVec 64) :=
  let cnfBytes := cnf.toUTF8.toList
  let workOff := ((cnfBytes.length + 63) / 64) * 64
  let padLen := workOff - cnfBytes.length
  let m : Mem 64 := (cnfBytes ++ List.replicate (padLen + testWorkLen) 0).At testCnfPtr
  let workPtr := testCnfPtr + BitVec.ofNat 64 workOff
  let args : Tup Val [i64, i64, i64, i64, i64] :=
    (testCnfPtr, BitVec.ofNat 64 cnfBytes.length,
     workPtr, BitVec.ofNat 64 testWorkLen, fuel, ())
  match interpModule vibesatHostModule 2000000 "vibesat_solve_bytes"
      [i64, i64, i64, i64, i64] [i64] args m with
  | .ok (r, ()) _ => some r
  | _ => none

-- Direct `vibesat_card_refute` refutation on PHP(4,3) and level-0-reduced PHP(3,2)
#guard runCardRefuteDirect php43Cnf == some 20#64
#guard runCardRefuteDirect php32UnitCnf true == some 20#64

-- Direct `vibesat_card_refute` pass-through (`1#64`) on binary PHP(3,2), PHP(2,2), & non-PHP
#guard runCardRefuteDirect php32Cnf == some 1#64
#guard runCardRefuteDirect php22Cnf == some 1#64
#guard runCardRefuteDirect nonPhpSatCnf == some 1#64
#guard runCardRefuteDirect nonPhpUnsatCnf == some 1#64

-- End-to-end `vibesat_solve_bytes` refutes PHP(3,2), level-0 PHP(3,2), and PHP(4,3)
#guard runVibesatSolveBytes php32Cnf == some 20#64
#guard runVibesatSolveBytes php32UnitCnf == some 20#64
#guard runVibesatSolveBytes php43Cnf == some 20#64

-- End-to-end `vibesat_solve_bytes` passes through PHP(2,2) and non-PHP CNFs cleanly
#guard runVibesatSolveBytes php22Cnf == some 10#64
#guard runVibesatSolveBytes nonPhpSatCnf == some 10#64
#guard runVibesatSolveBytes nonPhpUnsatCnf == some 20#64

/-! ## 3. Single-Line Axiom Audit (`<= std3`, `0` sorry) -/

#assert_std3 LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.amo_pigeonhole_unsat
#assert_std3 LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.vibesat_card_uf_find_wp
#assert_std3 LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.vibesat_card_refute_wp
#assert_std3 LeanQbe.T.Examples.Vibesat.Proofs.Cardinality.cert
#assert_std3 LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesatHostModule_ok
#assert_std3 LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesat_solve_bytes_unsat
#assert_std3 LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesat_unsat_nv

end LeanQbeTest.T.VibesatCardinalityTest
