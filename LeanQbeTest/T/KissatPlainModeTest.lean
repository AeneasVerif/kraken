/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Examples.Kissat.Src.Config
import LeanQbe.T.Examples.Kissat.Src.PlainMode
import LeanQbe.T.Examples.Kissat.Spec.PlainMode
import LeanQbe.T.Examples.Kissat.Proofs.PlainMode.Basic
import LeanQbe.T.FlatInterp
import LeanQbe.T.PrintCpp
import LeanQbe.T.Legal
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Kissat.Src.Header
meta import LeanQbe.T.Examples.Kissat.Src.Config
meta import LeanQbe.T.Examples.Kissat.Src.PlainMode
meta import LeanQbe.T.Examples.Kissat.Spec.Config.Base
meta import LeanQbe.T.Examples.Kissat.Spec.PlainMode.Base
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.Legal

/-!
# End-to-End Verification, `FlatInterp` Execution & Axiom Audit for Fidelity `Kissat` `--plain`
(`LeanQbeTest/T/KissatPlainModeTest.lean`)

1. Exact 13-option `set_plain_options` preset & bitmask checks (`PlainOptions13Ok cfgPlain`).
2. `kissatCfgModule` (`462` functions) acyclicity, `PrintCpp`, and 4-ISA legalization `#guard`s.
3. `FlatInterp` execution of `kissat_solve_bytes_plain` and `kissat_solve_bytes_cfg` (`cfgIdPlain`,
   `cfgIdDefault`, and invalid `cfg_id`) across SAT and UNSAT DIMACS instances, including post-solve
   inspection confirming `kissat_config_get == cfgPlain` in `M6HdrExt.watermarks[4]`.
4. `#assert_std3` axiom checks (`<= std3`, `0` `sorry`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.KissatPlainModeTest

open LeanQbe.T
open LeanQbe.T.PrintCpp
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.PlainMode
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.PlainMode
open LeanQbe.T.Examples.Kissat.Proofs.PlainMode

/-! ## 1. Module Shape, 13-Option Preset & 4-ISA Legalization `#guard`s -/

#guard PlainMode.fns.length == 27
#guard kissatCfgModule.fns.length == 462
#guard (kissatCfgModule.fns.map Fn.name).eraseDups.length == 462
#guard kissatCfgModule.checkAcyclic == true
#guard kissatCfgModule.externs.isEmpty && kissatCfgModule.exits.isEmpty
#guard cfgOfId? cfgIdPlain == some cfgPlain
#guard plainDisabledFlags.length == 12
#guard plainDisabledFlags.all (fun f => !cfgHasFlag cfgPlain f)
#guard cfgStableVal cfgPlain == cfgStablePlainVal
#guard plainRetainedCoreFlags.all (fun f => cfgHasFlag cfgPlain f)
#guard (ppTModule kissatCfgModule).isOk
#guard (ppModule (PlainMode.fns.map (Fn.legal .aarch64))).isOk
#guard (ppModule (PlainMode.fns.map (Fn.legal .scalar64))).isOk
#guard (ppModule (PlainMode.fns.map (Fn.legal .x64AVX2))).isOk
#guard (ppModule (PlainMode.fns.map (Fn.legal .x64AVX512))).isOk
#guard PlainMode.fns.all fun fn => (Fn.legal .aarch64 fn).body.isLegal .aarch64
#guard PlainMode.fns.all fun fn => (Fn.legal .scalar64 fn).body.isLegal .scalar64
#guard PlainMode.fns.all fun fn => (Fn.legal .x64AVX2 fn).body.isLegal .x64AVX2
#guard PlainMode.fns.all fun fn => (Fn.legal .x64AVX512 fn).body.isLegal .x64AVX512

/-! ## 2. `FlatInterp` End-to-End `--plain` & `cfgIdPlain` Execution `#guard`s -/

private def cnfPtr : BitVec 64 := 0x1000#64
private def workPtr : BitVec 64 := 0x4000#64
private def hdrPtr : BitVec 64 := workPtr + BitVec.ofNat 64 fullM6ExtBytes
private def workCap : Nat := 16384

private def mkSolverMem (dimacs : String) : List UInt8 × Mem 64 :=
  let bs := dimacs.toUTF8.data.toList
  let mCnf := bs.At cnfPtr
  let mWork := (List.replicate workCap (0 : UInt8)).At workPtr
  (bs, Std.ExtHashMap.union mCnf mWork)

private def runPlain5 (dimacs : String) : Option (BitVec 64 × BitVec 64) :=
  let (bs, m0) := mkSolverMem dimacs
  match interpModule kissatCfgModule 200000 "kissat_solve_bytes_plain"
      [i64, i64, i64, i64, i64] [i64]
      (cnfPtr, BitVec.ofNat 64 bs.length, workPtr, BitVec.ofNat 64 workCap, 512#64, ()) m0 with
  | .ok (rc, ()) m1 =>
    match interpModule kissatCfgModule 20000 "kissat_config_get" [i64] [i64] (hdrPtr, ()) m1 with
    | .ok (cfgW, ()) _ => some (rc, cfgW)
    | _ => none
  | _ => none

private def runCfg6 (dimacs : String) (cfgId : BitVec 64) : Option (BitVec 64) :=
  let (bs, m0) := mkSolverMem dimacs
  match interpModule kissatCfgModule 200000 "kissat_solve_bytes_cfg"
      [i64, i64, i64, i64, i64, i64] [i64]
      (cnfPtr, BitVec.ofNat 64 bs.length, workPtr, BitVec.ofNat 64 workCap, 512#64, cfgId, ())
      m0 with
  | .ok (rc, ()) _ => some rc
  | _ => none

-- 1. `kissat_solve_bytes_plain` solves SAT (`10#64`) and leaves `cfgPlain` installed in `wm4`!
#guard runPlain5 "p cnf 2 2\n1 2 0\n-1 2 0\n" == some (10#64, cfgPlain)

-- 2. `kissat_solve_bytes_plain` refutes UNSAT (`20#64`) on genuine 2-var contradiction!
#guard (runPlain5 "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n").map Prod.fst == some 20#64

-- 3. `kissat_solve_bytes_cfg` honors `cfgIdPlain`, `cfgIdDefault`, and rejects invalid `99#64`!
#guard runCfg6 "p cnf 2 2\n1 2 0\n-1 2 0\n" cfgIdPlain == some 10#64
#guard runCfg6 "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n" cfgIdPlain == some 20#64
#guard runCfg6 "p cnf 2 2\n1 2 0\n-1 2 0\n" cfgIdDefault == some 10#64
#guard runCfg6 "p cnf 1 2\n1 0\n-1 0\n" cfgIdDefault == some 20#64
#guard runCfg6 "p cnf 1 1\n1 0\n" 99#64 == some 0#64

/-! ## 3. Headline Theorems & `#assert_std3` Axiom Verification -/

theorem kpm_cfg_wf : ∀ f ∈ kissatCfgModule.fns, f.Wf := kissatCfgModule_wf

theorem kpm_cfg_acyclic : kissatCfgModule.checkAcyclicTrie = true := by t_kernel_rfl

theorem kpm_plain_13_opts : PlainOptions13Ok cfgPlain := plainOptions13Ok_cfgPlain

theorem kpm_cfg_of_id_plain : cfgOfId? cfgIdPlain = some cfgPlain := cfgOfId_plain

end LeanQbeTest.T.KissatPlainModeTest

#assert_std3 LeanQbeTest.T.KissatPlainModeTest.kpm_cfg_wf
#assert_std3 LeanQbeTest.T.KissatPlainModeTest.kpm_cfg_acyclic
#assert_std3 LeanQbeTest.T.KissatPlainModeTest.kpm_plain_13_opts
#assert_std3 LeanQbeTest.T.KissatPlainModeTest.kpm_cfg_of_id_plain
