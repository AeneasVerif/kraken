/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainFlat
import LeanQbe.T.MainInline
import LeanQbe.T.MainHints
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Src.InlPolicy
import LeanQbeTest.T.IRFuzzDiffTest
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.MainInline
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.Examples.Kissat.Src.InlPolicy
meta import LeanQbeTest.T.IRFuzzDiffTest

/-!
# Kissat V2 (`Src.Full` + `Src.InlPolicy`) `MainFlat` Opt & AArch64 Activation `#guard`s

Verifies `MainFlat` opt-pass firing (`armLegalTarget.foldAddrDisp := true` in `addrRangeOpt` +
`licm` + `loopRotate` + `condThread` + `zeroPeel`) and clean `compileFlatFn armTarget.toIsa`
compilation across live V2 Kissat functions (`Src.Full.kissatModule` + `Src.InlPolicy`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatV2OptGuardArm64

open LeanQbe.T
open LeanQbe.T.Arm64
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Src.InlPolicy
open LeanQbeTest.T.IRFuzz.DiffTest

meta def toFlatFn (f : Fn) : TFlatFn :=
  ⟨f.name, f.as, f.rs, reifyFunc f.body⟩

meta def compileArm64HotFn (f : Fn) : Except String String := do
  let ff := toFlatFn f
  let h := Fn.computeHints armTarget.toIsa armLegalTarget f
  let dirs ← compileFlatFn armTarget.toIsa armLegalTarget h ff
  pure (toAsmAligned dirs)

meta def v2ArmHotNames : List Sym :=
  [ "f64u_add", "f64s_add"
  , "kissat_zero_tables_part1", "kissat_zero_tables_part2"
  , "kissat_rephase", "kissat_sweep", "kissat_sparse_sweep_clause"
  , "kissat_propagate_ignore_hot", "kissat_analyze_reason"
  , "kissat_forward_scan_literal", "kissat_solve_bytes"
  ]

#guard
  let fns := v2ArmHotNames.filterMap fun nm => kissatModule.fns.find? (·.name == nm)
  fns.length == v2ArmHotNames.length &&
  fns.all fun f =>
    let ef := earlyOptFlat (toFlatFn f)
    let mf := midStageFlat armLegalTarget ef
    ef.wfCheck && mf.wfCheck &&
    match compileArm64HotFn f with
    | .ok asm => !asm.isEmpty
    | .error _ => false

#guard
  let inlMod := kissatModule.optInlinePolicy kissatInlPolicy
  let hotTargets := ["kissat_propagate_ignore_hot", "kissat_analyze_reason",
    "kissat_sweep", "kissat_zero_tables_part1", "f64u_add"]
  let inlFns := hotTargets.filterMap fun nm => inlMod.fns.find? (·.name == nm)
  inlFns.length == hotTargets.length &&
  inlFns.all fun f =>
    match compileArm64HotFn f with
    | .ok asm => !asm.isEmpty
    | .error _ => false

-- Verify Arm64 foldAddrDisp=true addrRangeOpt activates on V2 Kissat loops
#guard
  ["kissat_propagate_ignore_hot", "kissat_analyze_reason",
   "kissat_sparse_sweep_clause", "kissat_forward_scan_literal"].all fun nm =>
    match kissatModule.fns.find? (·.name == nm) with
    | some f =>
      let ef := earlyOptFlat (toFlatFn f)
      let as' := armLegalTarget.legalSig ef.as
      let t0 := legalFlat armLegalTarget (as := ef.as) ef.body
      let t1 := OptFlatValue.copyFlat as' (OptFlatMem.divConstFlat as'
        (OptFlatValue.canonFlat as' (OptFlatValue.foldFlat as' t0)))
      let t2 := OptFlatValue.foldFlat as' (OptFlatMem.assumeBitsFlat as'
        (OptFlatValue.gvnFlat as' (OptFlatMem.memLoadFlat as' t1)))
      let preAr := OptFlatValue.foldFlat as' (assumeElimFlat (OptFlatCfg.deadLoadElimFlat as'
        (simplifyGroupFastFlat as' (OptFlatCfg.ifOptFlat true as' t2))))
      let postAr := addrRangeOptFlatWith armLegalTarget.foldAddrDisp as' preAr
      let postNoDisp := addrRangeOptFlatWith false as' preAr
      !(tflatEq preAr postAr) && !(tflatEq postAr postNoDisp)
    | none => false

end LeanQbeTest.T.KissatV2OptGuardArm64
