/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.GrindCheckers.CC.Program
public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProgram
public import LeanQbe.T.Examples.GrindCheckers.Linarith.OrderProgram
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Program
public import LeanQbe.T.Examples.GrindCheckers.AC.Program
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Program
public import LeanQbe.T.Examples.GrindCheckers.CommRing.MonProg
public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64Prog
public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntProg

/-!
# Shared Sub-Checker Function Table (`Cpc.CheckCore.Src.SubFns`)

Pure `Src`-layer function table (`0` proof imports, `0` spec imports) assembling all `210`
deduplicated verified C0 functions across the 10 verified sub-checker engines (`LcnfC0BigNum` 10,
`LratBytes` 8, `CC` 14, `LfkCore` 10, `Order` 4, `BvPoly` 16, `AC` 15, `Cutsat` 26,
`CommRing` 44, and `Bitblast` `bbCoreFns` 63) in strict topological order.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Src

open LeanQbe.T
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.CC
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Examples.GrindCheckers.AC
open LeanQbe.T.Examples.GrindCheckers.Cutsat
open LeanQbe.T.Examples.GrindCheckers.CommRing

@[expose] public section

/-- Complete deduplicated topological function list across all 10 verified sub-checker engines
(`210` unique verified C0 functions, `0` externs, `0` exits, strictly acyclic):
`liaBnPrims` (`10`) + `lratBytesFns` (`8`) + `cc_fns` (`14`) + `lfkCore_fns` (`10`) +
`ordC0_fns` (`4`) + `bvpoly_fns` (`16`) + `ac_fns` (`15`) + `liaFast_fns` (`11`) +
`liaBn_fns` (`15`) + `crpMon_fns` (`5`) + `crpBv64Core_fns` (`17`) + `crpIntCore_fns` (`22`) +
`bbCoreFns` (`63`). -/
def sharedSubCheckerFns : List Fn :=
  liaBnPrims ++ lratBytesFns ++ cc_fns ++ lfkCore_fns ++ ordC0_fns ++
  bvpoly_fns ++ ac_fns ++ liaFast_fns ++ liaBn_fns ++
  crpMon_fns ++ crpBv64Core_fns ++ crpIntCore_fns ++ bbCoreFns

/-- Closed standalone QBE module wrapping `sharedSubCheckerFns` (`0` externs, `0` exits). -/
def sharedSubCheckersMod : Module :=
  { fns := sharedSubCheckerFns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.Cpc.CheckCore.Src
