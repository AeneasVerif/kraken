/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Link.Common
public import LeanQbe.T.Examples.Vibesat.Link.TailInl
public import LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail0
public import LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail1
public import LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail2
public import LeanQbe.T.Examples.Vibesat.Link.Arm64.TailCard
public import LeanQbe.T.Examples.Vibesat.Link.Arm64.Tail3
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Full
public import LeanQbe.T.Arm64.KissatAbi
import LeanQbe.T.Examples.Vibesat.Link.LinkElab

/-!
# AAPCS64 Arm64 Linked Certificate & UNSAT Soundness for `Vibesat` (`Vibesat.Link.Arm64`)

Reuses all frozen `Kissat` leaf `SegChunks` (`Float64..Walk`, `0` Kissat recompilation)
plus the 4 compiled `Vibesat` tail slices (`Tail0..Tail3`), certifies linking with
external guest bound `vibesatArm64GuestBound = 864` (`vibesat_solve_bytes` bound `1648 <= 2048`),
and discharges `vibesat_{arm64_linked_*_fnSpec, arm64_solve_bytes_unsat, arm64_unsat_correct,
arm64_run_unsat}` strictly within standard axioms (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Link.Arm64

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Kissat.Build.Arm64
open LeanQbe.T.Examples.Vibesat.Link.LinkElab

def_vibesat_link_cert
  (isaTag := Arm64) (thmTag := arm64)
  (target := armTarget) (layout := armLayout)
  (legalTarget := armLegalTarget) (labelClean := armLabelClean)
  (kissatAbi := arm64KissatAbi) (allSegChunks := Full.allSegChunks)
  (tail0 := Tail0.cert) (tail1 := Tail1.cert) (tail2 := Tail2.cert)
  (tailCard := TailCard.cert) (tail3 := Tail3.cert)
  (guestBound := 864) (solveBytesBound := 1648)

end LeanQbe.T.Examples.Vibesat.Link.Arm64
