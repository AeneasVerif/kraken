/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Link.Common
public import LeanQbe.T.Examples.Vibesat.Link.TailInl
public import LeanQbe.T.Examples.Vibesat.Link.Amd64.Tail0
public import LeanQbe.T.Examples.Vibesat.Link.Amd64.Tail1
public import LeanQbe.T.Examples.Vibesat.Link.Amd64.Tail2
public import LeanQbe.T.Examples.Vibesat.Link.Amd64.TailCard
public import LeanQbe.T.Examples.Vibesat.Link.Amd64.Tail3
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Full
public import LeanQbe.T.Amd64.KissatAbi
import LeanQbe.T.Examples.Vibesat.Link.LinkElab

/-!
# SysV x64 Linked Certificate & UNSAT Soundness for `Vibesat` (`Vibesat.Link.Amd64`)

Reuses all frozen `Kissat` leaf `SegChunks` (`Float64..Walk`, `0` Kissat recompilation)
plus the 4 compiled `Vibesat` tail slices (`Tail0..Tail3`), certifies linking with
external guest bound `vibesatX64GuestBound = 1048` (`vibesat_solve_bytes` bound `1816 <= 2048`),
and discharges `vibesat_{x64_linked_*_fnSpec, x64_solve_bytes_unsat, x64_unsat_correct,
x64_run_unsat}` strictly within standard axioms (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Link.Amd64

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Kissat.Build.Amd64
open LeanQbe.T.Examples.Vibesat.Link.LinkElab

def_vibesat_link_cert
  (isaTag := X64) (thmTag := x64)
  (target := x64Target) (layout := x64Layout)
  (legalTarget := x64LegalTarget) (labelClean := x64LabelClean)
  (kissatAbi := x64KissatAbi) (allSegChunks := Full.allSegChunks)
  (tail0 := Tail0.cert) (tail1 := Tail1.cert) (tail2 := Tail2.cert)
  (tailCard := TailCard.cert) (tail3 := Tail3.cert)
  (guestBound := 1048) (solveBytesBound := 1816)

end LeanQbe.T.Examples.Vibesat.Link.Amd64
