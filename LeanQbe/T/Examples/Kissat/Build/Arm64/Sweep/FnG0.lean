module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Inl.Sweep
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

/-!
# Coalesced Heavy Function Certs `Sweep.FnG0` on AAPCS64 Arm64 (`6` Fns)

Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat.Build
open scoped LeanQbe.T

namespace KissatSweepApplyCore
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Sweep.inl.flat.f0
  (hints := Oracle.Arm64.Sweep.hint_kissat_sweep_apply_core)
  (ext := Oracle.Arm64.Sweep.ext_kissat_sweep_apply_core) (maxBound := 2048) (pruneExt := true)
end KissatSweepApplyCore

namespace KissatSweepAddCone
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Sweep.inl.flat.f2
  (hints := Oracle.Arm64.Sweep.hint_kissat_sweep_add_cone)
  (ext := Oracle.Arm64.Sweep.ext_kissat_sweep_add_cone) (maxBound := 2048) (pruneExt := true)
end KissatSweepAddCone

namespace KissatSweepRandomizePhases
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Sweep.inl.flat.f4
  (hints := Oracle.Arm64.Sweep.hint_kissat_sweep_randomize_phases)
  (ext := Oracle.Arm64.Sweep.ext_kissat_sweep_randomize_phases) (maxBound := 2048)
  (pruneExt := true)
end KissatSweepRandomizePhases

namespace KissatSweepRefinePartitionStack
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Sweep.inl.flat.f7
  (hints := Oracle.Arm64.Sweep.hint_kissat_sweep_refine_partition_stack)
  (ext := Oracle.Arm64.Sweep.ext_kissat_sweep_refine_partition_stack) (maxBound := 2048)
  (pruneExt := true)
end KissatSweepRefinePartitionStack

namespace KissatSweepBackboneUnits
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Sweep.inl.flat.f8
  (hints := Oracle.Arm64.Sweep.hint_kissat_sweep_backbone_units)
  (ext := Oracle.Arm64.Sweep.ext_kissat_sweep_backbone_units) (maxBound := 2048) (pruneExt := true)
end KissatSweepBackboneUnits

namespace KissatSweepSubstituteArena
fn_cert! cert armTarget armLayout armLegalTarget armLabelClean Inl.Sweep.inl.flat.f9
  (hints := Oracle.Arm64.Sweep.hint_kissat_sweep_substitute_arena)
  (ext := Oracle.Arm64.Sweep.ext_kissat_sweep_substitute_arena) (maxBound := 2048)
  (pruneExt := true)
end KissatSweepSubstituteArena

end LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep
