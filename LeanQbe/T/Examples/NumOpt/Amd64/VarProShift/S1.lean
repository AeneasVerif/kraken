/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Flat
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Bounds

/-! # VarProShift Amd64 Cert Shard `S1` (`cert03..cert04`: `bwen_shf_apply_vec` + `apply_bytes`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.VarProShift

open LeanQbe.T LeanQbe.T.Amd64

open scoped LeanQbe.T in
seg_cert! cert03 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice3 (hints := hints3) (ext := ext3)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

open scoped LeanQbe.T in
seg_cert! cert04 x64Target x64Layout x64LegalTarget x64LabelClean
  fnSlice4 (hints := hints4) (ext := ext4)
  (chunkSize := 1) (maxBound := 4096) (pruneExt := true) (staged := true)

end LeanQbe.T.Examples.NumOpt.Amd64.VarProShift
