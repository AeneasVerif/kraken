/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.MainCertFlat
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectFlat
public import LeanQbeTest.T.GrindDirectLinarith.Sigs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.MainHints
meta import LeanQbeTest.T.GrindDirectLinarith.Sigs

/-!
# `LFK1-Direct` x86-64 Staged Cert Shard S23 (`fns[101..110)`, maxBlks=17)
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace LeanQbeTest.T.GrindDirectLinarith.CertS23

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect
open LeanQbeTest.T.GrindDirectLinarith.Sigs
open scoped LeanQbe.T

seg_cert! seg x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 101).take 9)
  (hints := live) (ext := extBefore_23)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg
  extIn := extBefore_23
  extOk := by t_kernel_rfl

end LeanQbeTest.T.GrindDirectLinarith.CertS23

end
