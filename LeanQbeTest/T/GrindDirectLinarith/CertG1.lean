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
# `LFK1-Direct` x86-64 Staged Cert Group G1 (`fns[20..35)`)
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace LeanQbeTest.T.GrindDirectLinarith.CertG1

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect
open LeanQbeTest.T.GrindDirectLinarith.Sigs
open scoped LeanQbe.T

seg_cert! seg04 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 20).take 2)
  (hints := live) (ext := extBefore_04)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp04 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg04
  extIn := extBefore_04
  extOk := by t_kernel_rfl

seg_cert! seg05 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 22).take 2)
  (hints := live) (ext := extBefore_05)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp05 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg05
  extIn := extBefore_05
  extOk := by t_kernel_rfl

seg_cert! seg06 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 24).take 4)
  (hints := live) (ext := extBefore_06)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp06 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg06
  extIn := extBefore_06
  extOk := by t_kernel_rfl

seg_cert! seg07 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 28).take 7)
  (hints := live) (ext := extBefore_07)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp07 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg07
  extIn := extBefore_07
  extOk := by t_kernel_rfl

end LeanQbeTest.T.GrindDirectLinarith.CertG1

end
