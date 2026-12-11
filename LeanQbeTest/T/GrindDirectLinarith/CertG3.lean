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
# `LFK1-Direct` x86-64 Staged Cert Group G3 (`fns[50..63)`)
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace LeanQbeTest.T.GrindDirectLinarith.CertG3

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect
open LeanQbeTest.T.GrindDirectLinarith.Sigs
open scoped LeanQbe.T

seg_cert! seg12 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 50).take 5)
  (hints := live) (ext := extBefore_12)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp12 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg12
  extIn := extBefore_12
  extOk := by t_kernel_rfl

seg_cert! seg13 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 55).take 2)
  (hints := live) (ext := extBefore_13)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp13 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg13
  extIn := extBefore_13
  extOk := by t_kernel_rfl

seg_cert! seg14 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 57).take 3)
  (hints := live) (ext := extBefore_14)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp14 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg14
  extIn := extBefore_14
  extOk := by t_kernel_rfl

seg_cert! seg15 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 60).take 3)
  (hints := live) (ext := extBefore_15)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp15 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg15
  extIn := extBefore_15
  extOk := by t_kernel_rfl

end LeanQbeTest.T.GrindDirectLinarith.CertG3

end
