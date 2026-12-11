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
# `LFK1-Direct` x86-64 Staged Cert Group G4 (`fns[63..80)`)
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace LeanQbeTest.T.GrindDirectLinarith.CertG4

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect
open LeanQbeTest.T.GrindDirectLinarith.Sigs
open scoped LeanQbe.T

seg_cert! seg16 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 63).take 3)
  (hints := live) (ext := extBefore_16)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp16 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg16
  extIn := extBefore_16
  extOk := by t_kernel_rfl

seg_cert! seg17 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 66).take 3)
  (hints := live) (ext := extBefore_17)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp17 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg17
  extIn := extBefore_17
  extOk := by t_kernel_rfl

seg_cert! seg18 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 69).take 5)
  (hints := live) (ext := extBefore_18)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp18 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg18
  extIn := extBefore_18
  extOk := by t_kernel_rfl

seg_cert! seg19 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 74).take 6)
  (hints := live) (ext := extBefore_19)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp19 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg19
  extIn := extBefore_19
  extOk := by t_kernel_rfl

end LeanQbeTest.T.GrindDirectLinarith.CertG4

end
