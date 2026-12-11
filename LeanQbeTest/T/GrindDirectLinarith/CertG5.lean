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
# `LFK1-Direct` x86-64 Staged Cert Group G5 (`fns[80..114)`)
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace LeanQbeTest.T.GrindDirectLinarith.CertG5

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect
open LeanQbeTest.T.GrindDirectLinarith.Sigs
open scoped LeanQbe.T

seg_cert! seg20 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 80).take 5)
  (hints := live) (ext := extBefore_20)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp20 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg20
  extIn := extBefore_20
  extOk := by t_kernel_rfl

seg_cert! seg21 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 85).take 7)
  (hints := live) (ext := extBefore_21)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp21 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg21
  extIn := extBefore_21
  extOk := by t_kernel_rfl

seg_cert! seg22 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 92).take 9)
  (hints := live) (ext := extBefore_22)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp22 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg22
  extIn := extBefore_22
  extOk := by t_kernel_rfl

seg_cert! seg23 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 101).take 9)
  (hints := live) (ext := extBefore_23)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp23 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg23
  extIn := extBefore_23
  extOk := by t_kernel_rfl

seg_cert! seg24 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 110).take 4)
  (hints := live) (ext := extBefore_24)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp24 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg24
  extIn := extBefore_24
  extOk := by t_kernel_rfl

end LeanQbeTest.T.GrindDirectLinarith.CertG5

end
