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
# `LFK1-Direct` x86-64 Staged Cert Group G2 (`fns[35..50)`)
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace LeanQbeTest.T.GrindDirectLinarith.CertG2

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect
open LeanQbeTest.T.GrindDirectLinarith.Sigs
open scoped LeanQbe.T

seg_cert! seg08 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 35).take 2)
  (hints := live) (ext := extBefore_08)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp08 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg08
  extIn := extBefore_08
  extOk := by t_kernel_rfl

seg_cert! seg09 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 37).take 7)
  (hints := live) (ext := extBefore_09)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp09 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg09
  extIn := extBefore_09
  extOk := by t_kernel_rfl

seg_cert! seg10 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 44).take 3)
  (hints := live) (ext := extBefore_10)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp10 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg10
  extIn := extBefore_10
  extOk := by t_kernel_rfl

seg_cert! seg11 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 47).take 3)
  (hints := live) (ext := extBefore_11)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp11 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg11
  extIn := extBefore_11
  extOk := by t_kernel_rfl

end LeanQbeTest.T.GrindDirectLinarith.CertG2

end
