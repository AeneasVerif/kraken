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
# `LFK1-Direct` x86-64 Staged Cert Group G0 (`fns[0..20)`)
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace LeanQbeTest.T.GrindDirectLinarith.CertG0

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect
open LeanQbeTest.T.GrindDirectLinarith.Sigs
open scoped LeanQbe.T

seg_cert! seg00 x64Target x64Layout x64LegalTarget x64LabelClean
  (lfkDirectFlat.mod.fns.take 7)
  (hints := live) (ext := extBefore_00)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp00 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg00
  extIn := extBefore_00
  extOk := by t_kernel_rfl

seg_cert! seg01 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 7).take 4)
  (hints := live) (ext := extBefore_01)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp01 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg01
  extIn := extBefore_01
  extOk := by t_kernel_rfl

seg_cert! seg02 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 11).take 7)
  (hints := live) (ext := extBefore_02)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp02 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg02
  extIn := extBefore_02
  extOk := by t_kernel_rfl

seg_cert! seg03 x64Target x64Layout x64LegalTarget x64LabelClean
  ((lfkDirectFlat.mod.fns.drop 18).take 2)
  (hints := live) (ext := extBefore_03)
  (chunkSize := 1) (maxBound := 2048) (pruneExt := true)
  (compile := false) (staged := true)

@[expose] public noncomputable def grp03 :
    CheckedSegGroup x64Target x64LegalTarget [] 0 2048 where
  seg := seg03
  extIn := extBefore_03
  extOk := by t_kernel_rfl

end LeanQbeTest.T.GrindDirectLinarith.CertG0

end
