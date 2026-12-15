/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Flat
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.S1
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module SysV x86-64 `LinkedCert` & 2 Directive Slices (`NumOpt.Amd64.VarProShift.Cert`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.VarProShift

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src.Spectral

@[expose] public noncomputable def g0 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [cert00, cert01, cert02]

@[expose] public noncomputable def g1 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [cert03, cert04]

@[expose] public noncomputable def vpSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  g0 ++ g1

public theorem bwenVarProShift_fns_eq :
    (VarProShift.bwenVarProShiftMod.inlinePlan varProShiftInlPlan).fns =
      SegChunks.allFns vpSegs := by
  rw [← bwenVarProShiftFlatMod_fns_eq]
  dsimp only [vpSegs, g0, g1, SegChunks.allFns, bwenVarProShiftFlatMod,
    List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenVarProShift_link :
    checkLinkList x64Layout [] (SegChunks.allChunks vpSegs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenVarProShiftCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (VarProShift.bwenVarProShiftMod.inlinePlan varProShiftInlPlan) [] [] 0 4096 :=
  LinkedCert.ofSegs vpSegs bwenVarProShift_fns_eq bwenVarProShift_link

@[expose] public noncomputable def ds0 : _root_.Program :=
  chunksCode (SegChunks.allChunks g0)

@[expose] public noncomputable def ds1 : _root_.Program :=
  chunksCode (SegChunks.allChunks g1)

public theorem bwenVarProShiftCode_eq_flatten :
    bwenVarProShiftCert.code = [ds0, ds1].flatten := by
  change chunksCode (SegChunks.allChunks vpSegs) = ds0 ++ (ds1 ++ [])
  dsimp only [vpSegs]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    ds0, ds1, List.append_nil]

end LeanQbe.T.Examples.NumOpt.Amd64.VarProShift
