/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S00
public import LeanQbe.T.Amd64.Examples.NativeNumOpt.S01
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.Flat
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.S00
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.S01
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.S02
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.S03
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.S04
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.S05
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.S06
public import LeanQbe.T.Amd64.Examples.NativeNumOptCsc.S07
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module SysV x86-64 `LinkedCert` & 3 Directive Slices (`NativeNumOptCsc.Cert`)

Assembles `bwenCscCheckerCert` (`33` fns: reuses `NativeNumOpt.{cert00,cert01}` for the `18`
`iv64.h` functions plus `8` CSC cert shards `certCsc0..certCsc7`, grouped into `3` directive
slices `dsCsc0..dsCsc2`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeNumOptCsc

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src

@[expose] public noncomputable def gCsc0 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [NativeNumOpt.cert00, NativeNumOpt.cert01, certCsc0, certCsc1]

@[expose] public noncomputable def gCsc1 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [certCsc2, certCsc3, certCsc4]

@[expose] public noncomputable def gCsc2 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [certCsc5, certCsc6, certCsc7]

@[expose] public noncomputable def cscSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  gCsc0 ++ gCsc1 ++ gCsc2

public theorem bwenCscChecker_fns_eq :
    (CscChecker.bwenCscCheckerMod.inlinePlan cscInlPlan).fns = SegChunks.allFns cscSegs := by
  rw [← bwenCscCheckerFlatMod_fns_eq]
  dsimp only [cscSegs, gCsc0, gCsc1, gCsc2, SegChunks.allFns, bwenCscCheckerFlatMod,
    List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenCscChecker_link :
    checkLinkList x64Layout [] (SegChunks.allChunks cscSegs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenCscCheckerCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (CscChecker.bwenCscCheckerMod.inlinePlan cscInlPlan) [] [] 0 4096 :=
  LinkedCert.ofSegs cscSegs bwenCscChecker_fns_eq bwenCscChecker_link

@[expose] public noncomputable def dsCsc0 : _root_.Program :=
  chunksCode (SegChunks.allChunks gCsc0)

@[expose] public noncomputable def dsCsc1 : _root_.Program :=
  chunksCode (SegChunks.allChunks gCsc1)

@[expose] public noncomputable def dsCsc2 : _root_.Program :=
  chunksCode (SegChunks.allChunks gCsc2)

public theorem bwenCscCheckerCode_eq_flatten :
    bwenCscCheckerCert.code = [dsCsc0, dsCsc1, dsCsc2].flatten := by
  change chunksCode (SegChunks.allChunks cscSegs) = dsCsc0 ++ (dsCsc1 ++ (dsCsc2 ++ []))
  dsimp only [cscSegs]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    dsCsc0, dsCsc1, dsCsc2, List.append_nil, List.append_assoc]

end LeanQbe.T.Amd64.Examples.NativeNumOptCsc
