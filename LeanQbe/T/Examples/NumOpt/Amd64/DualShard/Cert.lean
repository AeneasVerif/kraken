/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.Flat
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.S1
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.S2
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.S3
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.S4
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.S5
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.S6
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShard.S7
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module SysV x86-64 `LinkedCert` & 4 Directive Slices (`NumOpt.Amd64.DualShard.Cert`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShard

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src

@[expose] public noncomputable def g0 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [cert00, cert01, cert02, cert03]
@[expose] public noncomputable def g1 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [cert04, cert05, cert06, cert07, cert08]
@[expose] public noncomputable def g2 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [cert09, cert10, cert11, cert12]
@[expose] public noncomputable def g3 :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  [cert13, cert14, cert15, cert16]

@[expose] public noncomputable def dsSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 4096) :=
  g0 ++ g1 ++ g2 ++ g3

public theorem bwenDualShard_fns_eq :
    (Src.DualShard.bwenDualShardMod.inlinePlan dualShardInlPlan).fns =
      SegChunks.allFns dsSegs := by
  rw [← bwenDualShardFlatMod_fns_eq]
  dsimp only [dsSegs, g0, g1, g2, g3, SegChunks.allFns, bwenDualShardFlatMod,
    List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenDualShard_link :
    checkLinkList x64Layout [] (SegChunks.allChunks dsSegs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenDualShardCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      (Src.DualShard.bwenDualShardMod.inlinePlan dualShardInlPlan) [] [] 0 4096 :=
  LinkedCert.ofSegs dsSegs bwenDualShard_fns_eq bwenDualShard_link

@[expose] public noncomputable def ds0 : _root_.Program :=
  chunksCode (SegChunks.allChunks g0)
@[expose] public noncomputable def ds1 : _root_.Program :=
  chunksCode (SegChunks.allChunks g1)
@[expose] public noncomputable def ds2 : _root_.Program :=
  chunksCode (SegChunks.allChunks g2)
@[expose] public noncomputable def ds3 : _root_.Program :=
  chunksCode (SegChunks.allChunks g3)

public theorem bwenDualShardCode_eq_flatten :
    bwenDualShardCert.code = [ds0, ds1, ds2, ds3].flatten := by
  change chunksCode (SegChunks.allChunks dsSegs) = ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ [])))
  dsimp only [dsSegs]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    ds0, ds1, ds2, ds3, List.append_nil, List.append_assoc]

end LeanQbe.T.Examples.NumOpt.Amd64.DualShard
