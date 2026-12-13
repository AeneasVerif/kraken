/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.Flat
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.S0
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.S1
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.S2
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.S3
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.S4
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.S5
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.S6
public import LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512.S7
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module EVEX-512 `LinkedCert` & 4 Directive Slices (`NumOpt.Amd64.DualShardAvx512.Cert`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.NumOpt.Src

@[expose] public noncomputable def g0 :
    List (SegChunks x64Target x64Avx512LegalTarget [] 0 4096) :=
  [cert00, cert01, cert02, cert03]
@[expose] public noncomputable def g1 :
    List (SegChunks x64Target x64Avx512LegalTarget [] 0 4096) :=
  [cert04, cert05, cert06, cert07, cert08]
@[expose] public noncomputable def g2 :
    List (SegChunks x64Target x64Avx512LegalTarget [] 0 4096) :=
  [cert09, cert10, cert11, cert12]
@[expose] public noncomputable def g3 :
    List (SegChunks x64Target x64Avx512LegalTarget [] 0 4096) :=
  [cert13, cert14, cert15, cert16, cert17]

@[expose] public noncomputable def ds512Segs :
    List (SegChunks x64Target x64Avx512LegalTarget [] 0 4096) :=
  g0 ++ g1 ++ g2 ++ g3

public theorem bwenDualShardAvx512_fns_eq :
    (Src.DualShardAvx512.bwenDualShardAvx512Mod.inlinePlan dualShardAvx512InlPlan).fns =
      SegChunks.allFns ds512Segs := by
  rw [← bwenDualShardAvx512FlatMod_fns_eq]
  dsimp only [ds512Segs, g0, g1, g2, g3, SegChunks.allFns, bwenDualShardAvx512FlatMod,
    List.cons_append, List.nil_append, List.append_nil]
  simp only [List.append_nil]
  rfl

public theorem bwenDualShardAvx512_link :
    checkLinkList x64Layout [] (SegChunks.allChunks ds512Segs) = true := by
  t_kernel_rfl

@[expose] public noncomputable def bwenDualShardAvx512Cert :
    LinkedCert x64Target x64Layout x64Avx512LegalTarget x64LabelClean
      (Src.DualShardAvx512.bwenDualShardAvx512Mod.inlinePlan dualShardAvx512InlPlan)
      [] [] 0 4096 :=
  LinkedCert.ofSegs ds512Segs bwenDualShardAvx512_fns_eq bwenDualShardAvx512_link

@[expose] public noncomputable def ds0 : _root_.Program :=
  chunksCode (SegChunks.allChunks g0)
@[expose] public noncomputable def ds1 : _root_.Program :=
  chunksCode (SegChunks.allChunks g1)
@[expose] public noncomputable def ds2 : _root_.Program :=
  chunksCode (SegChunks.allChunks g2)
@[expose] public noncomputable def ds3 : _root_.Program :=
  chunksCode (SegChunks.allChunks g3)

public theorem bwenDualShardAvx512Code_eq_flatten :
    bwenDualShardAvx512Cert.code = [ds0, ds1, ds2, ds3].flatten := by
  change chunksCode (SegChunks.allChunks ds512Segs) = ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ [])))
  dsimp only [ds512Segs]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    ds0, ds1, ds2, ds3, List.append_nil, List.append_assoc]

end LeanQbe.T.Examples.NumOpt.Amd64.DualShardAvx512
