/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.LratBytes
public import LeanQbe.T.Amd64.Examples.NativeGrindLinarith
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SFlat
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S01
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S02
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S08
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S09
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S10
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S11
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S12
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S13
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S14
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S15
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S16
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S17
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S18
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S19
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S20
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S21
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S22
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S23
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S24
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S25
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S26
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S27
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S28
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S29
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S30
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S31
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S32
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S33
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S34
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S35
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.S36
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module SysV x86-64 `LinkedCert` & 8 Directive Slices (`NativeSundanceCheck.SCert`)

Assembles `sundanceX64Cert : LinkedCert x64Target ... sundanceCheckModule [] [] 0 2048` over all
`145` functions of `sundanceCheckModule` by reusing cached `Amd64.LratBytes.lratCert` (`[0..8)`)
and `NativeGrindLinarith.{lfkCert, orderCert}` (`[22..43)`) alongside the `31` parallel shards
`S01..S02`, `S08..S36`, then partitions `sundanceX64Cert.code` into `8` balanced slices
`ds0..ds7`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeSundanceCheck

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Sundance.Check

@[expose] public noncomputable def segLrat :
    SegChunks x64Target x64LegalTarget [] 0 2048 :=
  ⟨lratBytesModule.fns, LratBytes.lratCert.chunks,
    LratBytes.lratCert.fns_eq, LratBytes.lratCert.maxBound_le⟩

@[expose] public noncomputable def segLfk :
    SegChunks x64Target x64LegalTarget [] 0 2048 :=
  ⟨lfkUnit.mod.fns, NativeGrindLinarith.lfkCert.chunks,
    NativeGrindLinarith.lfkCert.fns_eq, NativeGrindLinarith.lfkCert.maxBound_le⟩

@[expose] public noncomputable def segOrd :
    SegChunks x64Target x64LegalTarget [] 0 2048 :=
  ⟨orderUnit.mod.fns, NativeGrindLinarith.orderCert.chunks,
    NativeGrindLinarith.orderCert.fns_eq, NativeGrindLinarith.orderCert.maxBound_le⟩

@[expose] public noncomputable def g0 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [segLrat, cert01, cert02]

@[expose] public noncomputable def g1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [segLfk, segOrd, cert08]

@[expose] public noncomputable def g2 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert09, cert10, cert11, cert12]

@[expose] public noncomputable def g3 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert13, cert14, cert15, cert16]

@[expose] public noncomputable def g4 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert17, cert18, cert19, cert20, cert21]

@[expose] public noncomputable def g5 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert22, cert23, cert24, cert25, cert26]

@[expose] public noncomputable def g6 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert27, cert28, cert29, cert30, cert31]

@[expose] public noncomputable def g7 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert32, cert33, cert34, cert35, cert36]

@[expose] public noncomputable def sundanceX64Segs :
    List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7

private theorem segLrat_fns_eq : lratBytesModule.fns = fnSlice0 :=
  fnSlice0_eq.symm

private theorem segLfk_fns_eq :
    lfkUnit.mod.fns = fnSlice3 ++ (fnSlice4 ++ (fnSlice5 ++ fnSlice6)) := by
  rw [fnSlice3_eq, fnSlice4_eq, fnSlice5_eq, fnSlice6_eq]
  rfl

private theorem segOrd_fns_eq : orderUnit.mod.fns = fnSlice7 :=
  fnSlice7_eq.symm

public theorem sundanceX64_fns_eq :
    sundanceCheckModule.fns = SegChunks.allFns sundanceX64Segs := by
  rw [← sundanceFlatMod_fns_eq]
  dsimp only [sundanceX64Segs, g0, g1, g2, g3, g4, g5, g6, g7, segLrat, segLfk, segOrd,
    SegChunks.allFns, List.cons_append, List.nil_append, List.append_nil]
  rw [segLrat_fns_eq, segLfk_fns_eq, segOrd_fns_eq]
  have h36 : List.append fnSlice36 [] = fnSlice36 := List.append_nil fnSlice36
  simp only [sundanceFlatMod, h36, List.append_assoc]
  rfl

public theorem sundanceX64_link :
    checkLinkList x64Layout [] (SegChunks.allChunks sundanceX64Segs) = true := by
  t_kernel_rfl

/-- Full `145`-function kernel-checked SysV x86-64 `LinkedCert` for `sundanceCheckModule`. -/
@[expose] public noncomputable def sundanceX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      sundanceCheckModule [] [] 0 2048 :=
  LinkedCert.ofSegs sundanceX64Segs sundanceX64_fns_eq sundanceX64_link

@[expose] public noncomputable def ds0 : _root_.Program := chunksCode (SegChunks.allChunks g0)
@[expose] public noncomputable def ds1 : _root_.Program := chunksCode (SegChunks.allChunks g1)
@[expose] public noncomputable def ds2 : _root_.Program := chunksCode (SegChunks.allChunks g2)
@[expose] public noncomputable def ds3 : _root_.Program := chunksCode (SegChunks.allChunks g3)
@[expose] public noncomputable def ds4 : _root_.Program := chunksCode (SegChunks.allChunks g4)
@[expose] public noncomputable def ds5 : _root_.Program := chunksCode (SegChunks.allChunks g5)
@[expose] public noncomputable def ds6 : _root_.Program := chunksCode (SegChunks.allChunks g6)
@[expose] public noncomputable def ds7 : _root_.Program := chunksCode (SegChunks.allChunks g7)

public theorem sundanceCode_eq_flatten :
    sundanceX64Cert.code = [ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7].flatten := by
  change chunksCode (SegChunks.allChunks sundanceX64Segs) =
    ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ (ds4 ++ (ds5 ++ (ds6 ++ (ds7 ++ [])))))))
  dsimp only [sundanceX64Segs]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, List.append_nil, List.append_assoc]

end LeanQbe.T.Amd64.Examples.NativeSundanceCheck
