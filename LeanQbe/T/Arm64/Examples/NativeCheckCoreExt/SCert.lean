/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.LratBytes
public import LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SBatch00
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SBatch01
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SBatch02
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SBatch03
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SBatch04
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SBatch05
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SBatch06
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt.SBatch07
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module AArch64 `LinkedCert` & 23 Directive Slices (`NativeCheckCoreExt.SCert`)

Assembles `cceArm64Cert : LinkedCert armTarget ... checkCoreExtMod [] [] 0 2048` over all
`401` functions of `checkCoreExtMod`, reusing cached `Arm64.LratBytes.lratCert` alongside
59 local shards, then partitions `cceArm64Cert.code` into 23 slices `ds0..ds22`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia

@[expose] public noncomputable def segLrat : SegChunks armTarget armLegalTarget [] 0 2048 :=
  ⟨lratBytesModule.fns, LratBytes.lratCert.chunks,
    LratBytes.lratCert.fns_eq, LratBytes.lratCert.maxBound_le⟩

private theorem segLrat_fns_eq : segLrat.fns = fnSlice4 := by
  rw [fnSlice4_eq]
  t_kernel_rfl

@[expose] public noncomputable def g0 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert00, cert01, cert02, cert03]

@[expose] public noncomputable def g1 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [segLrat, cert05]

@[expose] public noncomputable def g2 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert06, cert07, cert08, cert09, cert10]

@[expose] public noncomputable def g3 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert11, cert12]

@[expose] public noncomputable def g4 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert13, cert14, cert15]

@[expose] public noncomputable def g5 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert16, cert17]

@[expose] public noncomputable def g6 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert18, cert19]

@[expose] public noncomputable def g7 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert20, cert21]

@[expose] public noncomputable def g8 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert22, cert23]

@[expose] public noncomputable def g9 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert24, cert25]

@[expose] public noncomputable def g10 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert26, cert27]

@[expose] public noncomputable def g11 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert28, cert29, cert30]

@[expose] public noncomputable def g12 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert31, cert32]

@[expose] public noncomputable def g13 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert33, cert34, cert35]

@[expose] public noncomputable def g14 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert36, cert37, cert38]

@[expose] public noncomputable def g15 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert39, cert40]

@[expose] public noncomputable def g16 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert41, cert42, cert43]

@[expose] public noncomputable def g17 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert44, cert45]

@[expose] public noncomputable def g18 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert46, cert47, cert48]

@[expose] public noncomputable def g19 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert49, cert50, cert51]

@[expose] public noncomputable def g20 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert52, cert53, cert54]

@[expose] public noncomputable def g21 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert55, cert56, cert57]

@[expose] public noncomputable def g22 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [cert58, cert59]

@[expose] public noncomputable def cceArm64Segs :
    List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++
    g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22

public theorem cceArm64_fns_eq :
    checkCoreExtMod.fns = SegChunks.allFns cceArm64Segs := by
  rw [← cceFlatMod_fns_eq]
  dsimp only [cceArm64Segs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15,
    g16, g17, g18, g19, g20, g21, g22, SegChunks.allFns, List.cons_append, List.nil_append,
    List.append_nil]
  rw [segLrat_fns_eq]
  simp only [cceFlatMod, List.append_nil]
  rfl

public theorem cceArm64_link :
    checkLinkList armLayout [] (SegChunks.allChunks cceArm64Segs) = true := by
  t_kernel_rfl

/-- Full `401`-function kernel-checked AArch64 `LinkedCert` for `checkCoreExtMod`. -/
@[expose] public noncomputable def cceArm64Cert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      checkCoreExtMod [] [] 0 2048 :=
  LinkedCert.ofSegs cceArm64Segs cceArm64_fns_eq cceArm64_link

public theorem cceCode_unique : ∀ (i j : Nat) (l : String),
    cceArm64Cert.code[i]? = some (.label l) →
    cceArm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts cceArm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    cceArm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

@[expose] public noncomputable def ds0 : _root_.Program :=
  chunksCode (SegChunks.allChunks g0)
@[expose] public noncomputable def ds1 : _root_.Program :=
  chunksCode (SegChunks.allChunks g1)
@[expose] public noncomputable def ds2 : _root_.Program :=
  chunksCode (SegChunks.allChunks g2)
@[expose] public noncomputable def ds3 : _root_.Program :=
  chunksCode (SegChunks.allChunks g3)
@[expose] public noncomputable def ds4 : _root_.Program :=
  chunksCode (SegChunks.allChunks g4)
@[expose] public noncomputable def ds5 : _root_.Program :=
  chunksCode (SegChunks.allChunks g5)
@[expose] public noncomputable def ds6 : _root_.Program :=
  chunksCode (SegChunks.allChunks g6)
@[expose] public noncomputable def ds7 : _root_.Program :=
  chunksCode (SegChunks.allChunks g7)
@[expose] public noncomputable def ds8 : _root_.Program :=
  chunksCode (SegChunks.allChunks g8)
@[expose] public noncomputable def ds9 : _root_.Program :=
  chunksCode (SegChunks.allChunks g9)
@[expose] public noncomputable def ds10 : _root_.Program :=
  chunksCode (SegChunks.allChunks g10)
@[expose] public noncomputable def ds11 : _root_.Program :=
  chunksCode (SegChunks.allChunks g11)
@[expose] public noncomputable def ds12 : _root_.Program :=
  chunksCode (SegChunks.allChunks g12)
@[expose] public noncomputable def ds13 : _root_.Program :=
  chunksCode (SegChunks.allChunks g13)
@[expose] public noncomputable def ds14 : _root_.Program :=
  chunksCode (SegChunks.allChunks g14)
@[expose] public noncomputable def ds15 : _root_.Program :=
  chunksCode (SegChunks.allChunks g15)
@[expose] public noncomputable def ds16 : _root_.Program :=
  chunksCode (SegChunks.allChunks g16)
@[expose] public noncomputable def ds17 : _root_.Program :=
  chunksCode (SegChunks.allChunks g17)
@[expose] public noncomputable def ds18 : _root_.Program :=
  chunksCode (SegChunks.allChunks g18)
@[expose] public noncomputable def ds19 : _root_.Program :=
  chunksCode (SegChunks.allChunks g19)
@[expose] public noncomputable def ds20 : _root_.Program :=
  chunksCode (SegChunks.allChunks g20)
@[expose] public noncomputable def ds21 : _root_.Program :=
  chunksCode (SegChunks.allChunks g21)
@[expose] public noncomputable def ds22 : _root_.Program :=
  chunksCode (SegChunks.allChunks g22)

public theorem cceCode_eq_flatten :
    cceArm64Cert.code = [ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13,
      ds14, ds15, ds16, ds17, ds18, ds19, ds20, ds21, ds22].flatten := by
  change chunksCode (SegChunks.allChunks cceArm64Segs) =
    ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ (ds4 ++ (ds5 ++ (ds6 ++ (ds7 ++ (ds8 ++ (ds9 ++ (ds10 ++ (ds11
      ++ (ds12 ++ (ds13 ++ (ds14 ++ (ds15 ++ (ds16 ++ (ds17 ++ (ds18 ++ (ds19 ++ (ds20 ++ (ds21 ++
      (ds22 ++ ([])))))))))))))))))))))))
  dsimp only [cceArm64Segs]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13, ds14, ds15, ds16,
    ds17, ds18, ds19, ds20, ds21, ds22, List.append_nil, List.append_assoc]

end LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
