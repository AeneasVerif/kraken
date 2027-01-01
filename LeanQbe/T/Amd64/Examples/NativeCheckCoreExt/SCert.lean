/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.LratBytes
public import LeanQbe.T.Amd64.Examples.NativeGrindLinarith
public import LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SBatch00
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SBatch01
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SBatch02
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SBatch03
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SBatch04
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SBatch05
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SBatch06
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SBatch07
import LeanQbe.T.FlatLemmas

/-!
# Whole-Module SysV x86-64 `LinkedCert` & 23 Directive Slices (`NativeCheckCoreExt.SCert`)

Assembles `cceX64Cert : LinkedCert x64Target ... checkCoreExtMod [] [] 0 2048` over all `401`
functions of `checkCoreExtMod`, reusing cached `Amd64.LratBytes.lratCert` and
`NativeGrindLinarith.{lfkCert, orderCert}` (single-function chunks, re-sliced to the
`checkCoreExtMod` order) alongside the 55 local shards, then partitions `cceX64Cert.code` into
23 slices `ds0..ds22`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Native.NativeCheckCoreExtFlat
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia

/-! ## Re-slicing cached single-function chunk lists -/

public theorem chunksMaxBound_take_le {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} : ∀ (n : Nat) (cs : List (CompiledChunk T lt exits nX)),
      chunksMaxBound (cs.take n) ≤ chunksMaxBound cs
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, c :: cs => by
      simp only [List.take_succ_cons, chunksMaxBound]
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans (chunksMaxBound_take_le n cs) (Nat.le_max_right _ _)⟩

public theorem chunksMaxBound_drop_le {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} : ∀ (n : Nat) (cs : List (CompiledChunk T lt exits nX)),
      chunksMaxBound (cs.drop n) ≤ chunksMaxBound cs
  | 0, _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, c :: cs => by
      simp only [List.drop_succ_cons, chunksMaxBound]
      exact Nat.le_trans (chunksMaxBound_drop_le n cs) (Nat.le_max_right _ _)

/-- The `SegChunks` of chunks `[a, b)` of a `LinkedCert`. -/
@[expose] public noncomputable def segOfCert {mod : Module}
    (c : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod [] [] 0 2048)
    (a b : Nat) : SegChunks x64Target x64LegalTarget [] 0 2048 :=
  ⟨chunksFns ((c.chunks.drop a).take (b - a)), (c.chunks.drop a).take (b - a), rfl,
    Nat.le_trans (chunksMaxBound_take_le _ _)
      (Nat.le_trans (chunksMaxBound_drop_le _ _) c.maxBound_le)⟩

@[expose] public noncomputable def segLfkA : SegChunks x64Target x64LegalTarget [] 0 2048 :=
  segOfCert NativeGrindLinarith.lfkCert 0 6

@[expose] public noncomputable def segLfkB : SegChunks x64Target x64LegalTarget [] 0 2048 :=
  segOfCert NativeGrindLinarith.lfkCert 6 7

@[expose] public noncomputable def segLfkC : SegChunks x64Target x64LegalTarget [] 0 2048 :=
  segOfCert NativeGrindLinarith.lfkCert 7 17

@[expose] public noncomputable def segLrat : SegChunks x64Target x64LegalTarget [] 0 2048 :=
  ⟨lratBytesModule.fns, LratBytes.lratCert.chunks,
    LratBytes.lratCert.fns_eq, LratBytes.lratCert.maxBound_le⟩

@[expose] public noncomputable def segOrd : SegChunks x64Target x64LegalTarget [] 0 2048 :=
  ⟨orderUnit.mod.fns, NativeGrindLinarith.orderCert.chunks,
    NativeGrindLinarith.orderCert.fns_eq, NativeGrindLinarith.orderCert.maxBound_le⟩

private theorem segLfkA_fns_eq : segLfkA.fns = fnSlice0 := by
  rw [fnSlice0_eq]
  t_kernel_rfl

private theorem segLfkB_fns_eq : segLfkB.fns = fnSlice2 := by
  rw [fnSlice2_eq]
  t_kernel_rfl

private theorem segLrat_fns_eq : segLrat.fns = fnSlice4 := by
  rw [fnSlice4_eq]
  t_kernel_rfl

private theorem segLfkC_fns_eq : segLfkC.fns = fnSlice7 := by
  rw [fnSlice7_eq]
  t_kernel_rfl

private theorem segOrd_fns_eq : segOrd.fns = fnSlice8 := by
  rw [fnSlice8_eq]
  t_kernel_rfl


/-! ## Groups, whole-module `LinkedCert`, and directive slices -/

@[expose] public noncomputable def g0 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [segLfkA, cert01, segLfkB, cert03]

@[expose] public noncomputable def g1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [segLrat, cert05]

@[expose] public noncomputable def g2 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert06, segLfkC, segOrd, cert09, cert10]

@[expose] public noncomputable def g3 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert11, cert12]

@[expose] public noncomputable def g4 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert13, cert14, cert15]

@[expose] public noncomputable def g5 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert16, cert17]

@[expose] public noncomputable def g6 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert18, cert19]

@[expose] public noncomputable def g7 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert20, cert21]

@[expose] public noncomputable def g8 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert22, cert23]

@[expose] public noncomputable def g9 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert24, cert25]

@[expose] public noncomputable def g10 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert26, cert27]

@[expose] public noncomputable def g11 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert28, cert29, cert30]

@[expose] public noncomputable def g12 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert31, cert32]

@[expose] public noncomputable def g13 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert33, cert34, cert35]

@[expose] public noncomputable def g14 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert36, cert37, cert38]

@[expose] public noncomputable def g15 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert39, cert40]

@[expose] public noncomputable def g16 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert41, cert42, cert43]

@[expose] public noncomputable def g17 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert44, cert45]

@[expose] public noncomputable def g18 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert46, cert47, cert48]

@[expose] public noncomputable def g19 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert49, cert50, cert51]

@[expose] public noncomputable def g20 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert52, cert53, cert54]

@[expose] public noncomputable def g21 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert55, cert56, cert57]

@[expose] public noncomputable def g22 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [cert58, cert59]

@[expose] public noncomputable def cceX64Segs :
    List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++
    g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22

public theorem cceX64_fns_eq :
    checkCoreExtMod.fns = SegChunks.allFns cceX64Segs := by
  rw [← cceFlatMod_fns_eq]
  dsimp only [cceX64Segs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15,
    g16, g17, g18, g19, g20, g21, g22, SegChunks.allFns, List.cons_append, List.nil_append,
    List.append_nil]
  rw [segLfkA_fns_eq, segLfkB_fns_eq, segLrat_fns_eq, segLfkC_fns_eq, segOrd_fns_eq]
  simp only [cceFlatMod, List.append_nil]
  rfl

public theorem cceX64_link :
    checkLinkList x64Layout [] (SegChunks.allChunks cceX64Segs) = true := by
  t_kernel_rfl

/-- Full `401`-function kernel-checked SysV x86-64 `LinkedCert` for `checkCoreExtMod`. -/
@[expose] public noncomputable def cceX64Cert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      checkCoreExtMod [] [] 0 2048 :=
  LinkedCert.ofSegs cceX64Segs cceX64_fns_eq cceX64_link

@[expose] public noncomputable def ds0 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g0)
@[expose] public noncomputable def ds1 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g1)
@[expose] public noncomputable def ds2 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g2)
@[expose] public noncomputable def ds3 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g3)
@[expose] public noncomputable def ds4 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g4)
@[expose] public noncomputable def ds5 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g5)
@[expose] public noncomputable def ds6 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g6)
@[expose] public noncomputable def ds7 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g7)
@[expose] public noncomputable def ds8 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g8)
@[expose] public noncomputable def ds9 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g9)
@[expose] public noncomputable def ds10 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g10)
@[expose] public noncomputable def ds11 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g11)
@[expose] public noncomputable def ds12 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g12)
@[expose] public noncomputable def ds13 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g13)
@[expose] public noncomputable def ds14 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g14)
@[expose] public noncomputable def ds15 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g15)
@[expose] public noncomputable def ds16 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g16)
@[expose] public noncomputable def ds17 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g17)
@[expose] public noncomputable def ds18 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g18)
@[expose] public noncomputable def ds19 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g19)
@[expose] public noncomputable def ds20 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g20)
@[expose] public noncomputable def ds21 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g21)
@[expose] public noncomputable def ds22 : Kraken.X64.Program :=
  chunksCode (SegChunks.allChunks g22)

public theorem cceCode_eq_flatten :
    cceX64Cert.code = [ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13,
      ds14, ds15, ds16, ds17, ds18, ds19, ds20, ds21, ds22].flatten := by
  change chunksCode (SegChunks.allChunks cceX64Segs) =
    ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ (ds4 ++ (ds5 ++ (ds6 ++ (ds7 ++ (ds8 ++ (ds9 ++ (ds10 ++ (ds11
      ++ (ds12 ++ (ds13 ++ (ds14 ++ (ds15 ++ (ds16 ++ (ds17 ++ (ds18 ++ (ds19 ++ (ds20 ++ (ds21 ++
      (ds22 ++ ([])))))))))))))))))))))))
  dsimp only [cceX64Segs]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13, ds14, ds15, ds16,
    ds17, ds18, ds19, ds20, ds21, ds22, List.append_nil, List.append_assoc]

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
