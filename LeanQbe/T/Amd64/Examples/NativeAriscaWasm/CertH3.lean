/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Bitblast.Build.ArtFlat
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH3

/-! # Amd64 Host Cert Shard H3 (`ArtSolver` + `bv_solve_bytes_arisca_native`, `5` fns) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH3

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Build
open scoped LeanQbe.T

set_option maxRecDepth 2048 in
seg_cert! sArt x64Target x64Layout x64LegalTarget x64LabelClean
  bvAriscaFlatMod.fns
  (hints := LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH3.hints.take 4)
  (ext := LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH3.ext)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

set_option maxRecDepth 2048 in
seg_cert! sNat x64Target x64Layout x64LegalTarget x64LabelClean
  artSolverNativeFns
  (hints := LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH3.hints.drop 4)
  (ext := LeanQbe.T.Amd64.Examples.NativeAriscaWasm.OracleH3.ext_bv_solve_bytes_arisca_native)
  (chunkSize := 1) (maxDirs := 600) (maxBound := 32768) (pruneExt := true) (staged := true)

@[expose] noncomputable def seg : SegChunks x64Target x64LegalTarget [] 0 32768 :=
  SegChunks.ofList [sArt, sNat]

theorem fns_eq : bvAriscaModule.fns ++ artSolverNativeFns = seg.fns := by
  dsimp only [seg, SegChunks.ofList, SegChunks.allFns]
  rw [List.append_nil, ← bvAriscaFlatMod_fns_eq]
  rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH3
